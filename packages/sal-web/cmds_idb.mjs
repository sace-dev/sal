// IndexedDB (db_*) capability for `cmds.mjs`: lazy open, on-demand store creation via serialized
// version bumps, one atomic transaction per command, and `ok: false` when IndexedDB is unavailable.

import { reply, str, validKey } from "./cmds_util.mjs";

const STORE_RE = /^[A-Za-z0-9_-]{1,64}$/;

function createDbHandle(getFactory, dbName) {
  let dbPromise = null;
  let lock = Promise.resolve();
  function open(version, store) {
    const factory = getFactory();
    if (!factory || typeof factory.open !== "function") return Promise.reject(new Error("IndexedDB unavailable"));
    return new Promise((resolve, reject) => {
      const r = version ? factory.open(dbName, version) : factory.open(dbName);
      r.onupgradeneeded = () => {
        const db = r.result;
        if (store && !db.objectStoreNames.contains(store)) db.createObjectStore(store);
      };
      r.onsuccess = () => {
        const db = r.result;
        db.onversionchange = () => { db.close(); dbPromise = null; };
        resolve(db);
      };
      r.onerror = () => reject(r.error ?? new Error("IndexedDB open failed"));
      r.onblocked = () => reject(new Error("IndexedDB upgrade blocked"));
    });
  }
  async function ensure(store) {
    dbPromise ??= open(0, null);
    let db;
    try { db = await dbPromise; } catch (err) { dbPromise = null; throw err; }
    if (db.objectStoreNames.contains(store)) return db;
    db.close();
    dbPromise = open(db.version + 1, store);
    try { return await dbPromise; } catch (err) { dbPromise = null; throw err; }
  }
  /** Serialize opens/upgrades so concurrent first uses of two new stores cannot race. */
  return function dbFor(store) {
    const next = lock.then(() => ensure(store));
    lock = next.catch(() => undefined);
    return next;
  };
}

/** Returns `run(cmd)` for `db_get` / `db_put` / `db_del` / `db_list`. */
export function createIdb(getFactory, dbName) {
  const dbFor = createDbHandle(getFactory, dbName);
  async function txn(store, mode, op) {
    const db = await dbFor(store);
    return new Promise((resolve, reject) => {
      const tx = db.transaction(store, mode);
      let result;
      const r = op(tx.objectStore(store));
      r.onsuccess = () => { result = r.result; };
      r.onerror = () => reject(r.error ?? new Error("IndexedDB op failed"));
      tx.oncomplete = () => resolve(result);
      tx.onerror = () => reject(tx.error ?? new Error("IndexedDB transaction failed"));
      tx.onabort = () => reject(tx.error ?? new Error("IndexedDB transaction aborted"));
    });
  }
  return async function runDb(cmd) {
    const { id, store } = cmd;
    if (typeof store !== "string" || !STORE_RE.test(store)) return reply("db", id, "", false);
    if (cmd.k !== "db_list" && !validKey(cmd.key)) return reply("db", id, "", false);
    try {
      if (cmd.k === "db_get") {
        const v = await txn(store, "readonly", (os) => os.get(cmd.key));
        return v === undefined ? reply("db", id, "", false) : reply("db", id, v, true);
      }
      if (cmd.k === "db_put") {
        await txn(store, "readwrite", (os) => os.put(str(cmd.value), cmd.key));
        return reply("db", id, "", true);
      }
      if (cmd.k === "db_del") {
        await txn(store, "readwrite", (os) => os.delete(cmd.key));
        return reply("db", id, "", true);
      }
      const keys = await txn(store, "readonly", (os) => os.getAllKeys());
      return reply("db", id, JSON.stringify(Array.from(keys ?? [], String)), true);
    } catch {
      return reply("db", id, "", false);
    }
  };
}
