// Tiny in-memory DOM shim for sal-web tests (zero npm deps).
export class FakeNode {
  constructor(doc) {
    this.ownerDocument = doc;
    this.parentNode = null;
    this.childNodes = [];
    this.listeners = [];
  }
  get firstChild() { return this.childNodes[0] ?? null; }
  get children() { return this.childNodes.filter((c) => c instanceof FakeEl); }
  get lastChild() { return this.childNodes.at(-1) ?? null; }
  appendChild(c) { return this.insertBefore(c, null); }
  insertBefore(c, ref) {
    if (c.parentNode) c.parentNode.removeChild(c);
    const i = ref === null ? this.childNodes.length : this.childNodes.indexOf(ref);
    if (i < 0) throw new Error("insertBefore: ref is not a child");
    this.childNodes.splice(i, 0, c);
    c.parentNode = this;
    return c;
  }
  removeChild(c) {
    const i = this.childNodes.indexOf(c);
    if (i < 0) throw new Error("removeChild: not a child");
    this.childNodes.splice(i, 1);
    c.parentNode = null;
    return c;
  }
  replaceChild(n, old) { this.insertBefore(n, old); return this.removeChild(old); }
  addEventListener(type, fn, opt) { this.listeners.push({ type, fn, capture: opt === true || opt?.capture === true }); }
  removeEventListener(type, fn, opt) {
    const capture = opt === true || opt?.capture === true;
    this.listeners = this.listeners.filter((l) => !(l.type === type && l.fn === fn && l.capture === capture));
  }
}

export class FakeEl extends FakeNode {
  constructor(doc, tag) {
    super(doc);
    this.tagName = tag.toUpperCase();
    this.attrs = new Map();
    this.className = "";
    this.checked = false;
    this.disabled = false;
    this._text = "";
    this._value = "";
    this.textWrites = 0;
    this.valueWrites = 0;
    this.selectionStart = 0;
    const classes = new Set();
    this.classList = { add: (c) => classes.add(c), contains: (c) => classes.has(c) };
  }
  setAttribute(n, v) { this.attrs.set(n, String(v)); }
  getAttribute(n) { return this.attrs.has(n) ? this.attrs.get(n) : null; }
  hasAttribute(n) { return this.attrs.has(n); }
  removeAttribute(n) { this.attrs.delete(n); }
  get value() { return this._value; }
  set value(v) { this._value = String(v); this.valueWrites += 1; this.selectionStart = this._value.length; }
  get textContent() { return this.childNodes.length ? this.childNodes.map((c) => c.textContent).join("") : this._text; }
  set textContent(v) {
    for (const c of this.childNodes) c.parentNode = null;
    this.childNodes = [];
    this._text = String(v);
    this.textWrites += 1;
  }
  get innerHTML() { throw new Error("innerHTML must never be used"); }
  set innerHTML(_v) { throw new Error("innerHTML must never be used"); }
  focus() { this.ownerDocument.activeElement = this; }
}

export class FakeDoc extends FakeNode {
  constructor() {
    super(null);
    this.ownerDocument = this;
    this.activeElement = null;
    this.body = this.appendChild(this.createElement("body"));
  }
  createElement(tag) { return new FakeEl(this, tag); }
  getElementById() { return null; }
}

export function fire(target, type, init = {}) {
  const ev = { type, target, bubbles: true, defaultPrevented: false, button: 0, ...init };
  ev.preventDefault = () => { ev.defaultPrevented = true; };
  const path = [];
  for (let n = target; n; n = n.parentNode) path.push(n);
  const call = (n, capture) => {
    for (const l of [...n.listeners]) if (l.type === type && l.capture === capture) l.fn(ev);
  };
  for (const n of [...path].reverse()) call(n, true);
  for (const n of path) {
    if (n !== target && !ev.bubbles) break;
    call(n, false);
  }
  return ev;
}

export function mount() {
  const doc = new FakeDoc();
  const root = doc.body.appendChild(doc.createElement("div"));
  return { doc, root };
}

export const tags = (el) => el.childNodes.map((c) => c.tagName.toLowerCase());
