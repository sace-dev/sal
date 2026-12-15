#!/usr/bin/env bash
# Fast SAL-only stdlib dev loop (SAL 1.1.5): `sal check` + `sal test` over every `.sal` file
# under stdlib/ with a prebuilt `sal`, so pure `.sal` edits never wait for Cargo.
#
#   bash burnin/stdlib_sal.sh            # check + test the whole stdlib
#   SAL_BIN=/path/to/sal bash burnin/stdlib_sal.sh
#   SAL_STDLIB_REBUILD=1 bash burnin/stdlib_sal.sh   # rebuild `sal` first (after compiler edits)
#
# `sal` lookup: $SAL_BIN, then ${CARGO_TARGET_DIR:-target}/debug/sal, then .../release/sal;
# `cargo build -p sal-cli` runs only when none exists (or SAL_STDLIB_REBUILD=1).
# Extra arguments go to `sal test` (for example `--filter json`).
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$root"
stdlib="${SAL_STDLIB_DIR:-$root/stdlib}"
target="${CARGO_TARGET_DIR:-$root/target}"

now_ms() {
  if [ -n "${EPOCHREALTIME:-}" ]; then
    local t="${EPOCHREALTIME/[.,]/}"
    echo $((10#$t / 1000))
  else
    echo $(($(date +%s) * 1000))
  fi
}

start="$(now_ms)"

count=0
if [ -d "$stdlib" ]; then
  # `-type f` never matches a symbolic link and `find` does not follow them: the same rule as
  # `sal --stdlib`.
  count="$(find "$stdlib" -type f -name '*.sal' | wc -l | tr -d ' ')"
fi
if [ "$count" -eq 0 ]; then
  echo "stdlib_sal: no .sal files under $stdlib yet; nothing to check (0 ms)"
  exit 0
fi

sal_bin="${SAL_BIN:-}"
if [ -z "$sal_bin" ] && [ "${SAL_STDLIB_REBUILD:-0}" != "1" ]; then
  for candidate in "$target/debug/sal" "$target/release/sal"; do
    if [ -x "$candidate" ]; then
      sal_bin="$candidate"
      break
    fi
  done
fi
if [ -z "$sal_bin" ]; then
  echo "stdlib_sal: building sal (cargo build -p sal-cli)"
  cargo build -q -p sal-cli
  sal_bin="$target/debug/sal"
fi
if [ ! -x "$sal_bin" ]; then
  echo "stdlib_sal: no executable sal at $sal_bin" >&2
  exit 1
fi

echo "stdlib_sal: $count .sal file(s) under $stdlib with $sal_bin"
"$sal_bin" check --stdlib="$stdlib"
"$sal_bin" test --stdlib="$stdlib" "$@"

end="$(now_ms)"
echo "stdlib_sal: OK — check + test of $count file(s) in $((end - start)) ms"
