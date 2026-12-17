# `packages/sal-ui`: platform-neutral declarative UI (`sal-ui/v1`)

`sal-ui` describes **what** an app shows and **what** it wants done, in pure SAL records and
choices. It contains no markup, stylesheet, or host-platform API. A host decides **how** to show it.
In Phase 2 that host is the web projection in [`packages/sal-web`](../sal-web/README.md); native
mobile and desktop hosts in Phase 3 read the same values.

All files share `namespace sal.ui`. Builders need `effects [alloc]`; style presets are pure.

| File | Contents |
| --- | --- |
| [`style.sal`](./style.sal) | Token choices (`Tone`, `Surface`, `Space`, `Radius`, `Align`, `Justify`, `TextSize`, `FontWeight`, `MaxWidth`), the `UiStyle` record, `defaultStyle()`, presets (`cardStyle`, `glassCardStyle`, `pillStyle`, `buttonPrimaryStyle`, `buttonGhostStyle`, `codeBlockStyle`, `pageContainerStyle`) and wire token names |
| [`types.sal`](./types.sal) | `NodeKind` (17 primitives), the flat `UiNodeRec` / `UiTree` arena, `AppCmd`, `SalEventKind`, `SalEvent`, `SalFrame` |
| [`builders.sal`](./builders.sal) | `uiTreeNew`, `addChild`, one builder per primitive, `frameNew` / `pushCmd`, one `cmd*` constructor per `AppCmd` |
| [`codec.sal`](./codec.sal) | `encodeFrame(SalFrame) -> String` and `decodeEvent(String) -> Result<SalEvent, String>` over `stdlib::json` |
| [`tests_ui.sal`](./tests_ui.sal) | Golden wire tests for every primitive and command, fail-closed event decoding, 3000-deep trees, and a mini counter/todo app (`sal.ui.demo`) |

## Flat arena tree

A `UiTree` is one `List<UiNodeRec>`. Each node stores `parent`, `firstChild`, `lastChild`,
`nextSibling` and `childCount` as indices, so building and encoding never recurse, and tree depth
is limited only by memory (the same on native and WASM). Builders return node ids:

```sal
use sal::ui as ui

namespace app
  function counterView(count: Int) returns ui::SalFrame effects [alloc]
  do
    var t = ui::uiTreeNew()
    let page = ui::col(edit t, ui::pageContainerStyle())
    let label = ui::text(edit t, stdlib::text::formatInt64(count as Int64), ui::defaultStyle())
    let _ = ui::addChild(edit t, page, label)
    let inc = ui::button(edit t, "inc", "+1", ui::buttonPrimaryStyle())
    let _ = ui::addChild(edit t, page, inc)
    var frame = ui::frameNew("Counter", t, page)
    ui::pushCmd(edit frame, ui::cmdKvSet("save", "count", "1"))
    return frame
  end
end
```

`addChild` fails closed (returns `false`) for unknown ids, self-links, cycles, a child that already
has a parent, and parents whose kind cannot hold children. Only `row`, `col`, `stack`, `scroll`,
`grid`, `box`, `button` and `link` accept children.

Bind each node to a local before you call `addChild`: SAL's aliasing rules reject
`ui::addChild(edit t, page, ui::text(edit t, ...))`.

`setKey`, `setId` and `setDisabled` patch one field of an existing node and return `false` for an
unknown id. Use `setId` to give a `link`, `island`, `box` or any other node an event `id`.

## Routing and links

[`route.sal`](./route.sal) decodes `+` as a space only in query strings (`parseQuery`). Path
params from `matchPattern` keep it: `/tags/a+b` gives `a+b`. `matchPattern` misses when a decoded
`:param` contains `/`, `\`, a control byte (`< 0x20` or `0x7F`), or is `.` or `..`.
`isSafeHref` in [`href.sal`](./href.sal) applies the same character rules as `sal-web`'s
`isSafeUrl`: it rejects ASCII controls and spaces, `\`, the C1 controls `U+0080..U+009F` and
`U+2028` / `U+2029`.

## Wire format (`sal-ui/v1`)

`encodeFrame` emits compact JSON. Its key order is fixed, so the output is byte-stable:

```json
{"v":1,"title":"Counter","tree":{"k":"col","s":{"pad":"xl","gap":"lg","align":"stretch","maxW":"lg"},
 "c":[{"k":"text","text":"0"},{"k":"button","id":"inc","text":"+1","s":{"tone":"accent", "...": "..."}}]},
 "cmds":[{"k":"kv_set","id":"save","key":"count","value":"1"}]}
```

- **`UiNode`**: `k` is always present. The fields `key`, `id`, `text`, `href`, `src`, `alt`,
  `placeholder`, `value`, `island` and `chunk` are omitted when empty. `checked` and `disabled`
  are omitted when false, and `level` (headings, clamped to `1..4`) is omitted when 0. `c` is
  omitted for nodes without children. Only nodes reachable from `SalFrame.root` are encoded, in
  breadth-first order with no recursion. An invalid root encodes as `{"k":"box"}`.
- **`s`** (style): omitted entirely when every field is unset. Each token is written only when set:
  `tone` (`Default` is omitted), `surface`, `pad`, `gap`, `radius`, `align`, `justify`, `size`,
  `weight` and `maxW` (each `Unset` is omitted), `cols` (clamped to `0..12`, omitted when 0), and
  `grow` / `wrap` / `mono` (omitted when false). The token value `"none"` comes from
  `Surface::Bare`, `Space::Zero`, `Radius::Square` and `MaxWidth::Unbounded`. These variants are not
  named `None`, because that would shadow `Option::None` inside `sal.ui`. `TextSize::Xl2` and
  `TextSize::Xl3` encode as `"2xl"` and `"3xl"`.
- **`AppCmd`**: `navigate`, `title`, `kv_get`, `kv_set`, `kv_del`, `db_get`, `db_put`, `db_del`,
  `db_list`, `http_fetch`, `cookie_get`, `cookie_set`, `prefetch_chunk`, `clipboard_copy`. Each
  command writes all of its fields, including `"replace":false` and `"body":""`, except
  `cookie_set.maxAge`: a negative `maxAge` (use `-1`) omits the key and sets a session cookie
  that the browser drops on close, `0` writes `"maxAge":0` and deletes the cookie, and `N > 0`
  writes `"maxAge":N` for a cookie that persists `N` seconds.
- **`SalEvent`** (host to SAL): `decodeEvent` requires a JSON object with a string `kind` from
  `click`, `input`, `toggle`, `submit`, `route`, `kv`, `db`, `http`, `cookie`, `clipboard` or
  `timer`. Optional fields default as follows: `id` and `value` to `""`, `checked` and `ok` to
  `false`, and `status` to `0`. A wrong field type, a `status` outside `0..999`, more than 16
  keys, malformed JSON, or an unknown or wrongly cased kind returns `Err`. Unknown extra keys are
  ignored. If a key appears twice, the last value wins: `stdlib::json` dedups keys the way
  JavaScript's `JSON.parse` does, so the host and SAL read the same value.

## Check, test, build

```sh
sal check --stdlib packages/sal-ui/
sal fmt --check packages/sal-ui/
sal test --stdlib --filter sal::ui packages/sal-ui/
sal build --target wasm --stdlib --entry sal::ui::demo::counterFrameLen packages/sal-ui/ -o app.wasm
```

The demo app builds to a WASM module of about 29 KB. `counterFrameLen(3)` returns the same value
(676) on the native JIT and on Node WASM.

## Known limits

- **WASM `List` / `UiTree` churn is flat:** As of the power-of-two size-class allocator (`10587216`),
  5,000 `List<Int>` push/drop cycles and 2,000 50-node `UiTree` build/encode/drop cycles stay flat at
  2 WASM pages (`131,072` bytes) with `sal_rt_live_allocations() == 0` (including namespaced externs).
- **Dynamic `String`s stored inside container/record fields:** `sal-mir` currently treats a `String`
  inside a `List` or record field as plain data (`ChildKind::Plain`), so dynamically constructed
  per-node strings (as opposed to interned string literals) are not reclaimed on either Native or
  WASM yet. Long-running hosts should build each frame from a fresh tree, call `uiTreeDrop` after
  encoding, and prefer static literals for repeated labels until `sal-mir` adds `String` child
  ownership.
- `stdlib::json::parse` caps nesting at 128 levels. `encodeFrame` has no depth limit, but a host
  that parses deeper frames needs its own parser.
