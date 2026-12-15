'use strict';

const { scanBlocks } = require('./blocks');

let vscode = null;
try { vscode = require('vscode'); } catch (_) {}

const computeBlockPairs = (text) => scanBlocks(text).pairs;
const computeEndLabels = (text) => scanBlocks(text).labels;

function matchPairsForCursor(pairs, line, ch) {
  const exact = pairs.filter((p) =>
    (p.openLine === line && ch >= p.openStart && ch <= p.openEnd) ||
    (p.closeLine === line && ch >= p.closeStart && ch <= p.closeEnd)
  );
  if (exact.length) return exact;
  let best = null, bestDist = Infinity;
  for (const p of pairs) {
    if (p.closeLine !== line) continue;
    const dist = ch < p.closeStart ? p.closeStart - ch : ch > p.closeEnd ? ch - p.closeEnd : 0;
    if (dist < bestDist) { best = p; bestDist = dist; }
  }
  return best ? [best] : [];
}

function activate(context) {
  if (!vscode) return;
  const cache = new WeakMap();
  const getScan = (doc) => {
    const hit = cache.get(doc);
    if (hit && hit.version === doc.version) return hit.data;
    const data = scanBlocks(doc.getText());
    cache.set(doc, { version: doc.version, data });
    return data;
  };
  const labelDecoType = vscode.window.createTextEditorDecorationType({
    after: { color: new vscode.ThemeColor('editorCodeLens.foreground'), fontStyle: 'italic' },
  });
  const pairDecoType = vscode.window.createTextEditorDecorationType({
    backgroundColor: new vscode.ThemeColor('editorBracketMatch.background'),
    borderWidth: '1px', borderStyle: 'solid', borderRadius: '2px',
    borderColor: new vscode.ThemeColor('editorBracketMatch.border'),
  });
  const updatePairs = (ed) => {
    if (!ed || ed.document.languageId !== 'sal') return;
    const { pairs } = getScan(ed.document);
    const seen = new Set(), ranges = [];
    for (const sel of ed.selections) {
      for (const p of matchPairsForCursor(pairs, sel.active.line, sel.active.character)) {
        if (seen.has(p)) continue;
        seen.add(p);
        ranges.push(new vscode.Range(p.openLine, p.openStart, p.openLine, p.openEnd));
        ranges.push(new vscode.Range(p.closeLine, p.closeStart, p.closeLine, p.closeEnd));
      }
    }
    ed.setDecorations(pairDecoType, ranges);
  };
  const updateLabels = (ed) => {
    if (!ed || ed.document.languageId !== 'sal') return;
    if (!vscode.workspace.getConfiguration('sal').get('endLabels.enabled', true)) return ed.setDecorations(labelDecoType, []);
    const decos = getScan(ed.document).labels.map(({ line, label, unmatched }) => {
      const pos = ed.document.lineAt(line).range.end;
      const after = unmatched ? { contentText: '  -- ' + label, color: new vscode.ThemeColor('editorWarning.foreground') } : { contentText: '  -- ' + label };
      return { range: new vscode.Range(pos, pos), renderOptions: { after } };
    });
    ed.setDecorations(labelDecoType, decos);
  };
  const updateEditor = (ed) => { updateLabels(ed); updatePairs(ed); };
  const updateAll = () => vscode.window.visibleTextEditors.forEach(updateEditor);
  updateAll();
  context.subscriptions.push(
    labelDecoType, pairDecoType,
    vscode.window.onDidChangeActiveTextEditor(updateEditor),
    vscode.window.onDidChangeVisibleTextEditors((eds) => eds.forEach(updateEditor)),
    vscode.window.onDidChangeTextEditorSelection((ev) => updatePairs(ev.textEditor)),
    vscode.workspace.onDidChangeTextDocument((ev) => vscode.window.visibleTextEditors.forEach((ed) => { if (ed.document === ev.document) updateEditor(ed); })),
    vscode.workspace.onDidChangeConfiguration((ev) => { if (ev.affectsConfiguration('sal.endLabels.enabled')) updateAll(); })
  );
}

module.exports = { activate, deactivate() {}, computeEndLabels, computeBlockPairs, matchPairsForCursor };
