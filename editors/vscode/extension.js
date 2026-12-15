'use strict';

let vscode = null;
try { vscode = require('vscode'); } catch (_) {}

const MAX_LEN = 48;
const summarize = (t) => {
  const s = t.replace(/\s+/g, ' ').trim();
  return s.length <= MAX_LEN ? s : s.slice(0, MAX_LEN - 3).trimEnd() + '...';
};

function tokenizeLine(line) {
  const tokens = [];
  let codeEnd = line.length;
  for (let i = 0; i < line.length; ) {
    const ch = line[i];
    if (ch === ' ' || ch === '\t') { i += 1; }
    else if (ch === '-' && line[i + 1] === '-') { codeEnd = i; break; }
    else if (ch === '"') {
      const start = i++;
      while (i < line.length && line[i] !== '"') i += line[i] === '\\' ? 2 : 1;
      if (i < line.length) i += 1;
      tokens.push({ kind: 'str', text: line.slice(start, i), start, end: i });
    } else if (/[A-Za-z_]/.test(ch)) {
      const start = i++;
      while (i < line.length && /[A-Za-z0-9_]/.test(line[i])) i += 1;
      tokens.push({ kind: 'word', text: line.slice(start, i), start, end: i });
    } else if (ch === ':' && line[i + 1] === ':') {
      tokens.push({ kind: 'punct', text: '::', start: i, end: i + 2 });
      i += 2;
    } else {
      tokens.push({ kind: 'punct', text: ch, start: i, end: i + 1 });
      i += 1;
    }
  }
  return { tokens, code: line.slice(0, codeEnd) };
}

function extractParens(code, openPos) {
  let depth = 0, inStr = false;
  for (let i = openPos; i < code.length; i += 1) {
    const ch = code[i];
    if (inStr) { if (ch === '\\') i += 1; else if (ch === '"') inStr = false; }
    else if (ch === '"') inStr = true;
    else if (ch === '(') depth += 1;
    else if (ch === ')' && --depth === 0) return code.slice(openPos, i + 1);
  }
  return code.slice(openPos).trim();
}

function computeEndLabels(text) {
  const lines = text.split(/\r?\n/), stack = [], labels = [];
  for (let lineIdx = 0; lineIdx < lines.length; lineIdx += 1) {
    const { tokens, code } = tokenizeLine(lines[lineIdx]);
    for (let i = 0; i < tokens.length; i += 1) {
      const tok = tokens[i];
      if (tok.kind !== 'word') continue;
      const prev = i > 0 ? tokens[i - 1] : null;
      const next = i + 1 < tokens.length ? tokens[i + 1] : null;
      if (prev && (prev.text === '.' || prev.text === '::')) continue;
      const w = tok.text;
      const atDecl = i === 0 || (i === 1 && (prev.text === 'private' || prev.text === 'public'));
      if (w === 'end') {
        if (!stack.length) labels.push({ line: lineIdx, label: 'unmatched end', unmatched: true });
        else { const open = stack.pop(); if (lineIdx > open.line) labels.push({ line: lineIdx, label: open.label, unmatched: false }); }
      } else if (w === 'function') {
        if ((prev && prev.text === 'extern') || (stack.length && stack[stack.length - 1].kind === 'interface')) continue;
        const lbl = next && next.text === '(' ? summarize('function' + extractParens(code, next.start))
          : next && next.kind === 'word' ? 'function ' + next.text : 'function';
        stack.push({ kind: 'function', line: lineIdx, label: lbl });
      } else if (w === 'record' || w === 'choice' || w === 'interface') {
        stack.push({ kind: w, line: lineIdx, label: next && next.kind === 'word' ? w + ' ' + next.text : w });
      } else if (w === 'namespace' && i === 0 && next && next.kind === 'word') {
        let ns = next.text;
        for (let k = i + 2; k + 1 < tokens.length && tokens[k].text === '.' && tokens[k + 1].kind === 'word'; k += 2) ns += '.' + tokens[k + 1].text;
        stack.push({ kind: 'namespace', line: lineIdx, label: 'namespace ' + ns });
      } else if (w === 'test' && atDecl && next && next.kind === 'str') {
        stack.push({ kind: 'test', line: lineIdx, label: summarize('test ' + next.text) });
      } else if (w === 'law' && atDecl && next && next.kind === 'word' && tokens[i + 2] && tokens[i + 2].text === '(') {
        stack.push({ kind: 'law', line: lineIdx, label: 'law ' + next.text });
      } else if (w === 'if' && !(prev && prev.text === 'else')) {
        const cond = code.slice(tok.end).trim();
        stack.push({ kind: 'if', line: lineIdx, label: summarize(cond ? 'if ' + cond : 'if') });
      } else if (w === 'match' || w === 'while' || w === 'for') {
        const tail = code.slice(tok.end).trim();
        stack.push({ kind: w, line: lineIdx, label: summarize(tail ? w + ' ' + tail : w) });
      }
    }
  }
  return labels;
}

function activate(context) {
  if (!vscode) return;
  const decoType = vscode.window.createTextEditorDecorationType({
    after: { color: new vscode.ThemeColor('editorCodeLens.foreground'), fontStyle: 'italic' },
  });
  const update = (ed) => {
    if (!ed || ed.document.languageId !== 'sal') return;
    if (!vscode.workspace.getConfiguration('sal').get('endLabels.enabled', true)) return ed.setDecorations(decoType, []);
    const decos = computeEndLabels(ed.document.getText()).map(({ line, label, unmatched }) => {
      const pos = ed.document.lineAt(line).range.end;
      const after = unmatched ? { contentText: '  -- ' + label, color: new vscode.ThemeColor('editorWarning.foreground') } : { contentText: '  -- ' + label };
      return { range: new vscode.Range(pos, pos), renderOptions: { after } };
    });
    ed.setDecorations(decoType, decos);
  };
  const updateAll = () => vscode.window.visibleTextEditors.forEach(update);
  updateAll();
  context.subscriptions.push(
    decoType,
    vscode.window.onDidChangeActiveTextEditor(update),
    vscode.window.onDidChangeVisibleTextEditors((eds) => eds.forEach(update)),
    vscode.workspace.onDidChangeTextDocument((ev) => vscode.window.visibleTextEditors.forEach((ed) => { if (ed.document === ev.document) update(ed); })),
    vscode.workspace.onDidChangeConfiguration((ev) => { if (ev.affectsConfiguration('sal.endLabels.enabled')) updateAll(); })
  );
}

module.exports = { activate, deactivate() {}, computeEndLabels };
