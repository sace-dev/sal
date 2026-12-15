'use strict';

const MAX_LEN = 48;
const summarize = (text) => {
  const clean = text.replace(/\s+/g, ' ').trim();
  return clean.length <= MAX_LEN ? clean : clean.slice(0, MAX_LEN - 3).trimEnd() + '...';
};

function scanString(line, start) {
  const interp = line[start] === '$';
  let i = start + (interp ? 2 : 1), brace = 0;
  while (i < line.length) {
    const ch = line[i];
    if (ch === '\\') { i += 2; continue; }
    if (interp && ch === '{') {
      if (line[i + 1] === '{') { i += 2; continue; }
      brace += 1; i += 1; continue;
    }
    if (interp && ch === '}') {
      if (brace > 0) { brace -= 1; i += 1; continue; }
      if (line[i + 1] === '}') { i += 2; continue; }
    }
    if (ch === '"' && brace === 0) return i + 1;
    if (interp && brace > 0 && ch === '"') {
      for (i += 1; i < line.length && line[i] !== '"'; ) i += line[i] === '\\' ? 2 : 1;
      if (i < line.length) i += 1;
      continue;
    }
    i += 1;
  }
  return i;
}

function tokenizeLine(line) {
  const tokens = [];
  let codeEnd = line.length;
  for (let i = 0; i < line.length; ) {
    const ch = line[i];
    if (ch === ' ' || ch === '\t') { i += 1; }
    else if (ch === '-' && line[i + 1] === '-') { codeEnd = i; break; }
    else if (ch === '"' || (ch === '$' && line[i + 1] === '"')) {
      const end = scanString(line, i);
      tokens.push({ kind: 'str', text: line.slice(i, end), start: i, end });
      i = end;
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

function scanBlocks(text) {
  const lines = text.split(/\r?\n/), stack = [], pairs = [], labels = [];
  for (let lineIdx = 0; lineIdx < lines.length; lineIdx += 1) {
    const { tokens, code } = tokenizeLine(lines[lineIdx]);
    for (let i = 0; i < tokens.length; i += 1) {
      const tok = tokens[i];
      if (tok.kind !== 'word') continue;
      const prev = i > 0 ? tokens[i - 1] : null;
      const next = i + 1 < tokens.length ? tokens[i + 1] : null;
      if (prev && (prev.text === '.' || prev.text === '::')) continue;
      const w = tok.text;
      const atDecl = i === 0 || (i === 1 && (prev.text === 'private' || prev.text === 'public' || prev.text === 'must'));
      const push = (kind, label) => stack.push({ kind, line: lineIdx, start: tok.start, end: tok.end, label });
      if (w === 'end') {
        if (!stack.length) { labels.push({ line: lineIdx, label: 'unmatched end', unmatched: true }); }
        else {
          const open = stack.pop();
          pairs.push({ openLine: open.line, openStart: open.start, openEnd: open.end, closeLine: lineIdx, closeStart: tok.start, closeEnd: tok.end, kind: open.kind, label: open.label });
          if (lineIdx > open.line) labels.push({ line: lineIdx, label: open.label, unmatched: false });
        }
      } else if (w === 'function') {
        if ((prev && prev.text === 'extern') || (stack.length && stack[stack.length - 1].kind === 'interface')) continue;
        const lbl = next && next.text === '(' ? summarize('function' + extractParens(code, next.start)) : next && next.kind === 'word' ? 'function ' + next.text : 'function';
        push('function', lbl);
      } else if (w === 'record' || w === 'choice' || w === 'interface') {
        push(w, next && next.kind === 'word' ? w + ' ' + next.text : w);
      } else if (w === 'namespace' && i === 0 && next && next.kind === 'word') {
        let ns = next.text;
        for (let k = i + 2; k + 1 < tokens.length && (tokens[k].text === '.' || tokens[k].text === '::') && tokens[k + 1].kind === 'word'; k += 2) ns += tokens[k].text + tokens[k + 1].text;
        push('namespace', 'namespace ' + ns);
      } else if (w === 'test' && atDecl && next && next.kind === 'str') {
        push('test', summarize('test ' + next.text));
      } else if (w === 'law' && atDecl && next && next.kind === 'word' && tokens[i + 2] && tokens[i + 2].text === '(') {
        push('law', 'law ' + next.text);
      } else if (w === 'if' && !(prev && prev.text === 'else')) {
        const cond = code.slice(tok.end).trim();
        push('if', summarize(cond ? 'if ' + cond : 'if'));
      } else if (w === 'match' || w === 'while' || w === 'for') {
        const tail = code.slice(tok.end).trim();
        push(w, summarize(tail ? w + ' ' + tail : w));
      }
    }
  }
  return { pairs, labels };
}

module.exports = { scanBlocks };
