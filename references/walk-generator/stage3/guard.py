#!/usr/bin/env python3
"""Text guard of a deliverable Lean file (BRIEF-EXEC §3) + the generator's own sanity.

Usage: python3 stage3/guard.py <file.lean>
Exits 0 if the file passes every check; prints all violations otherwise.
"""
import re
import sys

WORDS = ['partial', 'prefix', 'infix', 'postfix', 'macro', 'syntax', 'elab', 'attribute',
         'axiom', 'opaque', 'set_option', 'native', 'extern', 'unsafe', 'sorry', 'admit']


def main(path):
    raw = open(path, 'rb').read()
    n = len(raw)
    bad = []
    if n > 2 * 1024 * 1024:
        bad.append('size %d > 2 MiB' % n)
    text = raw.decode('utf-8')
    lines = text.split('\n')
    if '"' in text:
        bad.append('double quote present')
    ninp = sum(1 for l in lines if l.startswith('import '))
    for i, l in enumerate(lines):
        if i >= ninp and re.search(r'\bimport\b', l):
            bad.append('line %d: `import` after the import block' % (i + 1))
    for w in WORDS:
        if w == 'set_option':
            for i, l in enumerate(lines):
                if 'set_option' in l:
                    st = l.strip()
                    ok = re.fullmatch(r'set_option (maxHeartbeats|maxRecDepth) \d+ in', st)
                    if not ok:
                        bad.append('line %d: set_option not in the allowed form: %s' % (i + 1, st))
            continue
        for m in re.finditer(r'\b%s\b' % re.escape(w), text):
            ln = text.count('\n', 0, m.start()) + 1
            bad.append('line %d: forbidden word `%s`' % (ln, w))
    for i, l in enumerate(lines):
        if re.match(r'add_', l):
            bad.append('line %d: starts with add_' % (i + 1))
        for m in re.finditer(r'[A-Za-z0-9_]%', l):
            bad.append('line %d: alnum followed by %%' % (i + 1))
        if '@[' in l and '@[simp]' not in l:
            bad.append('line %d: attribute not @[simp]' % (i + 1))
    if bad:
        print('FAIL %s' % path)
        for b in bad[:40]:
            print('  ' + b)
        return 1
    print('OK %s  (%d bytes, %d lines, %d imports)' % (path, n, len(lines), ninp))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1]))
