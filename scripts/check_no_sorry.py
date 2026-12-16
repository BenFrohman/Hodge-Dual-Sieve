#!/usr/bin/env python3
"""Fail if any tracked .lean file contains sorry/admit/native_decide/sorryAx or declares an axiom.

Comments (line and nested block) and string literals are ignored.
Copyright (c) 2026 Benjamin Stanley Frohman. Apache-2.0.
"""
import re, subprocess, sys

def strip(s):
    out = []; i = 0; d = 0
    while i < len(s):
        if s.startswith('/-', i):
            d += 1; i += 2; continue
        if d and s.startswith('-/', i):
            d -= 1; i += 2; continue
        if d:
            i += 1; continue
        if s.startswith('--', i):
            j = s.find('\n', i); i = len(s) if j < 0 else j; continue
        if s[i] == '"':
            j = i + 1
            while j < len(s) and s[j] != '"':
                j += 2 if s[j] == '\\' else 1
            out.append('""'); i = j + 1; continue
        out.append(s[i]); i += 1
    return ''.join(out)

files = subprocess.check_output(['git', 'ls-files', '*.lean']).decode().split()
if not files:
    print("FAIL: no tracked .lean files found"); sys.exit(1)
bad = []
for f in files:
    for n, l in enumerate(strip(open(f, encoding='utf-8').read()).split('\n'), 1):
        if re.search(r'\b(sorry|admit|native_decide|sorryAx)\b', l) or \
           re.match(r'\s*(@\[[^\]]*\]\s*)?(private\s+|protected\s+|noncomputable\s+)*axiom\s', l):
            bad.append(f"{f}:{n}: {l.strip()}")
print("\n".join(bad) if bad else
      f"SORRY SCAN PASS: {len(files)} tracked .lean files, no sorry/admit/native_decide/sorryAx, no axiom declarations")
for f in files:
    print("  scanned:", f)
sys.exit(1 if bad else 0)
