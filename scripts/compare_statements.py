# Goldberg Revisited (DICTO, with Claude (Anthropic)): check that every theorem stated in Challenge.lean is stated
# word for word in Solution.lean, and that the whole definitions block of Challenge.lean (from `namespace` to
# `-- END DEFINITIONS`) is copied verbatim, in one piece, into the one library module GoldbergRevisited/Statement.lean,
# with no definition of the same name anywhere else in the library. Lean names the auxiliary proof terms of a file
# after the first definition that needs one (e.g. `intShift._proof_1`) and reuses them, so definitions that read the
# same but are split across modules give different constants, and the comparator rejects them.
# Usage: python3 compare_statements.py <Challenge.lean> <Solution.lean> <dir containing GoldbergRevisited/>
import re, sys, os
ch, so, root = sys.argv[1], sys.argv[2], sys.argv[3]
norm = lambda t: ' '.join(t.split())
def theorems(text):
    out = {}
    for m in re.finditer(r'^theorem (\S+)(.*?):=', text, re.S | re.M):
        out[m.group(1)] = norm(m.group(0))
    return out
def defs(text):
    out = {}
    for m in re.finditer(r'^((?:noncomputable )?def (\S+).*?)(?=\n\n|\n/-|\n--|\Z)', text, re.S | re.M):
        out[m.group(2)] = norm(m.group(1))
    return out
C, S = open(ch).read(), open(so).read()
tc, ts = theorems(C), theorems(S)
bad = 0
for n, t in tc.items():
    if ts.get(n) != t:
        bad += 1; print('THEOREM DIFFERS OR MISSING:', n)
stmt = open(os.path.join(root, 'GoldbergRevisited', 'Statement.lean')).read()
block = C[C.index('namespace GoldbergRevisited'):C.index('-- END DEFINITIONS')].rstrip()
if block not in stmt:
    bad += 1; print('DEFINITIONS BLOCK OF Challenge.lean IS NOT A VERBATIM COPY IN GoldbergRevisited/Statement.lean')
dc = defs(C[:C.index('-- END DEFINITIONS')])
dl = defs(stmt)
for n, t in dc.items():
    if dl.get(n) != t:
        bad += 1; print('DEFINITION DIFFERS OR MISSING:', n)
libdir = os.path.join(root, 'GoldbergRevisited')
for f in sorted(os.listdir(libdir)):
    if f.endswith('.lean') and f != 'Statement.lean':
        src = open(os.path.join(libdir, f)).read()
        for n in dc:
            if re.search(r'^(?:noncomputable )?(?:def|abbrev) ' + re.escape(n) + r'\b', src, re.M):
                bad += 1; print('DEFINITION ALSO IN', f + ':', n)
print('theorems', len(tc), 'definitions', len(dc))
print('FINAL ok' if bad == 0 else 'FINAL FAIL (%d)' % bad)
