#!/usr/bin/env python3
"""verify.py scan | ledger DIR full|trial | axioms FILE"""
import glob, hashlib, os, re, sys

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
LEAN = os.path.join(ROOT, "lean")

def fail(msg):
    print("FAIL:", msg)
    sys.exit(1)

def sha(p):
    return hashlib.sha256(open(p, "rb").read()).hexdigest()

def strip_comments(s):
    out, i, depth, n = [], 0, 0, len(s)
    tok = re.compile(r'/-|-/|--|"|\n')
    while i < n:
        m = tok.search(s, i)
        if not m:
            if not depth:
                out.append(s[i:])
            break
        if not depth:
            out.append(s[i:m.start()])
        t, i = m[0], m.end()
        if t == "/-":
            depth += 1
        elif t == "-/" and depth:
            depth -= 1
        elif depth:
            pass
        elif t == "--":
            j = s.find("\n", i)
            i = n if j < 0 else j
        elif t == '"':
            while i < n and s[i] != '"':
                i += 2 if s[i] == "\\" else 1
            i += 1
        else:
            out.append(t)
    return "".join(out)

def scan():
    bad = re.compile(r"\bsorry\b|\bsorryAx\b|\bnative_decide\b|\bofReduceBool\b|skipKernelTC|^\s*(?:private\s+|protected\s+)?axiom\s", re.M)
    files = glob.glob(os.path.join(LEAN, "LRSpectrumFull", "**", "*.lean"), recursive=True)
    hits = [(f, m[0]) for f in files for m in bad.finditer(strip_comments(open(f).read()))]
    if hits:
        fail("forbidden tokens: %s" % hits[:20])
    print("scan: %d source files, no sorry / native_decide / added axiom" % len(files))

def ledger(d, mode):
    rows = {}
    for f in glob.glob(os.path.join(d, "ledger-*.tsv")):
        for line in open(f):
            r = line.rstrip("\n").split("\t")
            if r[0] in rows:
                fail("compiled twice: " + r[0])
            rows[r[0]] = r
    mods = open(os.path.join(LEAN, "modules.txt")).read().split()
    negs = open(os.path.join(LEAN, "negative_controls.txt")).read().split()
    if mode == "full":
        missing = [m for m in mods + negs if m not in rows]
        if missing:
            fail("%d modules not compiled in this run: %s" % (len(missing), missing[:10]))
    run = os.environ["GITHUB_RUN_ID"]
    olean_root = os.path.join(LEAN, ".lake", "build", "lib", "lean")
    for m, r in rows.items():
        rel = m.replace(".", "/")
        if r[6] != run:
            fail("ledger line from another run: " + m)
        if r[1] != sha(os.path.join(LEAN, rel + ".lean")):
            fail("source hash mismatch: " + m)
        if r[2] != sha(os.path.join(olean_root, rel + ".olean")):
            fail("olean hash mismatch: " + m)
    present = glob.glob(os.path.join(olean_root, "LRSpectrumFull", "**", "*.olean"), recursive=True)
    extra = [p for p in present if os.path.relpath(p, olean_root)[:-6].replace("/", ".") not in rows]
    if extra:
        fail("compiled files without a ledger line: %s" % extra[:10])
    with open(os.path.join(ROOT, "out", "ledger-all.tsv"), "w") as f:
        for m in mods + negs:
            if m in rows:
                f.write("\t".join(rows[m]) + "\n")
    secs = sum(float(r[3]) for r in rows.values())
    print("ledger (%s): %d modules compiled in run %s (%d of modules.txt, %d negative controls); %.2f h summed"
          % (mode, len(rows), run, sum(m in rows for m in mods), sum(m in rows for m in negs), secs / 3600))
    for r in sorted(rows.values(), key=lambda r: -float(r[3]))[:10]:
        print("  slow", r[0], r[3] + "s", int(r[4]) // 1024, "MB", r[8])
    for r in sorted(rows.values(), key=lambda r: -int(r[4]))[:5]:
        print("  big ", r[0], int(r[4]) // 1024, "MB")

THEOREMS = ["theoremA7_unconditional", "theoremA7prim_unconditional",
            "theoremA7_iff_unconditional", "ML_shapes7_eq_unconditional"]

def axioms(path):
    text = " ".join(open(path).read().split())
    for t in THEOREMS:
        m = re.search(r"'LRSpectrumFull\.Sext7\.%s' depends on axioms: \[([^\]]*)\]" % t, text)
        if not m:
            fail("no axiom line for " + t)
        got = sorted(x.strip() for x in m[1].split(","))
        if got != sorted(["propext", "Classical.choice", "Quot.sound"]):
            fail("%s uses axioms %s" % (t, got))
        print("axioms ok:", t, got)

if sys.argv[1] == "scan":
    scan()
elif sys.argv[1] == "ledger":
    ledger(sys.argv[2], sys.argv[3])
else:
    axioms(sys.argv[2])
