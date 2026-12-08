#!/usr/bin/env python3
"""Split lean/modules.txt into jobs.  plan.py lists DIR KIND  writes one module list; plan.py matrix MODE prints matrices.
Kinds: base | body-P<p> | top-P<p> | light-P<p>[+P<q>...] | final | final-trial | neg | neg-trial"""
import json, os, re, sys

LEAN = os.path.join(os.path.dirname(__file__), "..", "..", "lean")
HEAVY = [241, 233, 239, 227, 229, 223, 211]          # body job, then a separate job for Top
LIGHT = ["P199", "P197", "P193", "P191+P71", "P179+P149", "P181+P151+P139",
         "P173+P163+P137", "P167+P157+P131+P127+P107+P101+P103"]   # packed by measured times

def read(name):
    return open(os.path.join(LEAN, name)).read().split()

def imports(m):
    text = open(os.path.join(LEAN, m.replace(".", "/") + ".lean")).read()
    return [x for x in re.findall(r"^import\s+(\S+)", text, re.M) if x.startswith("LRSpectrumFull")]

def classify():
    mods = read("modules.txt")
    prime = {}                                       # module -> set of primes in its import closure
    for m in mods:
        own = re.search(r"K7B\.(P\d+)\.", m)
        s = {own[1]} if own else set()
        for d in imports(m):
            s |= prime[d]                            # KeyError = modules.txt not in dependency order
        prime[m] = s
    return mods, prime

def select(kind):
    mods, prime = classify()
    neg = read("negative_controls.txt")
    if kind == "base":
        return [m for m in mods if not prime[m]]
    if kind == "final":
        return [m for m in mods if len(prime[m]) > 1]
    if kind == "neg":
        return neg
    if kind == "neg-trial":
        return [m for m in neg if ".P71." in m]
    if kind == "final-trial":
        return []
    typ, ps = kind.split("-", 1)
    own = [m for m in mods if len(prime[m]) == 1 and next(iter(prime[m])) in ps.split("+")]
    if typ == "light":
        return own
    cut = own.index("LRSpectrumFull.Sext6.K7B.%s.Top" % ps)
    return own[:cut] if typ == "body" else own[cut:]

def check_partition():
    mods, _ = classify()
    kinds = ["base", "final"] + ["light-" + x for x in LIGHT] + \
            [t + "-P%d" % p for p in HEAVY for t in ("body", "top")]
    got = [m for k in kinds for m in select(k)]
    assert len(got) == len(set(got)) and set(got) == set(mods), "shards do not partition modules.txt"

if sys.argv[1] == "lists":
    outdir, kind = sys.argv[2], sys.argv[3]
    os.makedirs(outdir, exist_ok=True)
    with open(os.path.join(outdir, kind + ".txt"), "w") as f:
        f.write("".join(m + "\n" for m in select(kind)))
else:
    check_partition()
    if sys.argv[2] == "trial":
        heavy = [{"prime": "P241", "runner": "ubuntu-24.04", "prefix": ""},
                 {"prime": "P241", "runner": "ubuntu-24.04-arm", "prefix": "alt-"}]
        light = ["P149", "P71"]
    else:
        runner = os.environ.get("HEAVY_RUNNER") or "ubuntu-24.04"
        heavy = [{"prime": "P%d" % p, "runner": runner, "prefix": ""} for p in HEAVY]
        light = LIGHT
    print("heavy=" + json.dumps(heavy))
    print("light=" + json.dumps(light))
