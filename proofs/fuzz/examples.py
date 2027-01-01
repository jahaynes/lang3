#!/usr/bin/env python3
"""examples.py: gives every example in ../core and ../classes to the real compiler, and says where it
accepts what the model refuses or the other way around, or where it runs differently. What's known to
differ is in KNOWN. It takes under a minute. Needs lean, l3c in L3C, and LANG3_STDLIB.

Not all the examples can be written as lang3: local functions that use each other can't."""
import collections, os, re, shutil, subprocess, tempfile
from concurrent.futures import ThreadPoolExecutor

# The model's verdict, what the compiler says, and why that's all right.
KNOWN = [
    ("accepted", r"linear T[457]\b.*(can't be dropped|no such instance)|(can't be dropped|no such instance|needs Drop).*linear T[457]\b|Copy \(linear T[457]\b", "what's declared linear never has Drop or Copy, and the model lets it be said"),
    ("accepted", r"has kind \* -> \*, but class Copy", "the model can ask for a Copy of every f a"),
    ("accepted", r"type of method \w+ can only say Any or Drop", "a method can't ask for classes"),
    ("accepted", r"the superclasses of .* form a cycle", "classes can't extend each other"),
    ("accepted", r"could be ordinary, so it can't have in it", "a class's method says Any a for what's linear only where f is: SMethod.own, and not any"),
    ("refused [LFunctor List]", r"^$", "the same"),
    ("untyped main: view, and not", r"^$", "a lambda needn't say view, for what's ordinary"),
]
HEAD = '''import Core.Int qualified as I
import Core.Allocator qualified as A (linearHeld)

say : Int ->IO Int
say n =
    putLine (I.toDecimal n)
    0

'''

def programs(tmp):
    here = os.path.dirname(os.path.abspath(__file__))
    for f in ("core", "classes"):
        for x in os.listdir(os.path.join(here, "..", f)):
            if x.endswith(".lean"): shutil.copy(os.path.join(here, "..", f, x), tmp)
    s = open(tmp + "/Infer.lean").read().replace("def verdict : Verdict :=", "def verdict0 : Verdict :=")
    at = s.rindex("end Core")
    open(tmp + "/Infer.lean", "w").write(s[:at] + open(os.path.join(here, "print.lean.txt")).read() + s[at:])
    def lean(x):
        p = subprocess.run([os.environ.get("LEAN", "lean"), "-o", x + ".olean", x + ".lean"], cwd=tmp, env={**os.environ, "LEAN_PATH": tmp}, capture_output=True, text=True)
        if p.returncode: raise SystemExit(x + ".lean: " + p.stdout[-2000:])
        return p.stdout + p.stderr
    for x in ("Language", "Soundness", "Check", "Infer"): lean(x)
    said = [lean("Examples")]
    with ThreadPoolExecutor(2) as pool: said += pool.map(lean, ("Algorithms", "Signatures"))
    found = {}
    for p in "".join(said).split("%%PROGRAM\n")[1:]:
        verdict, main, out, body = p.split("\n", 3)
        found.setdefault(re.split(r"\n(?:\w+\.lean:|'Core)", body)[0], (verdict[2:], main == "%%main", out[2:]))
    return list(found.items())

def real(b, body, main):
    """Whether it's accepted, and why not or what it does."""
    open(b + ".l3", "w").write(HEAD + body + "\n\nmain () =\n" + ('    let r = zmain ()\n    putLine (I.toDecimal r)\n    putLine (I.toDecimal (A.linearHeld ()))\n' if main else "    ()\n"))
    p = subprocess.run([os.environ["L3C"], "--debug", "-I", os.environ["LANG3_STDLIB"], "-o", b, b + ".l3"], capture_output=True, text=True)
    if p.returncode: return False, p.stderr.strip()
    if not main: return True, "-"
    try: q = subprocess.run([b], capture_output=True, text=True, timeout=10)
    except subprocess.TimeoutExpired: return True, "timeout"
    ls = q.stdout.split("\n")[:-1]
    return True, "error, said [%s]" % ", ".join(ls) if q.returncode else "%s, said [%s], holds %s" % (ls[-2], ", ".join(ls[:-2]), ls[-1])

if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        ps = programs(tmp)
        can = [p for p in ps if "MUTUAL" not in p[0]]
        with ThreadPoolExecutor(int(os.environ.get("JOBS", "4"))) as pool:
            rs = list(pool.map(lambda a: real("%s/p%d" % (tmp, a[0]), a[1][0], a[1][1][1]), enumerate(can)))
        count = collections.Counter()
        for (body, (verdict, main, out)), (ok, info) in zip(can, rs):
            why = "" if ok else info
            if ok == (verdict == "accepted") and (not ok or out in ("-", info)): count["the same"] += 1
            elif ok != (verdict == "accepted") and any(verdict.startswith(v) and re.search(w, why, re.S) for v, w, _ in KNOWN): count["known to differ"] += 1
            else:
                count["DIFFERENT"] += 1
                print("DIFFERENT: the model says %s %s\nand the compiler %s %s, for\n%s\n" % (verdict, out, "accepts it:" if ok else "refuses it:", info, body[body.rfind("\nzmain"):]))
        print("%d examples, %d of them skipped: %s" % (len(ps), len(ps) - len(can), ", ".join("%d %s" % (n, k) for k, n in count.items())))
        raise SystemExit(count["DIFFERENT"] > 0)
