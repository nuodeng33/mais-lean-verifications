"""Usage: python3 replay.py MATHLIB_CHECKOUT NEW_OUTPUT_DIR [LEAN_EXECUTABLE]."""
import hashlib, json, os, re, subprocess, sys
from pathlib import Path
here = Path(__file__).resolve().parent
math, out = [Path(x).resolve() for x in sys.argv[1:3]]
lean = sys.argv[3] if len(sys.argv) == 4 else "lean"
sha = lambda f: hashlib.sha256(f.read_bytes()).hexdigest()
git = lambda p: subprocess.check_output(["git", "-C", p, "rev-parse", "HEAD"], text=True).strip()
assert git(math) == "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"
assert "0b77e12952ad39077d80d8bd6b66d601f225c321" in subprocess.check_output([lean, "--version"], text=True)
deps = [math]
for pkg in json.loads((here / "mathlib-lake-manifest.json").read_text())["packages"]:
    p = math / ".lake" / "packages" / pkg["name"]
    assert git(p) == pkg["rev"], pkg["name"]
    deps.append(p)
paths = [p / ".lake" / "build" / "lib" / "lean" for p in deps]
paths = [p for p in paths if p.is_dir()]
assert all(not list(p.glob("O53*.olean")) for p in paths)
out.mkdir()
logs = out / "logs"
logs.mkdir()
env = {k: v for k, v in os.environ.items() if not k.startswith("LEAN")}
env.update(LEAN_PATH=os.pathsep.join(map(str, [out] + paths)), LEAN_NUM_THREADS="1")
rows = [l.split("\t") for l in (here / "modules.tsv").read_text().splitlines()]
assert len(rows) == len({f for m, f, h in rows}) == 123
for i, (m, f, h) in enumerate(rows, 1):
    p = here / "sources" / f
    assert m + ".lean" == f and Path(f).name == f and sha(p) == h
    o = out / (m + ".olean")
    print(f"{i}/123 START {m}", flush=True)
    r = subprocess.run([lean, "--trust=0", "-j1", "-o", str(o), f],
        cwd=here / "sources", env=env, capture_output=True, text=True)
    log = r.stdout + r.stderr
    (logs / (m + ".log")).write_text(log)
    if r.returncode or not o.is_file():
        raise SystemExit(log)
    assert not re.search(r"sorryAx|declaration uses .sorry.|(?:^|\n).*error:", log), m
    reports = re.findall(r"depends on axioms: \[([^\]]*)\]", log)
    plain = re.findall(r"does not depend on any axioms", log)
    assert len(reports) + len(plain) == len(re.findall(r"^\s*#print\s+axioms\s+", p.read_text(), re.M))
    for names in reports:
        assert {x.strip() for x in names.split(",")} <= {"propext", "Classical.choice", "Quot.sound"}
    print(f"{i}/123 PASS {m}", flush=True)
print("All 123 audited sources rebuilt.")
