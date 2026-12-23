"""Rebuild the optional Weierstrass proof using the pinned FLT sources.

Run under lake env in the ACSP project after lake build. The supplied FLT
checkout stays untouched. No third-party executable or compiled file is copied.
"""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
BRIDGE = ("GroupBridge", "CurveOpenDimension", "ChartBridge", "PointBridge",
          "WeierstrassBridge", "TheoremA")
CHECK = {"WeierstrassBridge": ("ACSP.WeierstrassBridge.model",),
         "TheoremA": ("ACSP.Arithmetic.TheoremA.with_weierstrass_curve",
                      "ACSP.Arithmetic.TheoremA.with_weierstrass_classical",
                      "ACSP.Arithmetic.TheoremA.with_weierstrass_all_levels")}


def port(source):
    """The Mathlib coefficient function now takes the polynomial first."""
    for old, new in [
        ("MvPolynomial.coeff d p", "p.coeff d"),
        ("MvPolynomial.coeff d a", "a.coeff d"),
        ("MvPolynomial.coeff 0 p", "p.coeff 0"),
        ("MvPolynomial.coeff_zero]", "MvPolynomial.coeff_zero, Finsupp.zero_apply]"),
        ("coeff (d + Finsupp.single 1 m) (X 1 ^ m * a) = coeff d a",
         "(X 1 ^ m * a).coeff (d + Finsupp.single 1 m) = a.coeff d"),
        ("coeff (d + Finsupp.single 1 m) (X 0 ^ n * b)",
         "(X 0 ^ n * b).coeff (d + Finsupp.single 1 m)"),
    ]:
        source = source.replace(old, new)
    return source


def prepare(src, directory):
    sources = []
    for row in (HERE / "sources.txt").read_text().splitlines():
        digest, name = row.split()
        if Path(name).is_absolute() or ".." in Path(name).parts:
            raise ValueError(name)
        data = (src / name).read_bytes()
        if hashlib.sha256(data).hexdigest() != digest:
            raise ValueError(f"Unexpected source version for {name}")
        out = directory / name
        out.parent.mkdir(parents=True, exist_ok=True)
        if name.endswith(".lean"):
            fixed = port(data.decode()).encode()
            if data != fixed:
                fixed += b"\n-- Modified for ACSP with Mathlib 4.34.1 (coefficient notation).\n"
            data = fixed
            sources.append(name)
        out.write_bytes(data)
    for stem in BRIDGE:
        name = stem + ".lean"
        (directory / name).write_bytes((HERE / name).read_bytes())
        sources.append(name)
    return sources


def check(directory, sources):
    env = os.environ.copy()
    paths = [str(directory)] + [os.path.abspath(p) for p in
                                 env.get("LEAN_PATH", "").split(os.pathsep) if p]
    env["LEAN_PATH"] = os.pathsep.join(paths)
    for i, name in enumerate(sources, 1):
        print(f"{i}/{len(sources)}  {name}", flush=True)
        stem = Path(name).stem
        options = (["-E", "warning"] if stem in BRIDGE else
                   ["-j1", "-DautoImplicit=false", "-DmaxHeartbeats=4000000",
                    "-DsynthInstance.maxHeartbeats=400000",
                    "-Dbackward.isDefEq.respectTransparency.types=false"])
        result = subprocess.run(["lean", *options, "-o", name[:-5] + ".olean", name],
                                cwd=directory, env=env, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if result.returncode:
            raise SystemExit(result.stdout or "Lean failed")
        if stem in CHECK:
            print(result.stdout, flush=True)
            for theorem in CHECK[stem]:
                match = re.search(re.escape("'" + theorem + "' depends on axioms:") +
                                  r"\s*\[([^\]]+)\]", result.stdout)
                if not match or {a.strip() for a in match[1].split(",")} != {
                        "propext", "Classical.choice", "Quot.sound"}:
                    raise SystemExit("Unexpected axiom report for " + theorem)


if __name__ == "__main__":
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("checkout", type=Path)
    src = args.parse_args().checkout.resolve()
    (ROOT / ".lake").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=ROOT / ".lake") as work:
        check(Path(work), prepare(src, Path(work)))
