"""Build the extension one module at a time, then check its public theorem."""

import argparse
import re
import shutil
import subprocess
import tempfile
from graphlib import TopologicalSorter
from pathlib import Path

PACKAGE = Path(__file__).resolve().parents[1]
FROZEN = Path("papers/three_type_chores_efx/lean")
THEOREM = "ThreeExc.three_agents_three_exceptions_efx0"


def replay(package, lake):
    frozen = package.parents[1] / FROZEN
    sources = [package / "ThreeExc.lean", *sorted((package / "ThreeExc").glob("*.lean")),
               *sorted((frozen / "ThreeTypeChoresEFX").glob("*.lean"))]
    modules = {}
    for path in sources:
        module = path.stem if path.parent == package else f"{path.parent.name}.{path.stem}"
        modules[module] = path
    deps = {module: [m for m in re.findall(r"^import ([\w.]+)$", path.read_text(), re.M)
                     if m in modules] for module, path in modules.items()}
    for module in TopologicalSorter(deps).static_order():
        subprocess.run([lake, "--no-cache", "--wfail", "build", f"+{module}"],
                       cwd=package, check=True)
    subprocess.run([lake, "--no-build", "--wfail", "build"], cwd=package, check=True)
    check = subprocess.run(
        [lake, "env", "lean", "-j1", "-DwarningAsError=true", "audit/CheckStatement.lean"],
        cwd=package, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    print(check.stdout, end="", flush=True)
    check.check_returncode()
    match = re.search(rf"^'{re.escape(THEOREM)}' depends on axioms: \[([^\]]*)\]$", check.stdout, re.M)
    if not match or set(match[1].split(", ")) - {"propext", "Classical.choice", "Quot.sound"}:
        raise SystemExit("Missing theorem axiom report or unexpected axiom")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fresh", action="store_true",
                        help="rebuild from sources in a temporary directory and preserve the working cache")
    args = parser.parse_args()
    version = (PACKAGE / "lean-toolchain").read_text().strip().split(":v")[1]
    installed = PACKAGE.parents[2] / ".toolchains" / f"lean-{version}-linux/bin/lake"
    lake = str(installed) if installed.is_file() else shutil.which("lake")
    if not lake or f"Lean version {version})" not in subprocess.check_output(
            [lake, "--version"], cwd=PACKAGE, text=True):
        raise SystemExit(f"The replay requires Lake from Lean {version}")
    if not args.fresh:
        replay(PACKAGE, lake)
        return
    with tempfile.TemporaryDirectory(prefix="efx-three-exc-") as temp:
        root = Path(temp)
        package = root / "research/lean_three_exc"
        package.mkdir(parents=True)
        for name in ["lakefile.toml", "lake-manifest.json", "lean-toolchain", "ThreeExc.lean",
                     "audit/CheckStatement.lean"]:
            dest = package / name
            dest.parent.mkdir(exist_ok=True)
            shutil.copyfile(PACKAGE / name, dest)
        for source, dest in [(PACKAGE / "ThreeExc", package / "ThreeExc"),
                             (PACKAGE.parents[1] / FROZEN / "ThreeTypeChoresEFX",
                              root / FROZEN / "ThreeTypeChoresEFX")]:
            dest.mkdir(parents=True)
            for path in source.glob("*.lean"):
                shutil.copyfile(path, dest / path.name)
        replay(package, lake)


if __name__ == "__main__":
    main()
