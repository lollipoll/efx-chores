"""Check the public statement and recheck the theorem's dependencies with Nanoda.

Run after audit/replay.py has built the working copy. Requires Lake from
Lean 4.36.0, leanexport, and nanoda_bin 0.4.17 on the Lake environment's PATH.
"""

import json
import os
from pathlib import Path
import subprocess
import tempfile


def main():
    here = Path(__file__).resolve().parent
    package = here.parents[1] / "research/lean_three_exc"
    target = "PublicationCheck.literal_item_deletion"
    allowed = ["propext", "Classical.choice", "Quot.sound"]
    with tempfile.TemporaryDirectory(prefix="efx-public-statement-") as directory:
        tmp = Path(directory)
        subprocess.run(["lake", "env", "lean", "-j1", "-DwarningAsError=true",
                        f"--root={here}", "-o", str(tmp / "PublicationCheck.olean"),
                        str(here / "PublicationCheck.lean")], cwd=package, check=True)
        # Add our freshly compiled module to the package's import search path.
        paths = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                        cwd=package, text=True).rstrip()
        dump = tmp / "declarations.jsonl"
        with dump.open("wb") as out:
            subprocess.run(["lake", "env", "env", f"LEAN_PATH={tmp}{os.pathsep}{paths}",
                            "leanexport", "PublicationCheck", "--", target],
                           cwd=package, stdout=out, check=True)
        statement = tmp / "statement.txt"
        statement.touch()
        config = tmp / "nanoda.json"
        config.write_text(json.dumps({
            "export_file_path": str(dump), "num_threads": 1,
            "permitted_axioms": allowed, "unpermitted_axiom_hard_error": True,
            "nat_extension": True, "string_extension": True,
            "pp_declars": [target], "pp_output_path": str(statement),
            "print_success_message": True,
        }))
        subprocess.run(["lake", "env", "nanoda_bin", str(config)], cwd=package, check=True)
        if target not in statement.read_text():
            raise SystemExit(f"Checker did not print the requested theorem {target}")
        print(f"Checked the exported dependency closure for {target}.")


if __name__ == "__main__":
    main()
