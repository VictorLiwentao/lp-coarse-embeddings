"""Verify file hashes, run the finite checks, and compare a clean PDF rebuild."""
import argparse
import difflib
from hashlib import sha256
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent


def require(value, message):
    if not value:
        raise SystemExit(message)


def hashes():
    for line in (ROOT / "SHA256SUMS").read_text().splitlines():
        wanted, path = line.split("  ", 1)
        require(sha256((ROOT / path).read_bytes()).hexdigest() == wanted,
                f"Checksum mismatch for {path}")
    print("All recorded SHA-256 checksums match.", flush=True)


def checks():
    actual = ""
    for script in sorted((ROOT / "checks").glob("*.py")):
        output = subprocess.check_output([sys.executable, "-I", str(script)], text=True)
        print(output, end="", flush=True)
        actual += output
    expected = (ROOT / "checks/expected.txt").read_text()
    require(actual == expected, "".join(difflib.unified_diff(
        expected.splitlines(True), actual.splitlines(True), "expected", "actual")))


def build(tmp):
    import os
    shutil.copyfile(ROOT / "paper/paper.tex", tmp / "paper.tex")
    env = dict(os.environ, TZ="UTC", SOURCE_DATE_EPOCH="1796256000", FORCE_SOURCE_DATE="1")
    for _ in range(3):
        proc = subprocess.run(["pdflatex", "-no-shell-escape", "-interaction=nonstopmode",
                               "-halt-on-error", "paper.tex"], cwd=tmp, env=env,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        require(proc.returncode == 0, proc.stdout.decode(errors="replace")[-2000:])
    log = (tmp / "paper.log").read_text(errors="replace")
    issues = [s for s in log.splitlines() if re.search(
        r"undefined|Overfull |Rerun to get|Label\(s\) may have changed|multiply defined", s, re.I)]
    require(not issues, "\n".join(issues))
    aux = (tmp / "paper.aux").read_text()
    cited = {key for group in re.findall(r"\\citation\{([^}]+)\}", aux) for key in group.split(",")}
    entries = set(re.findall(r"\\bibcite\{([^}]+)\}", aux))
    require(cited and cited == entries, f"Citation mismatch: {cited ^ entries}")
    print(f"{len(entries)} bibliography entries cited. No unresolved references or overfull boxes.")
    return tmp / "paper.pdf"


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    args = cli.add_mutually_exclusive_group()
    args.add_argument("--checks-only", action="store_true", help="Skip LaTeX.")
    args.add_argument("--build", type=Path, metavar="OUTPUT", help="Compile to a new file only.")
    opts = cli.parse_args()
    if not opts.build:
        hashes()
        checks()
        if opts.checks_only:
            return
    with tempfile.TemporaryDirectory() as directory:
        generated = build(Path(directory))
        if opts.build:
            with opts.build.open("xb") as output:
                output.write(generated.read_bytes())
            print("Wrote", opts.build)
        else:
            require(generated.read_bytes() == (ROOT / "paper/paper.pdf").read_bytes(),
                    "PDF bytes differ. Compare TeX versions and fonts. Use --build to inspect a local PDF.")
            print("Clean rebuild is byte-identical to paper/paper.pdf.")


if __name__ == "__main__":
    main()
