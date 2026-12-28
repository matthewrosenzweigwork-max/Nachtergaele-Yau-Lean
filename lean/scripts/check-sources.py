#!/usr/bin/env python3
"""Quick checks of the text of the sources, without a build. Exit status 0 if everything passes.
They do not replace the build, check-axioms.py and `lake comparator`, which check the proofs.

1. Every Lean file is a module of at most 10,000 lines. Outside the Challenges there is no `sorry`,
   axiom, `native_decide` or option that weakens the kernel.
2. Every Challenge has at most 1,000 lines and 100 KiB, imports only Mathlib and Tau Ceti, and its
   unproved theorems are exactly the theorem names in comparator.json.
3. Challenge and Solution contain the same definitions and statements, word for word.
4. Every definition and statement of a Challenge is the one of the library, up to line breaks,
   docstrings and the place where variables are declared.
5. scripts/theorems.json lists the same theorems, and the files of paper/ have the recorded hashes.
"""
import hashlib
import json
import re
import sys
from pathlib import Path

LEAN = Path(__file__).resolve().parents[1]
ROOT = LEAN.parent
NS = "NYMomentumComparator."
TOKEN = re.compile(r'/-.*?-/|--[^\n]*|"(?:\\.|[^"\\])*"', re.S)
TOP = ("module", "public import ", "open ", "@[expose] public noncomputable section", "namespace ", "variable ", "end",
       "theorem ", "def ", "abbrev ", "structure ", "instance ", "@[ext] structure ")
DECL = re.compile(r"^(?:@\[[^\]]*\] *)?(?:noncomputable )?(theorem|def|abbrev|structure|instance)\b *([^\s:({\[]*)", re.M)
FORBIDDEN = re.compile(r"(?<!\w)(sorry|sorryAx|admit|axiom|native_decide|native|unsafe|implemented_by|extern|csimp|opaque|"
                       r"skipKernelTC|bv_decide|reduceBool|ofReduceBool|run_cmd|run_tac|macro|macro_rules|elab|elab_rules|initialize)(?![\w'])")
FRAME = ["open MeasureTheory Filter Topology",
         "open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction Convolution",
         "namespace NYMomentumComparator",
         "variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {n : ℕ} {R : ℝ} (Ls : ℕ → ℝ) [∀ j, Fact (0 < Ls j)]"]
STANDARD = ["{d : ℕ}", "{L : ℝ}", "[Fact (0 < L)]", "{n : ℕ}", "{R : ℝ}", "(Ls : ℕ → ℝ)", "[∀ j, Fact (0 < Ls j)]"]
INLINE = re.compile(r"(?:^[ \t]+|\bsorry[ \t]+)(?:@\[|(?:public|private|protected|local|scoped|section|namespace|end|open|"
                    r"variable|notation|infix[lr]?|prefix|postfix|syntax|attribute|theorem|lemma|def|abbrev|instance|"
                    r"example|structure|class|inductive|noncomputable|set_option|export|universe|include|omit)\b)", re.M)
errors = []


def strip(text):
    """the text without comments; strings are kept"""
    return TOKEN.sub(lambda m: m.group() if m.group()[0] == '"' else " ", text)


def fail(message):
    errors.append(message)


def words(text):
    return " ".join(text.split())


def declarations(text):
    """name -> (kind, text) for every top-level declaration, without comments"""
    text = strip(text)
    out, namespace, variables = {}, "", []
    chunks = re.split(r"^(?=(?:@\[[^\]]*\] *)?(?:noncomputable )?(?:theorem|def|abbrev|structure|instance)\b|namespace |end\b|variable|section|include |omit |open )", text, flags=re.M)
    for chunk in chunks:
        if chunk.startswith("namespace "):
            namespace = chunk.split()[1]
        elif chunk.startswith("variable"):
            variables.append(words(chunk)[len("variable "):])
        elif chunk.startswith(("section", "end")):
            variables = [v for v in variables if not v.startswith("(m :")]
        else:
            match = DECL.match(chunk)
            if match:
                extra = " ".join(variables).replace("{R βs : ℝ}", "{R : ℝ} {βs : ℝ}")
                for binder in STANDARD:
                    extra = extra.replace(binder, "", 1)
                extra = words(extra)
                body = chunk.strip()
                if extra:
                    body = body[:match.end()] + " " + extra + body[match.end():]
                prefix = re.sub(r"^\w+\.?", "", namespace)
                name = match.group(2) or "instance " + words(body)[:90]
                out[(prefix + "." if prefix else "") + name] = (match.group(1), words(body))
    return out


def statement(kind, body):
    """a theorem without its proof; anything else entire"""
    if kind != "theorem":
        return body
    depth = 0
    for i, c in enumerate(body):
        depth += c in "([{⟨"
        depth -= c in ")]}⟩"
        if depth == 0 and body.startswith(":=", i):
            return body[:i].rstrip()
    return body


def plain(text):
    text = re.sub(r"\b(?:NYMomentumComparator|NYMomentum|NYSupplement)\.", "", text)
    text = re.sub(r"(?<![\w.'])[AC]\.(?=[A-Za-z])", "", text)
    text = re.sub(r"^((?:@\[[^\]]*\] *)?(?:theorem|def|abbrev|structure)) [AC]\.", r"\1 ", text)
    return re.sub(r"(?<=[(\[{⟨]) | (?=[)\]}⟩])", "", text)


def main():
    files = sorted(p for p in LEAN.rglob("*.lean") if ".lake" not in p.parts)
    for path in files:
        name, text = path.relative_to(LEAN), path.read_text(encoding="utf-8")
        code = strip(text)
        if "/-" in code or "-/" in code:
            fail(f"{name}: comments cannot be parsed")
        if path.is_symlink() or not code.lstrip().startswith("module\n"):
            fail(f"{name}: not a module")
        if text.count("\n") > 10000:
            fail(f"{name}: more than 10,000 lines")
        for match in FORBIDDEN.finditer(code):
            if not (path.name == "Challenge.lean" and match.group(1) == "sorry"):
                fail(f"{name}: `{match.group(1)}`")
        for option in re.findall(r"set_option (\S+)", code):
            if option != "linter.unusedSectionVars":
                fail(f"{name}: option {option}")

    library = {}
    for top in ("NYMomentum", "NYSupplement"):
        for part in ("Defs", "Support", "Frozen"):
            for path in (LEAN / top / part).rglob("*.lean"):
                library.update(declarations(path.read_text(encoding="utf-8")))
    for part in ("Lib/A", "Lib/C"):  # lemmas that occur inside definitions
        for path in (LEAN / "NYMomentum" / part).rglob("*.lean"):
            for name, value in declarations(path.read_text(encoding="utf-8")).items():
                library.setdefault(re.sub(r"^[AC]\.", "", name), value)

    listed = json.loads((LEAN / "scripts/theorems.json").read_text(encoding="utf-8"))
    covered = set()
    for folder in sorted((LEAN / "NYComparator").iterdir()):
        texts = {k: (folder / f"{k}.lean").read_text(encoding="utf-8") for k in ("Challenge", "Solution")}
        challenge, solution = declarations(texts["Challenge"]), declarations(texts["Solution"])
        config = json.loads((folder / "comparator.json").read_text(encoding="utf-8"))
        if texts["Challenge"].count("\n") > 1000 or len(texts["Challenge"].encode()) > 102400:
            fail(f"{folder.name}: Challenge too large")
        for part, text in texts.items():
            for match in INLINE.finditer(strip(text)):
                fail(f"{folder.name}/{part}: unexpected command {match.group().strip()}")
            for line in strip(text).split("\n"):
                if line.strip() and not line[0].isspace() and not line.startswith(TOP + (("set_option linter.unusedSectionVars false",) if part == "Solution" else ())):
                    fail(f"{folder.name}/{part}: unexpected command {line[:60]}")
        frame = [[l for l in strip(t).split("\n") if l.startswith(("open ", "variable ", "namespace "))] for t in texts.values()]
        if frame[0] != frame[1] or frame[0] != FRAME:
            fail(f"{folder.name}: open, namespace or variable lines")
        for module in re.findall(r"^\s*(?:public )?(?:meta )?import (?:all )?(\S+)", strip(texts["Challenge"]), re.M):
            if module.split(".")[0] not in ("Mathlib", "TauCeti"):
                fail(f"{folder.name}: Challenge imports {module}")
        holes = [NS + n for n, (_, t) in challenge.items() if re.search(r"\bsorry\b", t)]
        theorems = [NS + n for n, (kind, _) in challenge.items() if kind == "theorem"]
        if holes != config["theorem_names"] or holes != theorems or len(re.findall(r"\bsorry\b", strip(texts["Challenge"]))) != len(holes):
            fail(f"{folder.name}: comparator.json does not list the open theorems of the Challenge")
        if config != {"challenge_module": f"NYComparator.{folder.name}.Challenge",
                      "solution_module": f"NYComparator.{folder.name}.Solution", "theorem_names": holes,
                      "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"]}:
            fail(f"{folder.name}: comparator.json")
        for name, (kind, text) in challenge.items():
            mine = statement(kind, text)
            if name not in solution or statement(*solution[name]) != mine:
                fail(f"{folder.name}: {name} differs between Challenge and Solution")
            if name not in library or plain(statement(*library[name])) != plain(mine):
                fail(f"{folder.name}: {name} differs from the library")
        rows = [r for r in listed if r["challenge"] == folder.name]
        for row in rows:
            covered.add(row["library"])
            if NS + row["library"].split(".", 1)[1] not in config["theorem_names"] or not (LEAN / row["file"]).is_file():
                fail(f"theorems.json: {row['library']}")
        print(f"{folder.name}: {len(challenge)} declarations equal to the library, {len(rows)} theorems of the "
              f"sources, {len(holes) - len(rows)} auxiliary lemmas")
    statements = {f"{top}.{n}" for top in ("NYMomentum", "NYSupplement") for p in (LEAN / top / "Frozen").glob("*.lean")
                  for n in declarations(p.read_text(encoding="utf-8"))}
    if covered != statements or len(listed) != len(covered):
        fail("theorems.json does not list every theorem in the directories Frozen exactly once")

    for line in (ROOT / "paper/SHA256SUMS").read_text().splitlines():
        digest, name = line.split()
        if hashlib.sha256((ROOT / "paper" / name).read_bytes()).hexdigest() != digest:
            fail(f"paper/{name}: wrong hash")
    for message in errors:
        print("FAIL", message)
    print(f"check-sources: {'FAIL' if errors else 'PASS'} ({len(files)} Lean files, {len(covered)} theorems)")
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
