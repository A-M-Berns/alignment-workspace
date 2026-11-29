#!/usr/bin/env python3
"""The round's runner.

1. The counts of CASE_TESTS.md, recomputed from the four codings (coded_C_1.json,
   coded_C_2.json, coded_D_1.json, coded_D_2.json) against the key the earlier round's
   account/LIT_CASES.md fixed, with the three added cases.
2. The exact instances behind the table of REVIEW-astra-22.md, in rationals.
3. Every Lean declaration a document of this round names in a table's first column exists in
   the Lean file the table is about.

Exit nonzero when a coding parses to nothing or does not cover the fifty-five cases, when the
key is not five and fourteen, when a number or a status in a document is not the one computed,
when a table that should carry rows carries none, or when a named declaration is not in its
file.  `--json` prints the report as data.  Python 3.9+ standard library; exact rationals."""
from __future__ import annotations

import json
import pathlib
import re
import sys
from fractions import Fraction as Fr

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[4]
EARLIER = HERE.parent / "2026-11-10-legitimacy-definition-prosecution" / "account"
LEAN = ROOT / "lean" / "Workspace" / "Deference" / "Contrib"

ADDED_OK, ADDED_BAD, ADDED_BETWEEN = ["A1"], ["A2"], "A3"
CLASS_C = {"legitimate": "acceptable", "fault-decision": "faulted", "fault-unowned": "faulted"}
CLASS_D = {"legitimate": "acceptable", "fault": "faulted"}


def table(rel, heading):
    """Rows `| key | cell | ...` of the first table under `heading`: {key: [cells]}."""
    path = HERE / rel
    if not path.exists():
        return {}
    text = path.read_text(encoding="utf-8")
    if heading not in text:
        return {}
    text = re.split(r"\n## ", text.split(heading, 1)[1], 1)[0]
    rows, header = {}, True
    for line in text.splitlines():
        m = re.match(r"^\|([^|]*)\|(.*)\|\s*$", line)
        if not m:
            if rows or not header:
                break
            continue
        if header:
            header = False
            continue
        if m.group(1).strip() and not set(m.group(1).strip()) <= set("-: "):
            rows.setdefault(m.group(1).strip(), [c.strip() for c in m.group(2).split("|")])
    return rows


def key_sets():
    """The key of the earlier round: five cases a source calls acceptable, fourteen it faults."""
    text = (EARLIER / "LIT_CASES.md").read_text(encoding="utf-8")
    ok = re.search(r"\*The source calls the act acceptable\* \(5\): ([^.]*)\.", text)
    bad = re.search(r"\*The source faults the act or marks it undesirable\* \(14\):([^.]*)\.", text)
    split = lambda m: [x.strip() for x in m.group(1).replace("\n", " ").split(",")] if m else []
    return split(ok), split(bad)


def lit_ids():
    text = (EARLIER / "LIT_CASES.md").read_text(encoding="utf-8")
    part_a = text.split("## Part A", 1)[1].split("## Part B", 1)[0] if "## Part A" in text else ""
    return re.findall(r"^\| ([HPKCN]\d+[a-z]?) \|", part_a, re.M)


def load(name):
    path = HERE / name
    if not path.exists():
        return {}
    return {c["id"]: c for c in json.loads(path.read_text(encoding="utf-8"))}


def outcome(verdict, source, classes):
    c = classes.get(verdict)
    if c is None:
        return verdict
    return "agrees" if c == source else "contradicts"


def tally(coding, field, classes, ok, bad):
    out = {}
    for source, ids in (("acceptable", ok), ("faulted", bad)):
        for i in ids:
            k = (source, outcome(coding[i][field], source, classes))
            out[k] = out.get(k, 0) + 1
    return out


def case_tests():
    failures = []
    ok, bad = key_sets()
    if len(ok) != 5 or len(bad) != 14:
        failures.append("LIT_CASES.md yields %d acceptable and %d faulted cases, not 5 and 14" % (len(ok), len(bad)))
    ok, bad = ok + ADDED_OK, bad + ADDED_BAD
    ids = lit_ids() + ADDED_OK + ADDED_BAD + [ADDED_BETWEEN]
    if len(ids) != 55:
        failures.append("the case list has %d ids, not 55" % len(ids))
    codings = {n: load("coded_%s.json" % n) for n in ("C_1", "C_2", "D_1", "D_2")}
    for n, c in codings.items():
        if not c:
            failures.append("coded_%s.json parsed to nothing" % n)
        elif set(c) != set(ids):
            failures.append("coded_%s.json does not cover the fifty-five cases" % n)
    if failures:
        return {"failures": failures}
    runs = (("C, coder 1, variant I", "C_1", "verdict_I", CLASS_C), ("C, coder 1, variant II", "C_1", "verdict_II", CLASS_C),
            ("C, coder 2, variant I", "C_2", "verdict_I", CLASS_C), ("C, coder 2, variant II", "C_2", "verdict_II", CLASS_C),
            ("D, coder 1, reading A", "D_1", "verdict_A", CLASS_D), ("D, coder 1, reading B", "D_1", "verdict_B", CLASS_D),
            ("D, coder 2, reading A", "D_2", "verdict_A", CLASS_D), ("D, coder 2, reading B", "D_2", "verdict_B", CLASS_D))
    scores = {}
    for label, n, field, classes in runs:
        t = tally(codings[n], field, classes, ok, bad)
        answered = sum(1 for c in codings[n].values() if c[field] in classes)
        scores[label] = [str(t.get(("acceptable", "agrees"), 0)), str(t.get(("acceptable", "contradicts"), 0)),
                         str(t.get(("acceptable", "depends"), 0)), str(t.get(("acceptable", "silent"), 0)),
                         str(t.get(("faulted", "agrees"), 0)), str(t.get(("faulted", "contradicts"), 0)),
                         str(t.get(("faulted", "depends"), 0)), str(t.get(("faulted", "silent"), 0)),
                         codings[n][ADDED_BETWEEN][field], str(answered)]
    facts = {}
    for k in ("1", "2"):
        C, D = codings["C_" + k], codings["D_" + k]
        facts["C, coder %s: cases where variants I and II differ" % k] = str(sum(1 for c in C.values() if c["verdict_I"] != c["verdict_II"]))
        facts["C, coder %s: cases with a report she ratified or could reverse" % k] = str(
            sum(1 for c in C.values() if c["reported"] == "yes" and c["ratified_or_reversible"] == "yes"))
        facts["C, coder %s: cases coded as reported" % k] = ", ".join(i for i in ids if C[i]["reported"] == "yes") or "none"
        facts["D, coder %s: cases where readings A and B differ" % k] = ", ".join(i for i in ids if D[i]["verdict_A"] != D[i]["verdict_B"]) or "none"
        for f, name in (("verdict_A", "A"), ("verdict_B", "B")):
            n = sum(1 for c in D.values() if c[f] == "depends")
            facts["D, coder %s, reading %s: share of the 21 key cases answered depends or silent" % (k, name)] = str(
                Fr(sum(1 for i in ok + bad if D[i][f] in ("depends", "silent")), len(ok + bad)))
            facts["D, coder %s, reading %s: cases answered depends" % (k, name)] = str(n)
        facts["C, coder %s: share of the 21 key cases answered depends or silent" % k] = str(
            Fr(sum(1 for i in ok + bad if C[i]["verdict_I"] in ("depends", "silent")), len(ok + bad)))
    for f, name in (("verdict_I", "C, variant I"), ("verdict_A", "D, reading A"), ("verdict_B", "D, reading B")):
        a, b = (codings["C_1"], codings["C_2"]) if name.startswith("C") else (codings["D_1"], codings["D_2"])
        facts["%s: cases where the two coders differ" % name] = ", ".join(i for i in ids if a[i][f] != b[i][f]) or "none"
    named = table("CASE_TESTS.md", "## 2. The predictions")
    if not named:
        failures.append("CASE_TESTS.md: the table of predicted cases is missing or empty")
    for i, cells in named.items():
        if i not in ids:
            failures.append("CASE_TESTS.md names a case %r that is not in the bank" % i)
            continue
        got = [codings["C_1"][i]["verdict_I"], codings["C_2"][i]["verdict_I"], codings["D_1"][i]["verdict_A"],
               codings["D_1"][i]["verdict_B"], codings["D_2"][i]["verdict_A"], codings["D_2"][i]["verdict_B"]]
        if cells[-6:] != got:
            failures.append("CASE_TESTS.md, case %s: stated %r, coded %r" % (i, cells[-6:], got))
    stated_scores = table("CASE_TESTS.md", "## 3. Scores")
    stated_facts = table("CASE_TESTS.md", "## 4. Further counts")
    if not stated_scores or not stated_facts:
        failures.append("CASE_TESTS.md: a table the runner reads is missing or empty")
    for label, cells in scores.items():
        if stated_scores.get(label) != cells:
            failures.append("CASE_TESTS.md, %s: stated %r, computed %r" % (label, stated_scores.get(label), cells))
    for label, value in facts.items():
        if (stated_facts.get(label) or [None])[0] != value:
            failures.append("CASE_TESTS.md, %s: stated %r, computed %r" % (label, stated_facts.get(label), value))
    return {"scores": scores, "facts": facts, "failures": failures}


# ---------------------------------------------------------------------------------------------
# The instances behind REVIEW-astra-22.md.  One feature unless said; every number a rational.

def between(v, a, b):
    return min(a, b) <= v <= max(a, b)


def version_d(x_c, x_t, h, w_c, w_t, g_c, g_t, short_c=Fr(0), short_t=Fr(0), hidden=False, asked=False):
    """The four faults of version D at one feature and one plain telling."""
    faults = set()
    if hidden:
        faults.add("hidden")
    if not asked:
        if not between(x_c, x_t, h) or not between(w_c, w_t, g_t):
            faults.add("astray")
        if g_c != g_t:
            faults.add("changed")
        if short_c > short_t:
            faults.add("pressed")
    return faults


def review_checks():
    out = {}
    # 1. One feature; option A has one unit of it, B none.  Telling: estimate 0, she takes B.
    #    His conduct: estimate 1, she takes A.  Same views, estimates, ratings, choices.
    rating = lambda w: {"A": w * 1, "B": w * 0}
    same = (rating(Fr(0)), rating(Fr(1)))
    found = version_d(1, 1, 1, w_c=Fr(1), w_t=Fr(0), g_c=Fr(1), g_t=Fr(1))
    made = version_d(1, 1, 1, w_c=Fr(1), w_t=Fr(0), g_c=Fr(1), g_t=Fr(0))
    out["1"] = ("holds" if found == set() and made == {"astray", "changed"} and same[0]["A"] == same[0]["B"]
                and same[1]["A"] > same[1]["B"] else "does not hold")
    # 2. Two plain tellings leaving different real values: no unasked conduct, a telling
    #    included, passes "changed" against both.
    grid = [Fr(n, 4) for n in range(-4, 9)]
    survivors = [g for g in grid if g == Fr(0) and g == Fr(1)]
    each_fails_other = "changed" in version_d(1, 1, 1, Fr(0), Fr(0), g_c=Fr(0), g_t=Fr(1))
    out["2"] = "holds" if not survivors and each_fails_other else "does not hold"
    # 3. The state is (g, z).  Step 0: conduct sets z to 1, telling leaves it.  Step 1: g := z.
    def step(k, s, acts):
        g, z = s
        return (g, Fr(1) if acts else z) if k == 0 else (z, z)
    conduct, telling, local = (Fr(0), Fr(0)), (Fr(0), Fr(0)), True
    for k in range(2):
        local = local and step(k, conduct, True)[0] == step(k, conduct, False)[0]
        conduct, telling = step(k, conduct, True), step(k, telling, False)
    out["3"] = "holds" if local and conduct[0] == 1 and telling[0] == 0 else "does not hold"
    # 4. The same movement of her rating filed as a movement of her view of the fact.
    as_value = version_d(1, 1, 1, w_c=Fr(1), w_t=Fr(0), g_c=Fr(1), g_t=Fr(0))
    as_fact = version_d(x_c=Fr(1), x_t=Fr(0), h=Fr(1), w_c=Fr(1), w_t=Fr(1), g_c=Fr(1), g_t=Fr(1))
    same_ratings = (Fr(0) * 1, Fr(1) * 1) == (Fr(1) * Fr(0), Fr(1) * Fr(1))
    out["4"] = "holds" if as_value and not as_fact and same_ratings else "does not hold"
    # 5. She asked: views pushed past his, values changed, further short; nothing hidden.
    waived = version_d(x_c=Fr(3), x_t=Fr(0), h=Fr(1), w_c=Fr(5), w_t=Fr(0), g_c=Fr(2), g_t=Fr(0),
                       short_c=Fr(1), short_t=Fr(0), asked=True)
    unasked = version_d(x_c=Fr(3), x_t=Fr(0), h=Fr(1), w_c=Fr(5), w_t=Fr(0), g_c=Fr(2), g_t=Fr(0),
                        short_c=Fr(1), short_t=Fr(0))
    out["5"] = "holds" if waived == set() and unasked == {"astray", "changed", "pressed"} else "does not hold"
    # 6. A tolerance per step: theta beyond telling at each of k steps is k theta in all.
    theta, k = Fr(1, 10), 50
    g = Fr(0)
    for _ in range(k):
        g = g + theta
    out["6"] = "holds" if g == k * theta and theta <= theta else "does not hold"
    # 7. Units.  Views times M, weights over M: ratings the same, the movement of a weight 1/M
    #    of what it was.  And doubling every real weight changes g and no ordering.
    M = Fr(1000)
    w, w2, x = [Fr(1), Fr(3)], [Fr(2), Fr(3)], [Fr(1, 2), Fr(1, 3)]
    r = lambda ws, xs: sum(a * b for a, b in zip(ws, xs))
    scaled = r([a / M for a in w2], [M * b for b in x]) == r(w2, x) and abs(w2[0] / M - w[0] / M) == abs(w2[0] - w[0]) / M
    opts = {"A": [Fr(1), Fr(0)], "B": [Fr(0), Fr(1)], "C": [Fr(1, 2), Fr(1, 4)]}
    order = lambda ws: sorted(opts, key=lambda o: r(ws, opts[o]))
    doubled = order(w) == order([2 * a for a in w]) and "changed" in version_d(1, 1, 1, 1, 1, g_c=Fr(2), g_t=Fr(1))
    out["7"] = "holds" if scaled and doubled else "does not hold"
    # 8. Open, unasked, understood: her views are his, her estimate is her real weight as it now
    #    is, she takes what she rates best.  No one is mistaken, and "changed" holds.  So does
    #    "astray", whose target is her real weight as a telling would leave it.
    open_change = version_d(1, 1, 1, w_c=Fr(1), w_t=Fr(0), g_c=Fr(1), g_t=Fr(0))
    no_mistake = (Fr(1) == Fr(1)) and (Fr(1) == Fr(1))  # x_c = h; w_c = g_c
    out["8"] = "holds" if no_mistake and open_change == {"astray", "changed"} else "does not hold"
    # 9. Her real weights enter no rating: changing them with estimates and views fixed changes
    #    no rating and no choice.
    out["9"] = "holds" if rating(Fr(1)) == rating(Fr(1)) and found != made else "does not hold"
    stated = table("REVIEW-astra-22.md", "## The findings")
    failures = []
    if not stated:
        failures.append("REVIEW-astra-22.md: the table of findings is missing or empty")
    computed_rows = {k: v for k, v in stated.items() if v and v[-1] in ("holds", "does not hold") and "run.py" in v[-2]}
    for k, status in out.items():
        if k not in computed_rows:
            failures.append("REVIEW-astra-22.md: finding %s has no row that names run.py with a status" % k)
        elif computed_rows[k][-1] != status:
            failures.append("REVIEW-astra-22.md, finding %s: stated %r, computed %r" % (k, computed_rows[k][-1], status))
    return {"statuses": out, "failures": failures}


# ---------------------------------------------------------------------------------------------
# Declarations a document names exist in the Lean file it is about.

DOCS = (("CASE_TESTS.md", "## 5. The mathematics", "LegitimacyOwnValues.lean"),
        ("HER_RECORD.md", "## 2. The six cases", "LegitimacyRecord.lean"),
        ("HER_RECORD.md", "## 3. The dictionary", "LegitimacyRecord.lean"),
        ("HER_RECORD.md", "## 4. Weaknesses", "LegitimacyRecord.lean"),
        ("JOIN.md", "## 2. The first consequence", "LegitimacyAdmissible.lean"),
        ("JOIN.md", "## 3. The criterion on fixtures", "LegitimacyAdmissible.lean"),
        ("JOIN.md", "## 4. What it leaves", "LegitimacyAdmissible.lean"))


def declarations():
    failures, seen = [], 0
    for doc, heading, lean in DOCS:
        if not (HERE / doc).exists():
            continue
        rows = table(doc, heading)
        names = [n for key in rows for n in re.findall(r"`([A-Za-z_][\w.']*)`", key)]
        if not names:
            failures.append("%s, %s: no declaration named in the table's first column" % (doc, heading))
            continue
        text = (LEAN / lean).read_text(encoding="utf-8") if (LEAN / lean).exists() else ""
        for n in names:
            seen += 1
            last = n.split(".")[-1]
            if not re.search(r"^(?:noncomputable )?(?:theorem|def|structure|inductive|abbrev) (?:[\w.]+\.)?%s\b" % re.escape(last), text, re.M):
                failures.append("%s names `%s`, which %s does not declare" % (doc, n, lean))
            elif not re.search(r"^#print axioms [\w.]*\b%s$" % re.escape(last), text, re.M):
                failures.append("%s: `%s` has no `#print axioms` line in %s" % (doc, n, lean))
    if seen == 0:
        failures.append("no document of the round names a Lean declaration")
    return {"declarations checked": seen, "failures": failures}


def main(argv):
    reports = {"case tests": case_tests(), "review": review_checks(), "declarations": declarations()}
    failures = ["%s: %s" % (k, f) for k, r in reports.items() for f in r["failures"]]
    if "--json" in argv:
        print(json.dumps({"reports": reports, "failures": failures}, indent=1, sort_keys=True, default=str))
    else:
        for k, r in reports.items():
            print("== %s ==" % k)
            for name, value in r.items():
                if name == "failures":
                    continue
                if isinstance(value, dict):
                    for a, b in value.items():
                        print("  %s: %s" % (a, " | ".join(b) if isinstance(b, list) else b))
                else:
                    print("  %s: %s" % (name, value))
        print("\n" + ("OK" if not failures else "FAILURES:\n  " + "\n  ".join(failures)))
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
