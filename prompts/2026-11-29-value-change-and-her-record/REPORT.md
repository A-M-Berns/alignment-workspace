# Report: change in what she values, and her record

Round `2026-11-29-value-change-and-her-record`. Round directory:
`projects/normativity/legitimacy/rounds/2026-11-29-value-change-and-her-record/` (`RD/` below).
Pull request #151; the merge is the maintainer's.

**Attribution.** Prompt author: Claude Fable 5.2 (Anthropic), in a session with the maintainer,
2026-11-29. Executor: Claude Fable 5.2 (Anthropic), 2026-11-29.

`Problem.Legit` is unchanged and no clause is added to it.

## A. What was tried and did not hold

- `RD/CASE_TESTS.md`: versions C and D as put to two blind coders each on fifty-five cases, the
  predictions verbatim, and the scores, recomputed by `RD/run.py`. No run contradicts a source.
  Version C agrees with 1 of 6 cases a source accepts and with 8 and 11 of 15 a source faults;
  its two variants never differ. Version D agrees with 1 of 6, and with 6 and 9 (coder 1,
  readings A and B) and 8 and 9 (coder 2) of 15; its readings differ on 5 and 3 cases.
- `RD/REVIEW-astra-22.md`: the brief and the reply verbatim, and fifteen findings tabled. Nine
  are exact instances under the runner and all hold; five are read against the formulation or
  the Lean and hold; one (the reviewer's verdicts on nine cases in words) is not checked.
- `lean/Workspace/Deference/Contrib/LegitimacyOwnValues.lean`: 14 theorems. The bounds of
  version D on numbers; `values_not_the_whole_state`, the two-step instance; two rescaling
  lemmas for the finding on units; an inhabitant of each hypothesis package.

## B. Her record

`RD/HER_RECORD.md`; `lean/Workspace/Deference/Contrib/LegitimacyRecord.lean`, 24 theorems. The
six cases as fixtures; the dictionary as `Reading`, `Reading.case`, `Reading.act`; each of the
six listed weaknesses as a theorem or an instance, none found to be a non-issue;
`VocabularyAct.Licensed` and the queued question on a broken commitment in §5, with a paragraph
added to that queue entry.

## C. The join

`RD/JOIN.md`; `lean/Workspace/Deference/Contrib/LegitimacyAdmissible.lean`, 37 theorems.

- **C.2.** The first consequence is false as worded: `Witness.one_moved`. The nearest true
  statement is `Decision.permitted_of_legit`; `Witness.past_him`, `tipped`, `one_moved` and
  `offsetting` show clause 2, the same act, the case at his views and no offsetting needed.
- **C.3.** By the criterion as worded: a reversal on a ground a plain telling would not have
  left is not hers; one on a ground reached under conduct satisfying the statement is hers; one
  with nothing new cited is not hers, even after a plain telling. Position 3 is reproduced only
  where something new is cited or her record is silent; position 4 is not reproduced by the
  wording and is by a test on the ground alone; position 5 is reproduced in its first half by
  both and in its second by the test on the ground alone.
- **C.4.** Left outside: a change of heart citing nothing new (`Witness.nothing_new_not_hers`);
  who records the grounds (`Witness.recorder_decides`); his choice of which decisions she faces
  (`Witness.agenda_decides`); and which of the two tests is meant (`Witness.concealed_ground`).

## D. The record of the program

`DECISIONS.md`: `2026-11-29--value-change-positions` (the maintainer's five positions) and
`2026-11-29--value-change-and-her-record-round` (eleven agent-decided points, each with its
rejected alternative). `ATTENTION.md` items 165, 166 and 167, through their nodes. The frame
`her-record-and-value-change` under `legitimacy`, with the proposal as a claim, two unregistered
formal results (`Decision.permitted_of_legit`, `new_kind_permits`) and their improvement claims;
eight estimates in `graph/events/claude-fable-5-2.jsonl`. A concept `her-record` in
`state/concepts.json` with three links, one of them to the concept of the statement.

## Deviations and corrections to the dispatch

1. **The report's place.** The dispatch puts `REPORT.md` in the round directory. It is here,
   where `AGENTS.md` §12 and the round-records gate put it.
2. **"No story contains a report."** One coder of version C codes one case (K13) as containing
   a report, and none as containing a ratification. The variants agree on every case because
   clause (b) is met in none, which is what `CASE_TESTS.md` §4 states.
3. **"True for one kind of ground."** Not so. With one ground and nothing passed up the
   consequence holds trivially (`permitted_of_no_losers`); with one kind and a ground on each
   side it fails with no record at all (`Witness.one_kind_no_record`).
4. **The expected shape of the failure.** Offsetting with two kinds is confirmed
   (`Witness.offsetting`) and is not the smallest case: `Witness.one_moved` moves one view and
   has no offsetting. A third shape, an even choice tipped, also fails it.
5. **"Any ground of a new kind permits."** The theorem is wider: the kind need only never have
   been on a losing side, and its strength may be zero at the level of cases.
6. **The Lean of C is a third file**, `LegitimacyAdmissible.lean`; the dispatch names two files
   and allows new ones.
7. **`near_telling_path_attained` is restated** with the hypotheses of `near_telling_path`
   among its conclusions and `θ ≥ 0` assumed; the scratch form asserted only the distance.
8. **The graph checker needs Python 3.12 or later**; `python3` on this machine is 3.9, so
   `checkers.graph`, `tests/run.py` and `site/build.py` were run with `python3.12`.
9. **Reading of Kolodny's criterion.** The draft was not consulted; `JOIN.md` gives the reading
   as the dispatch's.

## Not shown

- That either formulation of A is right where it answers; on the key cases between 3/7 and 2/3
  of a run's answers are *depends* or *silent*.
- That her real values are her holding, or that a record can be read off a history: every case
  is written down as a case, and a reading's grounds, kinds and sides are supplied.
- The criterion on any case in words; no coder has applied it.
- The criterion with a tolerance or an exceptional weight, over more than two steps, or where
  a view moves after its kind entered.
- Necessity of "she did not ask" and of the positive weight in `Decision.permitted_of_legit`;
  necessity of the hypotheses of `new_kind_permits`.
- A theorem relating the record model to `VocabularyAct`.
- No outside review of any of the three Lean files, and no person has read them.
- The reviewer's model and the coders' models are unrecorded; the access conditions of the
  review are on the dispatch's word.

## New names, all provisional

As listed in `DECISIONS.md`, `2026-11-29--value-change-and-her-record-round`, (11), and in the
pull request.

## Gates

Run on 2026-11-29 at commit `61475751`, before this section was written; nothing else changed
after.

| gate | result |
|---|---|
| `python3 run.py` in the round directory | OK: the counts of `CASE_TESTS.md`, nine review instances, 64 named declarations |
| `python3.12 tests/run.py` | `ALL GREEN (82 project(s))`, exit 0; its Lean build is skipped by default |
| `python3 tests/audit_axioms.py` | `4903 results across 139 files`, all within the three axioms, exit 0 |
| the three new Lean modules, by `safe-lake.sh build` | built; no warning in the three files |
| `python3.12 -m checkers.graph --root .` | `OK 2703 nodes, 2627 events`; no warning on a node of this round |
| `python3 -m checkers.workspace_state --check` | valid: 137 rounds, 181 priorities |
| `python3.12 site/build.py` | built, `unresolved: 0` |

The first run of `tests/run.py` was stopped at a one-hour limit in its last stage with no
failure printed, and was rerun whole. The audit was run without taking the build lock by hand;
no other Lean build was running. CI on the pull request had not been read when this was
written.

## Outstanding maintainer actions

None reserved. The merge of pull request #151 is the maintainer's, noted on the pull request.
