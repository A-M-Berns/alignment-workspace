# Second follow-up: the representation repaired after design review 61, and the lemma extended toward T1

Dispatched 2026-12-06 by the maintainer through a Claude Fable 5.2 session, which wrote this
prompt. You are the executor. Same branch (`round/2026-12-05-two-inductor-representation`, pull
request #156, head `e18311cd` when this was written). Write scope as `PROMPT-followup.md`, and
in addition: you may extend this pull request's own Lean file
`lean/Workspace/Deference/Contrib/CalledOffBet.lean` and add one further Lean file beside it.
Read `AGENTS.md`, then the two earlier prompts and `REPORT.md` here, the round's
`REPRESENTATION.md` and `READING.md`, `CalledOffBet.lean`, and in the round directory
`intake/REPRESENTATION-amendments-2.md`, `intake/reviews/BRIEF-61.md` and `REPLY-61.md`, and
`intake/scratch/review61_checks.py`.

## 1. Why

The lemma went through in its smallest form (`Bet.unbiased`, registered). In parallel an
outside design review read the representation and its first amendments (`REPLY-61`; the brief
is the representation, the amendments and `READING.md` §9 with identifiers replaced by
`[ref]`). It keeps the record-based representation and finds: the existence target was stated
with the record as an oracle, which can see future coin tosses, and must be causal; forecasts
are conditioned on events that do not match the samples they are tested on, so T1 does not yet
follow from the lemma; the one-off theorem needs stopping, certificates in place of exact
probabilities, and a different statement of what makes blocking fade; and smaller errors. The
maintainer then ruled on four points. `intake/REPRESENTATION-amendments-2.md` states the
rulings and the repaired targets and is the specification for A. Its repairs marked *proposed*
have been read by no reviewer; B.3 is their first test.

His words, for the ruling's entry: on existence, "a confident paper proof is what's most
important. The full Lean proof can be a 'finishing touches' type thing"; "I don't want to lean
too much on un-embededness/cartesian duality and i also would like some inductor usefulness
results"; on the one-off theorem, "on the eventual critical path should be either a positive or
a negative [result] about the no-coverage-assumption version (or like a negative result about
the strongest version and some weaker positive result) but for now you can start with" the
version that assumes coverage.

## 2. Deliverables

Commit and push after each lettered deliverable, and within B after each numbered part that
builds. Keep the pull request body current, finalised before the last CI wait. Auto-merge off.

**A. The rulings and the representation.**

1. `DECISIONS.md`: one dated entry for the four rulings of the intake's section 1, as rules.
2. `REPRESENTATION.md` amended in place (at most 520 lines) by the intake's sections 2 to 6:
   matched conditioning events and sampling only where his proposal is not the reference
   plan; the label condition as a hypothesis; E1 replaced by the causal E1′ with the list of
   steps its paper proof must check; T3 replaced by T3′ with its stated costs, and N4 and T4
   as the critical-path targets on the version without coverage; every smaller correction of
   the intake's section 5; the amended order. Every target stays marked *target, not proved*,
   except what B proves, which points at its declaration.
3. `REVIEWS.md` in the round directory (new): a row for review 61 and a table mapping each of
   its numbered answers' findings to the section of `REPRESENTATION.md` that answers it, or to
   the reason it was not taken. Its fourth point under answer 1 (an explicit map to a
   legitimacy predicate) is not taken: the statement keeps its own terms by an earlier ruling
   (`DECISIONS.md`, the design theorem's rulings of 2026-12-05); say so.

**B. Lean: from the smallest lemma toward (L1) to (L3).** In `CalledOffBet.lean` or one new
file. No `sorry`, `axiom`, or `maxHeartbeats`; `#print axioms` on everything. Each part is
worth having alone; do them in order and stop cleanly where one does not go through, stating
exactly what failed.

1. **Quantities in `[0, 1]`.** One aggregate threshold portfolio per episode (mesh `M k`), not
   a separate bet per threshold: the conclusion is that the average over realised occasions of
   `Y k − forecast k` tends to zero, with the mesh error `1/M k` tending to zero. `REPLY-61`
   answer 2 (d).
2. **Delay and lag.** The target of episode `k` settles by forecast day `d (k + B)` for a fixed
   `B`: either `B + 1` settlement accounts (episode `k` in account `k mod (B+1)`), each a
   sequential instance of the proved lemma, combined; or a direct argument. `REPLY-61`
   answer 2 (a).
3. **A menu, and the three learner conditions.** For finitely many slots, the lemma per slot
   with the matched events of the intake's section 2, combined into statements of exactly the
   forms of (L1), (L2) and (L3) that `DesignExploration.Explore.conclusion2`, `conclusion3` and
   `conclusion4` take, with allowances `0`. Then a structure carrying the record sequences, a
   market and the no-exploitation hypothesis for the test traders, with a map to
   `DesignExploration.Explore` (or `Window`) and **T1's three inequalities as a theorem**. If
   the map needs a hypothesis the representation does not list (for instance on (B3)'s range,
   or the label condition), state it and report it. This is the test of the intake's proposed
   sampling repair: if the repair does not make the pieces fit, say precisely where.
4. **A witness with learning.** The existing witness prices everything at its truth value. Add
   an inhabitation witness for whatever of 1 to 3 is registered; and, if within reach, an
   instance in which the market's early forecasts are wrong and the hypotheses still hold.
5. Register in `projects/normativity/CLAIMS.md`, `lean-proved`, provisional ids, exactly what
   is proved with a witness. T1 is registered only if B.3 proves it in the representation's
   form.

**C. Tests and the record.** A round `run.py` with the checks of
`intake/scratch/review61_checks.py` (exact arithmetic) and `tests/run.py` beside it, and
`VERIFICATION.md`; `README.md`, `CURRENT.md`, provenance rows, `state/rounds.json`; item
nodes: 187 (what B established), 91 (E1′ in place of the oracle form; the paper proof's
steps), 190 (T3′, N4, T4), 189 (the usefulness target of ruling 4). File a new item for the
version without coverage (N4, T4) if item 190 does not hold it. Map nodes for registered
results, with improvement claims; checker run; the three regenerated files.

**D. Gates and report**, as `PROMPT-followup.md` D. Append a section to `REPORT.md` with its
attribution block (prompt author Claude Fable 5.2; executor as you are). After the last push
wait for every CI check on the head and report each one's final state.

## 3. Constraints

As `PROMPT-followup.md` §3, with: the two Lean files of this pull request are in scope and no
other Lean file; commits carry `Model:` naming yourself accurately and `Prompt-author-model:
Claude Fable 5.2 (Anthropic)`. Rulings 1 to 7 of `PROMPT.md` §1 bind. Claim no more than is
proved: T1 holds "for a market the test traders do not exploit, along a record meeting the
stated conditions"; that such a market exists for a causal record with a random coin is E1′, a
target with a paper proof still to be written. Do not write that the one-off theorem follows
from logical induction, or that a version without coverage exists.

## 4. On return

Write the same text to `/tmp/twoind-followup2-FINAL.md` as your last message: the commits; the
ruling's anchor; for each part of B what was proved (exact statement, added hypotheses and
whether an inductor meets them, axioms) or exactly what failed; whether the proposed sampling
repair made T1's assembly fit; registry entries; for each finding of `REPLY-61` the section
answering it; items edited or filed; each gate and each CI check's final state on the head;
anything in this prompt or the intake that did not check out; anything you could not do.
