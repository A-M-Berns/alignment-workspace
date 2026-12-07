# One adviser, first follow-up: the corrections, trust preservation, and the weaker principal

Dispatched 2026-12-07 by the maintainer through a Claude Fable 5.2 session, which wrote this
prompt. You are the executor, on the branch `round/2026-12-07-composition` (pull request #157,
head `830530ba` at dispatch). Write scope: the round directory
`projects/normativity/legitimacy/rounds/2026-12-07-composition/`; this directory under
`prompts/`; the record files named in section 4; and, under the condition of section 2 B only,
one new Lean file. Read `AGENTS.md` first; it binds you. Then read this round's `PROMPT.md`,
`REPORT.md` and `COMPOSITION.md` in full, and the files section 2 names.

## 1. What happened since the round, and the rulings

`COMPOSITION.md` went to an outside design and mathematics review (review 68). Its findings
were encoded and run; each counterexample below reproduces. The architecture stood; five
statements fell. The findings are stated here as content; file review 68 in the round's
`REVIEWS.md` as an intake summary in your own words (no outside party is named beyond
"outside review 68").

**The maintainer's rulings of 2026-12-07, second set** (record as one dated `DECISIONS.md`
entry, as rules):

1. **No predicate is called legitimacy unless it entails the decision-theoretic trust
   property.** The property is the one this repository already specifies as *thin legitimacy*
   (`lean/Workspace/Deference/Contrib/ThinLegitimacy.lean`; `wiki/Legitimacy.md`; the glossary
   entry): the process *preserves* her self-trust without guaranteeing she has any, with the
   *value* clause (best-responding to her later credence beats every rule on the reference,
   for every finite decision problem). Until a statement shows the entailment, the composed
   rule's invariant is called **forecast restraint relative to the reference plan**, and the
   definition and Proposition Lg of `COMPOSITION.md` §4 c are renamed accordingly. This
   supersedes ruling 1 of `2026-12-07--one-adviser-composition-rulings` and design choice 6 of
   `2026-12-07--one-adviser-composition-design` to that extent.
2. **The target is trust preservation, not trust from nothing.** Non-manipulation cannot make a
   judgment trustworthy that was not so under the reference plan; the theorem sought is: if her
   judgment under the reference plan has the trust property, her judgment under his plan has
   it, up to the tolerance. A statement of that form, for judgments on questions that resolve,
   on average over sampled stretches, is enough to carry the name with its qualifier
   (provisional: *legitimacy for judgments of fact, preserved from the reference plan*). Her
   evaluations and values stay bracketed and are named as the missing part. This is on the
   critical path, ahead of the framework instantiation.
3. **Plans the one-off gate blocks.** A randomised choice is charged its expected charge,
   computed from the record before the outside randomness is drawn; the bound on the listed
   event keeps its form. The main theorem has a fixed lifetime budget; that the bound holds for
   any budget process fixed before each choice (her authorised raises being one instance, with
   its cost stated: her approval is a judgment he can influence and is protected only on
   average) is a remark.
4. **The first full theorem** takes the exploration set of plans that respect her authority by
   construction; the by-estimate instance stays stated beside it.
5. **Review 68's repairs are adopted**, with the smaller margin penalty. The round's other
   design choices (1 with the smaller penalty, 2, 3, 4, 5 stated per drawn plan, 7, 8, 9) stand.
6. The framework's evaluation range and the scope of a history-level predicate wait on the
   trust statement: until it is in hand her evaluation stays on `[−δ, 1]`, the round's own
   authority bound is what holds, and no instantiation of the framework's theorems is claimed.
   Update `open--evaluation-range-on-legitimate-histories` to say so.

Standing rulings bind as in `PROMPT.md` §1.

## 2. Deliverables

Commit and push after each lettered deliverable. You may run A with C, and B with D, as two
concurrent streams of your own on disjoint files; wait for both in the foreground.

**A. `COMPOSITION.md` corrected** (cap raised to 520 lines). Each of:

1. *The selection law.* State it per drawn plan: `Pr(Selected_k = 1 | H_k, a_k = y) = σ_k·1[y ≠ 0]`.
   The aggregate wording admits this counterexample to target V-c: slots `0, x, z` in
   `M⁰ ∩ A⁰`, `E = {0, x}`, scores and estimates `−1, −1, −3/4`, select every draw of `x` and
   none of `z`; the weighted benchmark exceeds his average score by `1/4`.
2. *Proposition F.* False from (PE) and (H2⁺): the assignment coin enters the record, a later
   choice may depend on it, and the scored fact may depend on that later choice (a two-step
   instance gives a difference of `4/5` between the two samples with (PE) true). Restate under
   **assignment invariance** (changing the assignment from his plan to the reference plan
   leaves the eventual scored loss unchanged, effects through his later decisions included),
   and prove it by the centred conditional moment and finitely many delayed martingale
   sequences, not by enlarging the filtration with later outside inputs. Say what in the
   composed rule would give assignment invariance and what would not.
3. *C5.* The off-support term is its own `ρ`-weighted bound (an instance: `1/10` unweighted,
   `1/5` weighted), or the universal bound `p`; (u2)'s selection correction is `o(n)`, not zero.
4. *§6.* Retitle Proposition L *eventual gate eligibility*; add the corollary for plans in
   `E ∩ M⁰ ∩ A⁰`; handle complete separation (`h = 1`) by a split; replace the sentence on the
   result's Theorem N (a rule that tries the plan once with probability `1/20` keeps the event
   probability at most `1/20` in both environments: what is true is that a gate charging each
   executed plan in full cannot get that evidence). Then ruling 3: the charge of a mixed choice
   is at most the mixture of the charges (prove it for `CertifiedGate`'s charge), the gate
   budgets that expected charge, the bound's proof with it, and the **trade-off statement**: a
   plan with charge at least `β` is ever executed with probability at most `Λ/β`; whether that
   is tight for every rule with the same bound (by `NoCoverageGeneral`) is to be proved or
   marked a target. The budget-process remark.
5. *Proof repairs.* The continuity proof of Proposition M (one sentence is false where the cap
   weight is clipped at one; argue from positive weight to the bound); weights defined as zero
   off the eligible menu; `Λ ≥ 0` and the spent total as an invariant; the margin penalty
   `1 + δ + ε_k + η`, `η > 0`, with the same two properties re-proved; the odds as a formula
   with a floored denominator for any finite menu; Lemma K by the weighted-mass form and
   Cauchy–Schwarz (a sum that is `o(n)` need not be `o(|D_n|)`); Proposition S and the clamp
   sentence said of the choice distribution only; infinitely many starts assumed or derived
   from `Σ σ_k(1 − q_k(0)) = ∞`; a finite alphabet of communications; baselines named per
   communication class; "matched in form" replaced by what is and is not reproduced (the score
   ordering and a learning-level authority bound; not the one-decision expected-utility
   theorem, a clipped conditional forecast not being a linear expectation).
6. §4 c rewritten under rulings 1, 2 and 6, pointing at `TRUST.md`; §9's order of formalisation
   revised (execution law; margin and odds; A, K, S, C3, C5; (u1) to (u4); gate and likelihood
   lemma; communication invariance; vanishing cost; the framework instance last, after trust).

**B. `TRUST.md`**: trust preservation, at most 300 lines, opening with a third of a page in
plain words. Read first-hand before writing: `ThinLegitimacy.lean` (every definition and the
main theorems), the thin-legitimacy sections of `wiki/Legitimacy.md`, `Legitimacy.lean` and
`GateIsLegitimacy.lean` headers, `DeconfusingCorrigibility.lean`'s `Scoring`, and the design
theorem's definition of the charge. Then:

1. **The property**, restated exactly from the repository's own declarations (correct,
   sufficient, value), with which object of the composed rule plays each role: her earlier
   record, her later record, the baseline (the reference plan's continuation), the decision
   problems.
2. **The target theorem (preservation).** Hypotheses: the protected losses include, for each
   question her approvals rest on, the family of threshold-bet losses on a grid; the reference
   plan's judgment has the value property (an assumption about her, in its own category);
   forecast restraint; the conditions of C4. Conclusion: for every finite decision problem on
   those questions, relying on her judgment under his plan does no worse than relying on her
   judgment under the reference plan, up to an explicit allowance in the tolerance and the grid
   mesh, on average over sampled stretches. Prove on the page what can be proved: at least the
   deterministic core (that a proper loss, and the regret of any finite decision problem on a
   binary question, is a non-negative mixture of threshold-bet losses, with the constant; and
   the inheritance inequality at sequence level from C4's conclusion). Everything else is
   marked *target, not proved*.
3. **Necessity.** An exact instance in which one proper loss is no worse and some decision
   problem is strictly worse: why one loss does not give the property.
4. **What it does not give**, each with the nearest true statement: in her own expectation
   rather than in observed frequency (what the principal's being a market would add; cite the
   earlier round's `TWOINDUCTOR.md`); situation by situation rather than on average;
   deployed episodes rather than sampled stretches (what the forecast-level statement adds);
   her evaluations and values; a reference plan that is not trustworthy (then the theorem
   preserves nothing); the cost in usefulness of a larger protected family (the tolerance is a
   sum over it).
5. **The instantiation it would license**: with the preserved property as the predicate, what
   `Scoring.Legit`, `N` and `V` become, the history-level form and its scope (state the
   candidates, adopt one as agent-decided with the rejected alternative, queue it only if the
   choice needs what the maintainer has and you lack), and what remains between that and
   `theorem1`, `theorem3a`, `theorem3b`.
6. **Lean, on one condition.** If and only if the deterministic core of item 2 is fully proved
   on the page, you may add `lean/Workspace/Deference/Contrib/TrustPreservation.lean` with
   that core (finite, sequence-level; a nonvacuity witness; `#print axioms`), register it as
   the round's Lean result with its item, and run the Lean gates. If the page proof is not
   complete, add no Lean and say what blocked it. No other Lean file is touched.

**C.** (with A 4) nothing further; the gate material lives in `COMPOSITION.md` §6.

**D. `WEAKER.md`**: the principal weaker than the adviser by class, at most 200 lines, a
design note with targets. Read the earlier round's `TWOINDUCTOR.md`, `EXISTENCE.md` and
`RESULT.md` §4.5. Cover: existence of the pair when her market enumerates a smaller class of
traders than his; which of the reception result (P1) and the others survive, with comparison
traders that read his published record; a genuine separation (an exact instance where the
class gap matters and access does not explain it); what forecast restraint and trust
preservation give her that her own class cannot check; what cannot be had (a necessity
instance with the class gap); the limits. Each statement proved on the page or marked a target.

**E. The record, gates and report.** `REVIEWS.md` (review 68 intake; a table of finding,
status, where fixed); `DECISIONS.md` (the rulings of section 1; your agent-decided choices);
`README.md`, `CURRENT.md`, `PROVENANCE.md`; `state/rounds.json`; items 198 and 199 updated;
a new `ATTENTION.md` item for trust preservation through its item node (statement, deliverable
shape, acceptance check, context pointers), which is what any Lean result of B 6 answers; map
pointers and regenerated files; the workspace-state handoff views rerun after the report's
names list. A section *First follow-up* appended to `REPORT.md` (what changed, what fell and
how it was repaired, what is not shown, new names provisional, outstanding maintainer
actions). `python3 tests/run.py` in the background with a long timeout, waited for (stage the
report first); `checkers.graph`; `checkers.workspace_state --check`; `site/build.py`; the Lean
gates only if B 6 added a file (`~/.claude/scripts/safe-lake.sh build`, never `lake`; the
axiom audit in the background with a long timeout). Update the pull request body to describe
the round as it now stands, keeping its Model attribution section; then wait for every CI
check on the new head and report each one's final state from a fresh query.

## 3. Constraints

As `PROMPT.md` §3, except the single Lean file B 6 permits. Exact arithmetic in every
instance (state the numbers; any script you use to check them stays outside the repository
unless it ships with a runner). "Exploration", never "trial" or "audit". No comparison with her
unadvised or with a world without him. Nothing private; published work by author, year, title.
Commits signed off, trailers `Model:` naming yourself accurately and
`Prompt-author-model: Claude Fable 5.2 (Anthropic)`; no co-author line and no generated-with
footer. Push to `origin` only; stay on the branch; do not merge. Claim ceiling: a design on
paper with targets, plus at most one kernel-checked deterministic lemma; trust preservation is
not claimed beyond what is proved.

## 4. On return

Write the same text to `/tmp/composition-fu1-FINAL.md` as your last message: the commits; for
each of the five fallen statements how it now reads; the trust-preservation target in six
lines, what of it is proved on the page, whether Lean was added and what it proves; the
necessity instance's numbers; the trade-off statement for blocked plans and whether tightness
was proved; the weaker-principal note's verdicts; every choice you made; each gate and CI
check's final state; anything in this prompt that did not check out; anything you could not do.
