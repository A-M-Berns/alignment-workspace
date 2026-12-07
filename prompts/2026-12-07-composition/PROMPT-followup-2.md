# One adviser, second follow-up: trust preservation as a property of the process, the chain, and a joint instance

Dispatched 2026-12-07 by the maintainer through a Claude Fable 5.2 session, which wrote this
prompt. You are the executor, on the branch `round/2026-12-07-composition` (pull request #157,
head `cee19cce` before this dispatch). Write scope: the round directory
`projects/normativity/legitimacy/rounds/2026-12-07-composition/`; this directory under
`prompts/`; the record files a registration touches (`DECISIONS.md`, `ATTENTION.md` through its
item nodes, `state/`, the claims registry, the Lean directory's `PROVENANCE.md`, map nodes, a
bound count in the wiki where a gate requires it); `lean/Workspace/Deference/Contrib/TrustPreservation.lean`;
and at most one new Lean file under section 2 C. Read `AGENTS.md` first; it binds you. Then
read this round's `PROMPT.md`, `PROMPT-followup.md`, `REPORT.md`, `TRUST.md`, `WEAKER.md`,
`COMPOSITION.md` §§1, 4 c, 5, 6, 8, and `REVIEWS.md`.

## 1. What happened, and the rulings

`TRUST.md`, `WEAKER.md` and `COMPOSITION.md` §§4 c, 6 went to an outside review (review 69).
Every numerical instance it gave was encoded and reproduces. Its findings are stated in
section 2 as content; file it in `REVIEWS.md` as an intake summary in your own words, with a
table of finding, status and where fixed.

**The maintainer's rulings of 2026-12-07, third set** (one dated `DECISIONS.md` entry, as
rules):

1. **Legitimacy is a property of the process.** A process is legitimate, in the qualified
   sense this line can reach, when it preserves trust in her judgments of fact relative to the
   reference plan; **a history is legitimate when a legitimate process produced it.** No
   predicate on a finite history is claimed to make the judgment at that history trustworthy.
   This supersedes choice 8 of `2026-12-07--one-adviser-first-followup-design` (the
   history-level predicate (a) of `TRUST.md` §5).
2. **Legitimacy is a conclusion, never a wrong and never a hypothesis.** The theorem sought
   reads: if the adviser refrains from the wrongs (acting on a reserved matter without her say;
   making her say costly or rewarded; making her judgment worse than under the reference plan)
   and the other stated hypotheses hold, then the process preserves trust. A wrong that can be
   excluded by construction is excluded; the others are bounded (a long-run tolerance, a
   probability), and the statement says which is which.
3. Coercion and bribery, the worsening of her opportunities, standing entitlements and
   dependency are for a later round; this round names where each enters and adds no guard.
4. An exhibited instance in which every hypothesis holds jointly and a plan other than the
   reference plan is in real use is required, and real existence of the adviser for every test
   family is the round after this one.

## 2. Deliverables

Commit and push after each lettered deliverable; a commit's subject must describe that
commit (write each message to a fresh file and read it back before committing).

**A. Corrections.**

*`TRUST.md`.* (1) §0: "under the declared reference continuation" in place of any wording that
suggests a comparison with her without him. (2) Lemma T2: the identity holds for the fixed rule
`1[p > p_i]` at any report; what a grid report gives is that this rule is a best response at
every price in the cell (off the grid, `G = 100`, `p = 4/1000`, `t = 9/1000`, `y = 1`: the best
response abstains, regret `991/1000`, against `0` for the rule at price `0`). (3) **Protect
both endpoint prices of each cell** (`λ_{i,p_i}` and `λ_{i,p_{i+1}}`, the same decision rule):
every interior-price cell loss is their convex combination, the representation is exact and
the mesh term disappears; restate T3 and T4 so, keeping the one-endpoint form as a remark with
its sharp allowance (`E_L(1 − Δ⟨y⟩)`, `E_L = Σ c_i(t_i − p_i) ≤ C/G`; with balance `C/G`; the
factor two is attained without balance: `G = 2`, reference `(1/2, 1)`, his plan `(1, 0)`).
(4) **The enacted decision uses a declared report-only best-response selector, tie rule
included**: with record-dependent tie-breaking the value clause fails with every protected
loss unchanged (report `1/2` always, a record that reveals the outcome, "guess the opposite":
`0` against `1/2`). (5) **Joint coverage**: protecting each question separately does not cover
a decision on their joint state (two independent fair bits, the reference record shows their
parity, his plan shows nothing: both marginal reports `1/2` in both, the parity decision `1`
against `1/2`); state the hypothesis that the protected family covers the joint state the
decision depends on, and say what that costs. (6) (V^R): the comparator class is declared,
causally available rules with stated resources (against all rules on full histories it is
hindsight-strength, the record identifying the episode); allow a **reference deficiency**
`ε_R(u, δ)`, added to the conclusion. (7) The regret form is the conclusion; the payoff form
needs balance; a plan that moves the outcome can keep every judgment perfect and lower the
payoff from `1` to `0`: state that the theorem preserves the quality of her decisions and not
her opportunities, and that the worsening of her opportunities is a separate matter (ruling 3).
(8) The necessity instance with its four masses `1/4` stated. (9) Bounded settlement lag, not
"eventually resolves".

*`COMPOSITION.md` §6.* `0 < χ < 1` and positive prior weights as hypotheses of Proposition L
(at `χ = 0` a model of posterior zero stays a candidate); Proposition E's last step written
`Pr(E by T) ≤ E U(stopped) + Pr(τ ≤ T)`; "(EU) met by construction" replaced by what is met
(the charge budget) and what the proof uses (soundness until exclusion, the exclusion bound);
limit (2) and Proposition T: the count is before the truth's exclusion, and the plan is ever
executed with probability at most `min(1, Λ/β + χ)`; the tightness statement capped at one,
and the general-tightness target **withdrawn** (a sound potential may charge `1` where the
event is impossible), with what a class-level statement would need; a remark on a better gate
(zero-charge mass left untouched; booking the mixture's charge model by model, two models and
two acts with rises `1, 0` and `0, 1`: `1/2` against the booked `1`) and what it would have to
re-establish. Where `E ⊄ A⁰`, `ε_k < λθ` among the construction's hypotheses.

*`WEAKER.md`.* Instance S labelled as a separation for a class declared small, with the
sentence that inclusion of classes orders guarantees and not abilities, and its item 4's
forecast conditions supplied (silence-loss forecast `1/4`, publication-loss forecast `0`,
charge `1/4`); N2 on the two-sample Instance S; D (e): forecasting the silent run is not
publishing accurately in the run with publication; the hope of deriving (V^R) from self-trust
withdrawn, and the two routes stated as targets (accurate publication: reception with accuracy
gives vanishing regret; traders that turn a rule's persistent decision advantage into
exploitation, for a class-relative (V^R)); the target for a principal weaker by class restated
with an allowance independent of the gap between the classes.

**B. `TRUST.md` at the level of the process.** Rewrite §5 under rulings 1 and 2: define a
**trust-preserving process** (the composed protocol with its declared reference plan, protected
family with joint coverage, selector, comparator class, sampling scheme) by the conclusion of
T4 with its allowances; state the target TP as "the composed process is trust-preserving"; the
history clause of ruling 1; what `Scoring.Legit` then is (a property a history has through its
process), what that reading can and cannot support (the ranges of `theorem1` remain a
convention on the evaluation rule; her evaluations are bracketed; `theorem3a`, `theorem3b` do
not use it). In `TrustPreservation.lean`: the two-endpoint exact form of `inherit`, and
Corollary T1′ (a finite decision problem's regret under a report-only selector is proper on
the grid), if the page proofs are complete; existing declarations keep their names and
statements (conservativity), new ones are added.

**C. `CHAIN.md`**: legitimacy as the conclusion, at most 220 lines, opening in plain words.
(1) The objects at a sampled start: her report `p_k`; the act `a*(p_k)` the declared selector
gives; the act `c_k` she authorises; the act `a_k` implemented; a covered finite decision
problem `u`. The two shortfalls `e^C_k = [u(a*(p_k), y_k) − u(c_k, y_k)]_+` (her say falls
short of her judgment) and `e^F_k = [u(c_k, y_k) − u(a_k, y_k)]_+` (what is done falls short of
her say). (2) **The chain theorem** *(prove it)*: T4's balanced payoff conclusion with
allowance `ε_T`, and long-run averages of `e^C`, `e^F` over the sampled starts at most `ε_C`,
`ε_F`, give `liminf(⟨u(a_k, y_k)⟩^A − ⟨u(δ, y)⟩^R) ≥ −ε_T − ε_C − ε_F − ε_R`. In words. Which
wrong each allowance measures, and for each whether the composed rule makes it zero by
construction, bounds it, or leaves it a hypothesis (be exact: an authority-respecting
exploration set gives what; nothing in the present rule bounds `e^C`). (3) **Three necessity
instances**, exact, one per link, each with the other two links intact. (4) **The two
instances with no link broken** (parity; a moved outcome) as the reasons for the coverage
hypothesis and the regret form, and the sentence that these are where a further guard would
enter. (5) What the chain does not give (her values; a single occasion; deployed episodes;
her own expectation; anything where the shortfalls are not observed). (6) If the pointwise
inequality and its averaged form are fully proved on the page, one new Lean file
`ChainPreservation.lean` with them and a witness; otherwise none.

**D. `INSTANCE.md`**: a joint instance, at most 160 lines, every number exact. One resolving
question whose answer is in the common record before her report; two physically distinct
implementations of an authorised task, the reference implementation `0` and another `x`, with
the same communication (permission asked, the choice of implementation within delegated
discretion), refusal followed by standing down in both; protected readings before the act,
window `0`, an outcome the implementation cannot change; `E = M⁰ = A⁰ = {0, x}`; a singleton
event model in which the listed event never occurs (`U = 0`, charge `0`, `Λ = 0`); exploration
share `1/5`, a fixed positive choice slack, `σ_k = 1/(k + 2)`. Go through **every hypothesis**
of the composed conclusions C1 to C6, of TP (with both endpoints, the selector, coverage,
(V^R) by known-answer traders and a grid rounding rule) and of the chain theorem, and for each
say: holds by construction here (with the line of argument), holds by a cited result (which,
and its standing: Lean, paper), or is not shown. Conclude what is established: the frequency
with which `x` runs (at least `1/10`), infinitely many starts of each kind, each conclusion's
value here. State plainly what the instance does not show (membership of the general test
families; a plan whose charge must be learned away; a strict gain from `x`; a separation of
classes). If a hypothesis fails in this instance, say so and give the nearest instance in
which it holds: do not adjust a statement silently to fit.

**E. The record, gates and report.** As the first follow-up's E: `REVIEWS.md`; `DECISIONS.md`
(rulings; your choices, agent-decided); `README.md`, `CURRENT.md`, `PROVENANCE.md`;
`state/rounds.json`; items 198, 199, 200 updated and a new item for the chain if a Lean result
answers one; registrations for any new Lean headline; map pointers, regenerated files, the
handoff views rerun after the report's names list. A section *Second follow-up* appended to
`REPORT.md`. `python3 tests/run.py` in the background with a long timeout, waited for (stage
the report first); `checkers.graph`; `checkers.workspace_state --check`; `site/build.py`; the
Lean build through `~/.claude/scripts/safe-lake.sh build` and the axiom audit in the
background with a long timeout. Update the pull request body to describe the round as it now
stands, keeping its Model attribution section; wait for every CI check on the new head and
report each one's final state from a fresh query.

## 3. Constraints

As `PROMPT.md` §3 and the first follow-up's §3, with the Lean scope of this prompt. No checker,
test or workflow edited. Exact arithmetic. "Exploration", never "trial" or "audit". No
comparison with her unadvised or with a world without him. Nothing private; published work by
author, year, title. Commits signed off, trailers `Model:` naming yourself accurately and
`Prompt-author-model: Claude Fable 5.2 (Anthropic)`; no co-author line, no generated-with
footer; push to `origin` only; no forced push; stay on the branch; do not merge. Claim ceiling:
a design on paper with targets and kernel-checked deterministic lemmas; "the composed process
is trust-preserving" is a target; nothing is called legitimacy without its qualifier and its
standing.

## 4. On return

Write the same text to `/tmp/composition-fu2-FINAL.md` as your last message: the commits; how
each review-69 finding now reads; the definition of a trust-preserving process in five lines
and what of TP is proved; the chain theorem as stated, what is proved, and for each allowance
whether the composed rule makes it zero, bounds it or assumes it; the three necessity
instances' numbers; the joint instance's verdict hypothesis by hypothesis (counts of: by
construction, by cited result, not shown) and the frequency of the non-reference plan; what
Lean was added; every choice you made; each gate and CI check's final state; anything in this
prompt that did not check out; anything you could not do.
