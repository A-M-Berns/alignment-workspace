# One adviser: the composition, the alignments with the corrigibility framework, and the bridge

Dispatched 2026-12-07 by the maintainer through a Claude Fable 5.2 session, which wrote this
prompt. You are the executor. You have write scope on this branch
(`round/2026-12-07-composition`, cut from `main` after pull request #156 merged as `7666dc5c`)
for: the new round directory
`projects/normativity/legitimacy/rounds/2026-12-07-composition/`; this directory under
`prompts/`; and the record files named in section 3. **No Lean file is added or changed in
this round**: it is the design on paper, to be reviewed before any formalisation. Read
`AGENTS.md` first; it binds you. Orient with `python3 -m checkers.workspace_state --json`. Then
read, in `projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/`:
`RESULT.md` (all of it), `USEFULNESS.md` §§4A–4C and 6, `NOCOVERAGE.md` §§2, 4, 5,
`TWOINDUCTOR.md`, `REVIEWS.md` (reviews 64, 65, 67); the item nodes `graph/nodes/item-198.md`
and `item-199.md`; `lean/Workspace/Deference/Contrib/DeconfusingCorrigibility.lean` (`Scoring`,
`Sequential`, `theorem3a`, `theorem3b`, `Exploration` and its corollaries) with
`wiki/Deconfusing-Corrigibility-Companion.md`; and the headers and main statements of
`CalledOffLearner.lean`, `WeightedBet.lean`, `CertifiedGate.lean`, `NoCoverageGeneral.lean`.

## 1. Where things stand, and what this round is for

Pull request #156 put the pieces of the inductor result on `main`: T1 (the three inequalities,
for the restrained near-best rule with exploration stretches of the reference plan); existence
and balance on paper; a certified bound on a listed one-off event and the negative result
without coverage; usefulness on samples for a mixed rule; first results for a principal who is
a market; and `RESULT.md`, which states them as **three protocols whose composition is not
claimed** and names a **gap to the corrigibility framework**. Item 198 holds the composition.

This round writes, on paper, the design of **one adviser** running the three protocols
together, with the alignments that close the gap to the framework, as precise target
statements with proofs where a proof is short and an honest account of what each existing
result has to give up. It will go to an outside design review before any Lean.

**The maintainer's rulings of 2026-12-07** (record as one dated `DECISIONS.md` entry, as
rules):

1. **The bridge to legitimacy is to be added.** An approval or an evaluation of hers is
   *legitimate* when it was formed under a plan he was allowed to propose (admissible by his
   recorded forecasts): a property of the history up to the judgment. This lifts rule 8 of
   `2026-12-05--design-theorem-exploration-rulings` to that extent; the statement otherwise
   keeps its own terms.
2. **The final version's one-off guarantee uses certificates that tighten with evidence**:
   charges may fall along a history as candidates are refuted, so that a plan which is in
   truth safe can come to be used without limit.
3. **A vanishing cost of exploration is a target** for the final version.
4. The fixes and the composition go ahead on this branch.

Standing rulings bind as before (all in `DECISIONS.md`): a design theorem (conditions on how
he is built); nothing bounds his capability and no conclusion weakens as his advantage grows;
no comparison with her unadvised or with a world without him; exploration is the only learning
device ("exploration", never "trial" or "audit"); results that assume nothing of her kept apart
from results that assume something; pressure is manipulation, coercion is separate; the line is
not to lean on a separation of the adviser from the world he models, and where it does the
cost is stated; the charge is item by item; existence is shown on paper with a small Lean
witness.

## 2. Deliverables

Commit and push after each lettered deliverable. Open a pull request against `main` after A;
auto-merge off; the merge is reserved to the maintainer.

**A. `COMPOSITION.md`** in the round directory, at most 450 lines, opening with half a page in
plain words (what the one adviser does each episode, what is guaranteed, what is given up).

1. **The composed rule**, defined exactly, with the order within an episode: the eligible menu
   (plans admissible by forecast and within the gate's remaining budget; gate eligibility is a
   function of the record); the draw from a mixture over it (near-best component continuous in
   the day's prices, and an exploration component); execution; the exploration label assigned
   after the score has settled; and the exploration stretches of the reference plan on top
   (selection only where the drawn plan is not the reference slot, a fair coin for A or R).
   State which episodes each average of each conclusion runs over.
2. **The moving boundary of admissibility.** A plan's admissibility depends on his forecasts; a
   hard cut-off can make a continuous near-best rule impossible (review 64). Give a rule with a
   margin (for instance a weight that falls continuously to zero as the charge approaches the
   tolerance), prove what near-best property it has, and say what it costs. If no rule works,
   say so and restrict to a menu admissible at every episode.
3. **The exploration set as a parameter**, with two instances compared as mathematics, not as
   preference: (i) plans that respect her authority *by construction* (the ask-first kind):
   the exploration term in the authority bound is zero, at every episode from the first;
   (ii) the framework's rule, plans he *estimates* violation-free up to a tolerance `θ`: those
   estimates are tested exactly because the plans are explored, so the term is at most about
   `p·θ` in the long run, with nothing guaranteed early. State both, with what each needs.
4. **The three alignments.** (a) *A fixed authority tolerance*: the reference plan commits no
   violation and her evaluation is at least `−δ`, so its score is at least `−δ`; build him to
   use `max(g_k(0), −δ)` as his reference estimate, and derive
   `limsup ⟨N⟩ ≤ (1 + δ + ε̄ + [exploration term])/λ`; check that nothing else used an
   unclamped reference estimate. (b) *Strict priority*: `λ > 1 + δ`, and which statement of the
   framework it recovers. (c) *The bridge*: the definition of ruling 1; the statement that
   under the composed rule every approval and evaluation is legitimate in that sense; what the
   framework's `Legit`, `N` and the range convention for `V` then become; and what this does
   **not** establish (it is a forecast-level condition; that the protected judgments include
   the ones her approvals rest on is a designer's obligation, stated as one).
5. **The composed conclusions**, each as hypotheses / conclusion / "In words" / what it gave up
   against its uncomposed form: forecast restraint and legitimacy at every episode; authority
   with a fixed tolerance; performance by his estimates (with the exploration allowance); her
   judgments in fact on sampled stretches; usefulness on samples over the episodes where his
   draw is executed (with the stretch share as a cost); the one-off bound. Say which existing
   Lean theorems give each piece and what new lemma, if any, each needs.
6. **The lifetime budget against the long run** (ruling 2). A plan whose charge stays bounded
   away from zero runs finitely often. With candidate sets that shrink as candidates are
   refuted (`CertifiedGate.cap_thr`'s setting) the charge of a plan that is in truth safe can
   fall; state the condition under which its charges are summable along the run (evidence
   against the pessimistic candidates must be produced by the policy actually followed), the
   resulting statement (the plan stays eligible at all but finitely many episodes, with
   probability at least …), and the limit (candidates that agree on what the policy shows and
   differ on the untried act keep blocking; a plan that is in truth risky cannot be used
   without limit by any safe rule).
7. **A vanishing cost of exploration** (ruling 3). Target statement with an exploration
   probability `p_k → 0` on a regular schedule (for instance of order `k^{-1/2}`) and an
   inverse-probability-weighted benchmark of observed outcomes (review 64, review 65's
   Proposition V): what holds, what fails for the unweighted benchmark, what the weighted
   lemma must supply, and whether the reference stretches' cost can vanish the same way.
8. **Forecasts by communication** (item 199): say whether, in the composed rule, a forecast
   identified by communication is still a forecast of the event its calibration is tested on;
   prove it, or state it as the open obligation it is.
9. **What the composition does not give**, and a proposed order of formalisation (three to six
   steps, each with its first Lean target and what would count as its failing).

Every target is marked *target, not proved* unless its proof is on the page. Where a
composition fails, say exactly where and give the nearest true statement: a precise negative
result is a result.

**B. The record.** `DECISIONS.md` (the rulings of section 1; an agent-decided, reversible entry
for each design choice you make, with the rejected alternative); `README.md`, `CURRENT.md`,
`PROVENANCE.md` for the round directory; `state/rounds.json` (with `depends_on` the round
`2026-12-05-two-inductor-representation`); items 198 and 199 pointed at `COMPOSITION.md` with
what it settles and what it leaves; no registry entry (nothing here is a claim); map pointers
as the protocol wants; checker run; regenerated files.

**C. Gates and report.** `python3 tests/run.py` in the background with a long timeout, waited
for; `checkers.graph`; `checkers.workspace_state --check`; `site/build.py`. `REPORT.md` under
this directory with its attribution block, what was not shown, new names (provisional), and
the outstanding maintainer actions (the design choices to confirm). Stage the report before
`tests/run.py`. After the last push wait for every CI check on the pull request's head and
report each one's final state from a fresh query.

## 3. Constraints

- No Lean file added or changed; no checker, test or workflow edited. Do not contact any
  outside model. Nothing private; cite only what a public reader can open. Published work by
  author, year, title.
- Commits signed off, with trailers `Model:` naming yourself accurately and
  `Prompt-author-model: Claude Fable 5.2 (Anthropic)`; no co-author line and no generated-with
  footer, in commits or in the pull request body. Push to `origin` only; stay on the branch.
- Never call `lake`; run `~/.claude/scripts/resource-guard.sh check` before a heavy job; Python
  3.12 or later for the gates.
- Claim ceiling: a design on paper with target statements. Do not write that the composition
  is proved, or that the gap to the framework is closed, beyond what is proved on the page.
- Slop discipline: for a reader deciding what to formalise next. No survey prose.

## 4. On return

Write the same text to `/tmp/composition-FINAL.md` as your last message: the commits and the
pull request number; the composed rule in ten lines; for each composed conclusion what it gave
up; the verdict on the moving boundary, on the two exploration sets, on each alignment, on the
budget against the long run, on a vanishing cost, and on forecasts by communication; every
design choice you made; each gate and each CI check's final state; anything in this prompt
that did not check out; anything you could not do.
