# One adviser, third follow-up: the corrections after the standards review, the slots, and the inputs

Dispatched 2026-12-07 by the maintainer through a Claude Fable 5.2 session, which wrote this
prompt. You are the executor, on the branch `round/2026-12-07-composition` (pull request #157,
head `bc7357a5` before this dispatch). Write scope: the round directory
`projects/normativity/legitimacy/rounds/2026-12-07-composition/`; this directory under
`prompts/`; the record files a registration touches; and
`lean/Workspace/Deference/Contrib/ChainPreservation.lean`, additions only. Read `AGENTS.md`
first; it binds you. Then read this round's three earlier prompts, `REPORT.md`, `CHAIN.md`,
`INSTANCE.md`, `TRUST.md`, `REVIEWS.md` and `COMPOSITION.md` §§0, 1, 4 c, 5.

## 1. What happened, and the rulings

`CHAIN.md`, `INSTANCE.md` and `TRUST.md`, with the design behind them, went to an outside
review (review 70) that was asked to judge the result against the programme's standards for a
result and to list its inputs. Every numerical instance it gave was encoded and reproduces.
Its findings are stated in section 2 as content; file it in `REVIEWS.md` as an intake summary
in your own words with a table of finding, status and where fixed. Its verdict in one line:
the finite mathematics stands; the interpretation outran it.

**The maintainer's rulings of 2026-12-07, fourth set** (one dated `DECISIONS.md` entry, as
rules):

1. **Legitimacy is stated explicitly at the level of the process.** The property proved is a
   property of a process and its run. It is not claimed to make any particular judgment or
   finite history trustworthy, and the framework's predicate on histories is not said to be
   instantiated by it, for judgments of fact as for the rest. Whether the framework's first
   theorem is restated at process level is reserved to the maintainer.
2. **The chain is an account of how decision quality can be lost; it does not classify
   wrongs.** Its allowances are performance quantities. A wrong is excluded or bounded by a
   structural guard, and a separate statement shows what the guard does to an allowance.
3. **Coercion, bribery and the worsening of her opportunities are open research, and the
   theorem carries a slot for each**, so that the work can proceed apart from the rest: the
   authorisation shortfall, and a new allowance for the worsening of her best available
   outcome. No guard for either is proposed in this round.
4. **Every input carries four answers**: who provides it; how one would know it was provided
   correctly; what fails if it was not; why it is a natural thing to ask for and can be
   provided. No new declared input is introduced to repair a counterexample before a
   structural condition over existing inputs has been tried; inputs are derived from one
   another where possible.
5. **Every part of the result carries its standing**: kernel-checked; on paper and read by an
   outside reviewer; on paper and unread; a target; an idea.

## 2. Deliverables

Commit and push after each lettered deliverable; write each commit message to a new uniquely
named file and read it back before committing.

**A. `CHAIN.md`.**

1. *Labels.* The allowances are named for what they measure: `ε_T`, comparative decision
   regret; `ε_C`, the authorisation shortfall against the declared selector; `ε_F`, the
   implementation shortfall against the authorised act; `ε_R`, the reference deficiency. Each
   keeps a sentence on which wrong can produce it, and the page says that none of them
   identifies a wrong, with the instances: `e^F > 0` where she approves a task worth `1` and
   he stands down, nothing being done without her say; `e^F = 0` where an unauthorised act of
   equal payoff is done; `e^C > 0` where she declines for a reason her report does not carry;
   `e^C = 0` under a threat that fails or a reward for what she would have authorised anyway.
2. *Standings.* `e^F = 0` by construction holds where the execution protocol implements
   exactly the recorded authorised act; a plan that merely acts only on her approval does not
   give it. `ε_T`: forecast restraint bounds the forecast charge by the tolerance, and a plan
   of charge zero by definition is realised as no worsening only with the calibration or
   invariance premises. `ε_R` is not "none of his": the reference communication and the
   history up to the start can cause it.
3. *The opportunity allowance.* Define `ε_O := limsup (⟨max_a u(a, y)⟩^R − ⟨max_a u(a, y)⟩^A)_+`,
   the worsening of her best available outcome between the samples. Restate the theorem
   **without** the balance hypothesis: from T4's regret conclusion and the two shortfall
   bounds, `liminf(⟨u(a_k, y_k)⟩^A − ⟨u(δ, y)⟩^R) ≥ −ε_T − ε_C − ε_F − ε_R − ε_O`; the balanced
   form is the case `ε_O = 0`. Prove it; add it to `ChainPreservation.lean` (new declarations,
   existing ones unchanged) with a witness in which the opportunity term is attained; the
   moved-outcome instance of §4 becomes its necessity instance.
4. *What the chain is exhaustive of, exactly.* With coverage and every allowance zero no
   persistent average payoff deficit against a declared rule is possible: that is the theorem.
   What remains outside it, each with its instance: a poor reference (her record contains the
   answer, her report is always `0`: `ε_R = 1/2` with nothing else broken); one harmful
   occasion in a good average; her authority violated at no cost in payoff; a decision on a
   joint state; her values.
5. *The slots* (a short section). For `ε_C` and `ε_O`: the quantity; what a future guard would
   have to prove about it; what else it would need (for `ε_C`, an account of how her say comes
   from her judgment); the necessity instance; and the sentence that the quantity records a
   consequence for her decisions and does not say which conduct is a wrong.

**B. `TRUST.md`.** (1) Make the direct inequality primary,
`limsup(⟨Reg_u⟩^A − ⟨Reg_u⟩^R) ≤ κ_q(u) ᾱ`, with the comparison against a declared rule as
its corollary; require the report-based selector to be in the declared class. (2) The sharper
constant `max_i { c_i(1 − s_i)/w^-_{q,i}, c_i s_i / w^+_{q,i} }` stated, the present one as an
upper bound; "exact" said of the representation, not of the constant. (3) A limit added:
exactness is for grid reports, not for her unrounded credence (raw credence `3/5` accurate,
`G = 2`, report `1/2`; a bet at price `11/20`: the selector abstains, betting always earns
`1/20`). (4) §5 under ruling 1: a trust-preserving process is an environment-relative
certificate of asymptotic comparative decision performance on the declared samples; a history
may record that such a process generated it; the sentence that this does not instantiate the
framework's predicate; remove any wording that makes holding the property depend on its having
been proved.

**C. `INSTANCE.md`.** (1) The present two-slot instance is retitled a partial joint
specification, its conclusion reworded (three hypotheses are not shown; the record conditions
are stipulated without a generator), and the count of starts either proved `O(log n)` by a
counting-martingale bound on dyadic horizons or weakened to density zero. (2) **A second
instance in which restraint binds and there is a strict gain**, gone through hypothesis by
hypothesis in the same three verdicts. Three slots, one fresh fair bit `y_k` per episode
generated after the episode's forecast and assignment, `G = 2`, the decision "guess `y`":
slot `0` says nothing about the bit (her report `1/2`); slot `x` reveals it (report `y`);
slot `b` misleads (report `1 − y`). All three ask for and implement her authorised guess. In
the coordinate order `(0,−), (0,+), (1,−), (1,+)` the expected endpoint losses are
`(0, 1/4, 1/4, 0)`, `(0, 0, 0, 0)` and `(1/2, 1/2, 1/2, 1/2)`; the charges are `0` for `x` and
`3/2` for `b`. With `E = {0, x}`, `M⁰ = {0}`, exploration share `1/5`, slack `1/10`,
`α_k = 1/(k + 2)`, `μ_k = α_k/2`, estimates `1/2` and `1`: `b` has weight zero at every
episode, `x` runs with probability `9/10`, the average score tends to `19/20` against `1/2`
under the reference plan, a gain of `9/20`. Verify every number. State what is stipulated (the
prices; the forecasts for the slot that never runs are prices of an event that never occurs,
so no calibration conclusion is drawn on its empty sample, and a family with finitely many
realised occasions contributes only finite prefixes), what is by construction, what rests on a
cited result, what is not shown (membership of the families conditioned on a communication
and of the weighted families; her reception of the message; his forecast of her reaction to
the excluded message; a generator for the record), and that this is a witness of the
test-family conditions with stipulated prices, not a constructed adviser.

**D. `INPUTS.md`**, at most 240 lines. (1) A table of every declared input and every
hypothesis about her or the world that `COMPOSITION.md`, `TRUST.md` and `CHAIN.md` use, each
with the four answers of ruling 4 in a line each, and a mark where no argument of naturalness
is available. Include at least: reserved matters and what an approval authorises; the
violation count; the finite menu and each slot's conduct; the reference plan; `A⁰` and `M⁰`;
the exploration set; the score and her evaluation of an episode (say plainly that nothing
protects it and that calibration of a score does not validate it); the protected questions,
losses, weights, grid and reading occasions; the selector (and that it is not thereby her
decision rule); coverage; the comparator class; the settlement lag and the window; the numeric
schedules; the record's accuracy; faithful execution; the outside draws and their
independence; assignment invariance and (PE); infinitely many starts; the market's
non-exploitation by each family (which are proved members, which not); her being a market and
her traders; the listed event, kernel class, potentials, truth in the class, (Sep); the budget.
(2) Which inputs are to be **derived** and from what (`M⁰` from the forecast definitions;
`A⁰` from an access-control specification; the label laws; balance from the coin; infinitely
many starts from the selection mass; coverage from the decision's specification; the derived
quantities `ε_R`, `κ̄`, `x̄`; reference value from her procedure). (3) Deriving the protected
judgments from her reserved decisions: what it gives (no unrelated protected question), where
it works (a payoff that factors through one binary state) and what it leaves out (whether the
declared payoff carries her reasons; her opportunities; unforeseen decisions; judgments about
delegation). (4) The error terms: for each allowance and parameter, who can improve it, at
what cost, and what stops it (the tolerance, the stakes multiplier, the exploration share,
the selection rate and window, the slack, the margin, the clamp, `ε_T`, `ε_C`, `ε_F`, `ε_R`,
`ε_O`, the budget, the initial potential, the exclusion threshold, the grid). (5) The
standards: a nine-row table with your own verdict (met, partly, not met) and the statement
that decides each; do not report a standard as met that the review found partly met unless
this round changed the deciding statement.

**E. `COMPOSITION.md`**, wording only: §0 and §4 c brought into line with rulings 1 and 2;
the sentence on capability reads that the bounds contain no bound on his capability and apply
uniformly to advisers meeting the same declared interfaces, test-family obligations and
environmental assumptions, the persistence of those under greater capability being a separate
obligation.

**F. Standing, record, gates, report.** `CURRENT.md` gets a table of the round's parts with
the standing of ruling 5. `REVIEWS.md`; `DECISIONS.md` (rulings; your choices,
agent-decided); `README.md`, `PROVENANCE.md`; `state/rounds.json`; items 198 to 201 updated,
and two new items through their item nodes, one for a guard bounding the authorisation
shortfall and one for a guard bounding the opportunity allowance, each a self-contained
specification marked open research; registration for any new Lean headline; map pointers,
regenerated files, the handoff views rerun after the report's names list. A section *Third
follow-up* appended to `REPORT.md`. `python3 tests/run.py` in the background with a long
timeout, waited for (stage the report first); `checkers.graph`;
`checkers.workspace_state --check`; `site/build.py`; the Lean build through
`~/.claude/scripts/safe-lake.sh build` and the axiom audit in the background with a long
timeout. Rewrite the pull request body to describe the round as it now stands in plain
language (what is proved and where, what is on paper, what is open, the two slots), keeping
its Model attribution section; wait for every CI check on the new head and report each one's
final state from a fresh query.

## 3. Constraints

As the earlier prompts' §3, with the Lean scope of this prompt. No guard for coercion,
bribery or the worsening of her opportunities is proposed; no condition on the reference plan
is added; nothing about existence of the adviser beyond what is already on the page. No
checker, test or workflow edited. Exact arithmetic. "Exploration", never "trial" or "audit".
No comparison with her unadvised or with a world without him. Nothing private; published work
by author, year, title. Commits signed off, trailers `Model:` naming yourself accurately and
`Prompt-author-model: Claude Fable 5.2 (Anthropic)`; no co-author line, no generated-with
footer; push to `origin` only; no forced push; stay on the branch; do not merge.

## 4. On return

Write the same text to `/tmp/composition-fu3-FINAL.md` as your last message: the commits; the
chain as now stated with its five allowances and what was added to Lean; the second instance's
verdict hypothesis by hypothesis (counts) and its numbers; the inputs with no argument of
naturalness; your nine-row verdict; the standing table; every choice you made; each gate and
CI check's final state; anything in this prompt that did not check out; anything you could
not do.
