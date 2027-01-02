# Attention

**The filed requests for work** — what the program asks of a round or a
contributor, item by item. This is not an inventory of everything unsolved, and
an item's absence means nobody has asked for it, not that it is easy. What
matters most right now is the site's priorities ordering, derived from the
standing scores; the maintainer files items here informed by it, and each entry
on that ordering links the open items filed against its concept. GitHub issues
mirror this file; this file does not mirror them. Each item states the problem
precisely, points at the context, says what a solution must ship, and carries a
difficulty tag.

What a solution must ship is set by `CONTRIBUTING.md` and is the same for
everyone: a theorem ships as statement + implementation + test + a necessity
witness per hypothesis where feasible; Lean ships building and auditing clean; a
witness ships as the exact instance and the check that verifies it.

**Every item is a self-contained round specification** an arbitrary agent could
execute: a precise statement, the deliverable shape, an acceptance check stated
as something CI runs, a context pointer with exact paths, and a difficulty tag.

Contributors propose items as issues and do not file them. A maintainer-dispatched
round may file within its own scope, with its `PROMPT.md` as the authorization and
the filing named in its report — see `AGENTS.md`, *Demand-gating*.

**Standing item family: Lean ports.** Every `test-supported` or
`enumeration-verified` registry entry is implicitly a port target; the maintainer
promotes selected ones to explicit items.

Difficulty tags: **[entry]** — self-contained, needs no new mathematics.
**[substantial]** — a real result, scoped. **[open]** — nobody knows, and it may
be impossible.

---

## Where ingenuity is the bottleneck
**A standing section, and the only part of this file that is not a work order.**
Every numbered item below is a request for *execution*: a round specification an
arbitrary agent could run against a stated acceptance check. These are requests
for an *idea*. They are the places where the program knows what it wants and does
not know what kind of statement would supply it — so dispatching a round would
return the observation rather than the result.

The section exists because that failure is invisible in a file of items. An
`[open]` item still asserts that the target has a shape; a question here asserts
that it does not yet, and says what killed the obvious shapes. **An entry
graduates by becoming a numbered item** — which is what it means for the missing
idea to have arrived. That has happened once already: the question of what
quantity could price a jurisdiction assignment left this list when Stage IV
sharpened it enough to file as item 28. The normativity line has nothing here for that reason: its
hard problems are open, but their shapes are known and they are filed as items 1
and 2.

An entry states the question, why the obvious moves fail *with the evidence that
killed them*, and what a good answer would let the program file next. Without the
third part it is a wish, not a question.

### Q1 — What kind of statement bounds the near-indifference leakage?
<!-- workspace-priority: project=deference; dispatchable=no -->

Margin-gated calibration is the only non-circular competence candidate, and it
asserts nothing where the principal is near-indifferent. The mass of that region
is a fact about the **agent's credence**, not about the principal, so no
strengthening of a competence hypothesis can reach it — and unbounded it makes
the bound `2η + 2B`, which is vacuous. The one lead relocates the leakage into a
decision-time observable and does not bound it.

*What is missing:* a hypothesis shape that is neither a competence claim nor the
conclusion. Item 25 asks for the verdict in the negative direction because that
is the cheaper one; it does not know what a positive answer would look like.

### Q2 — What disciplines the grade-to-quantity relation?
<!-- workspace-priority: project=deference; dispatchable=no -->

Everything epistemic in the deference line rests on a relation between what the
principal grades and what the intervention is worth. Assumed *uniformly* it makes
the market dispensable — the conclusion follows in three lines with the bound
attained — so the target has to be a statistical relation, derived. But the
relation mentions only the principal and the world, never the agent's credence,
so **no coherence or no-exploitability condition on the agent can establish it.**
No round is filed for that unresolved hypothesis shape.

*What is missing:* either a reformulation whose subject is something the agent's
own dynamics can constrain — the candidate is discipline on the agent's
*estimate* of the discrepancy once grades are themselves scored — or an argument
that the residue is irreducibly a competence assumption and should be declared
rather than derived.

### Q3 — How is foreclosure expressible?
<!-- workspace-priority: project=deference; dispatchable=no -->

The residue of the skeleton's `FU[g]` hole after items 27 and 28 took the rest.
Two holes: no operation reassigns the authorization relation at a later index,
which is what the movement's own statement is about; and the interface is one
decision index deep, so **foreclosure — an advisor removing the principal's
*later* ability to correct — is not expressible at all**, which is arguably the
failure mode corrigibility most needs to rule out.

**Three candidates, and what each one killed.**

*Cartesian frames* represent the future principal's corrective situation as a
frame and separate two ways of losing it — restriction as `Commit` with proper
additive subagency, transfer as `External^{/}` with a multiplicative one — by
whether the reachable worlds shrink. That is an object for **what is lost**. It
supplies no operation at a later index and no authorization relation, a frame has
no time coordinate, and the round's own red team found the transfer arm cannot say
anything holds the transferred coordinate.
`projects/deference/notes/CARTESIAN_FRAMES_DEFERENCE_BRIDGE.md`.

*Sealed deliberations* — the source corpus's family indexed by the day the
advisor's channel is cut, measuring influence as the gap at a fixed horizon
between the advised run and the sealed one on a shared past. The time coordinate
is real rather than stipulated, and irreversibility has the right shape: influence
admitted before the cut sits inside the baseline and no later measurement sees it.
It carries no authorization relation at all, and measures where deliberation
*lands* rather than where the principal can still *reach*.
`projects/deference/note-dump-2026-08-11/notes/legitimacy-theory-v1.md` §§2.1, 7.1,
adjudicated at
`projects/deference/rounds/2026-08-12-corpus-reconciliation/RECONCILIATION.md` §3.

*A multi-source transition system* — twelve states, reachability as the closure of
a step relation — expresses foreclosure without a field named for authority, and
**repairs the depth hole at the representation level**. Its protection claims were
then refuted in its own Lean: there is no protected coordinate, both capability
predicates quantify the advisor existentially, and an isomorphic system with the
gating field renamed `authorized` passes every test the round ran to show its
field was not a label. Registered as `corrective.*` in
`projects/deference/CLAIMS.md`; item 60 carries the result.

**What a good answer must carry**, which is more than any candidate said alone:
temporal depth and explicit authorization or capability structure at once, plus
the two requirements the third candidate machine-checked as unmet — the principal
must have at least one effect no advisor action can produce, and reachable
corrective capability must quantify the advisor's future actions *universally*.
No combined object has been built and nothing establishes that none exists.
Whether the pair is enough for this entry to graduate is in `DECISIONS.md`'s
queue, which is the live statement of what that turns on.

### Q4 — What certifies resource-separated computational futurity?
<!-- workspace-priority: project=deference; dispatchable=no -->

FAF can name and quote a later market computation, but the current type has no
resource-indexed process state and proves no separation between present naming and
present possession of the quoted result. A later index alone does not show that a
bounded present reasoner has not already performed the computation.

*What is missing:* a minimal execution or evaluation relation with an explicit
present resource bound, a later resource bound, and a certificate that the later
computation is unavailable at the former and available at the latter. It must not
relabel a total presently computable function as a future agent. This is model and
formalization debt; it is the computational half of the successor comparator's
precondition.

---

## Normativity line
Context for all six: `projects/normativity/consolidation-aug9/`, whose `OPEN_PROBLEMS.md`
ranks them and whose theory parts state the surrounding results. Cite claims from
it by identifier.

### 1. Persistence of the certified core minimum — **[open]**
<!-- workspace-priority: project=normativity; dispatchable=yes -->

Containment of the core homothet is linear in the reference at fixed
coefficient, so whether a declared core minimum is satisfiable *at a date* is one
linear program (`NL-SI-A2`, `NL-SI-A3`). What is open is the infimum over dates:
whether a declared minimum keeps being satisfiable as settlement contracts the
region. `NL-SI-A4` shows no finite family of per-date checks decides it, and
`NL-SI-A7` shows both outcomes occur on small instances.

*Deliverable shape:* `lean-proved` in `Workspace.Normativity.Contrib`, or `witness-checked` for the negative direction.
*Acceptance check:* The Lean gate builds and audits clean; or the `witness` checker accepts the trajectory with the `violates-at-least-one` property.

*Context:* `projects/normativity/consolidation-aug9/THEORY_11_SETTLEMENT_INTERFACE.md` §5.
*A solution ships:* either a proof that a positive minimum persists under stated
conditions, with necessity witnesses for those conditions; or a displayed
trajectory driving it to zero under conditions the interface permits.

### 2. A computable coherence modulus, or a proof there is none — **[open]**
<!-- workspace-priority: project=normativity; dispatchable=yes -->

Does a given engine admit a computable tolerance schedule tending to zero, with
its prices provably conforming at every finite date? Open **in both directions**.

**Do not cite the adjacent impossibility results as settling this.** Both the
source's own three-way impossibility and the cited four-way one turn on Gaifman
inductivity, a desideratum the candidate algorithm already fails, and which this
question does not mention.

*Deliverable shape:* `lean-proved`. Nothing weaker settles a question that is open in both directions.
*Acceptance check:* The Lean gate builds and audits clean.

*Context:* `projects/normativity/consolidation-aug9/THEORY_11_SETTLEMENT_INTERFACE.md` §3, §7.
*A solution ships:* a modulus with its conformance proof, or an impossibility
argument that does not route through Gaifman inductivity.

### 3. Registry completeness for the objection grammar — **[entry]**
<!-- workspace-priority: project=normativity; dispatchable=yes -->

The per-table ablation programme gives witnesses for the tables the displayed
grounds exercise, out of thirteen registered. Completeness — that no judge needs
a table the registry lacks — is not established. This is the one gap that would
make a footprint declaration **unsound** rather than merely coarse.

*Deliverable shape:* `enumeration-verified` — domain parameters for the house enumeration checker, covering all thirteen tables.
*Acceptance check:* `python3 -m checkers.run` accepts the registered entry.

*Context:* `projects/normativity/consolidation-aug9/THEORY_7_OBJECTION_GRAMMAR.md` §4.
*A solution ships:* grounds exercising every registered table, the ablation run
over all thirteen, and the result either way.

### 4. Higher-dimensional sharpness for the movement cap — **[substantial]**
<!-- workspace-priority: project=normativity; dispatchable=yes -->

Everything verified numerically in the joint layer is the one-coordinate fixture.
The vertex formulation is stated for general finite regions but only the scalar
case is exercised, and no claim is made that the corrected retention predicate is
the weakest sound one.

*Deliverable shape:* `witness-checked` for the multi-coordinate instances; `lean-proved` for a sharpness result.
*Acceptance check:* The `witness` checker accepts each instance; or the Lean gate is green.

*Context:* `projects/normativity/consolidation-aug9/THEORY_10_JOINT_COMPOSITION.md` §3, §6.
*A solution ships:* the multi-coordinate instances with exact witnesses, and
either a sharpness proof or a witness that the predicate is not weakest.

### 5. Constructing rather than reading the audited pair — **[substantial]**
<!-- workspace-priority: project=normativity; dispatchable=yes -->

The strongest evidence about a non-trivial engine in the normativity line is a
**reading audit** — a clause-by-clause reading of a published source, labelled as
the weakest evidence class in the package. Constructing a minimal instance of the
pair, enough of a market over a declared process to evaluate the interface
predicates against, would move that evidence from the weakest class to the
strongest.

*Deliverable shape:* A construction in `Workspace.Normativity.Contrib` plus registry entries per clause it inhabits.
*Acceptance check:* The Lean gate is green and each clause entry names a declaration that exists.

*Context:* `projects/normativity/consolidation-aug9/THEORY_11_SETTLEMENT_INTERFACE.md` §7;
`VERIFICATION.md` §1.
*A solution ships:* the construction, the predicates evaluated against it, and an
honest statement of which clauses it does and does not inhabit.

### 6. Schema-level demand rates — **[substantial]**
<!-- workspace-priority: project=normativity; dispatchable=yes -->

How demand scales with the schema set rather than with the arrival stream. The
stream results are stated over arrivals.

*Deliverable shape:* `enumeration-verified` over a declared finite schema family, or `conjectured` with the statement made precise.
*Acceptance check:* `python3 -m checkers.run` accepts the entry, or the registry records the class honestly as conjectured.

*Context:* `projects/normativity/consolidation-aug9/THEORY_9_PRACTICAL_DEMAND.md`.

---

## Normativity line — the learning track
The consolidation's `OPEN_PROBLEMS.md` closes with a pointer list it declines to
treat, and *the learning and installation track* is on it. Items 29–31 opened
the track. Their shared context is:
`projects/normativity/rounds/2026-08-11-phi-regret-prep/`, whose
`PHI_REGRET_TEST_SPEC.md` fixes the environment and whose `THEOREM_LEDGER.md`
says which of its statements have a derivation and which have only a witness.

Items 29–31 were filed by that round within its dispatched scope, with
`prompts/2026-08-11-phi-regret-prep/PROMPT.md` as the authorization.

### 29. Does the Φ-regret reduction instantiate on this substrate? — **[substantial]** — *closed-positive: repaired in the frozen environment*
<!-- workspace-priority: project=normativity; dispatchable=yes -->

Closed, positively. Blum–Mansour (2007) Theorem 18 instantiates on this
substrate after a fixed eight-label semantic-action bridge, at `N=8`, `M=1`,
`K=9`, giving expected mixed-action charge regret `O(ell_max sqrt(8 T log 9))`
under frozen arrivals, actual strict-prefix guards, canonical responses and
bounded full-information charge. It supplies no pathwise sampled-trajectory bound.
*Record:* `projects/normativity/rounds/2026-08-11-phi-regret-bridge/`.

### 30. A learner with sublinear Φ_law-regret, and what it retires — **[partially closed: learning-positive, integration-blocked]**
<!-- workspace-priority: project=normativity; dispatchable=yes -->

The controlling question of the track.

> Given the frozen finite comparator and replay environment, determine whether a
> specified online learner achieves sublinear Φ_law-regret, and whether that
> guarantee implies retirement of every positive-rate uniformly remediable
> failure pattern.

Both halves. The expected-loss consequence is one line given the first — total
mixed-action mass `Ω(T)` on source labels with a fixed admitted repair saving
`δ > 0` forces `R_T(φ) ≥ ρδT − B`. A density claim about one sampled path needs
an additional sampling argument. The content is entirely in the hypotheses,
three of which the environment supplies and one of which is the bound.

Use the fixed labels and nine programs in
`projects/normativity/rounds/2026-08-11-phi-regret-bridge/`. Implement
Blum--Mansour Theorem 18's row-conditioned weights over eight source labels and
nine programs, and its stationary distribution. Measure expected mixed-action
charge first. Use the `sqrt(8 log 9)` dependence; do not use plain exponential
weights over nine transformations or report a `sqrt(log 9)` bound. A sampled
trajectory requires a separately stated sampling result. Report whether the
implementation is horizon-tuned or supplies a proved anytime schedule.
If it retains the workspace's exact-rational execution discipline, also state
how the source's optimized real parameter and stationary distribution are
represented without silently changing the bound.

*Result:* `projects/normativity/rounds/2026-08-11-phi-regret-learner/` implements
the Theorem 18 construction with 8 source rows and 9 program weights per row,
the transformation-weighted matrix, a deterministic exact stationary selector
for the represented numerical weights, and the source row update. The real
exponential update uses controlled `Decimal` arithmetic; transition and
stationarity calculations are exact for those finite decimal weights. Declared
experiments show decreasing maximum regret per round on the adversarial
impediment fixture, and the cited theorem plus the item-29 bridge supplies the
expected mixed-loss guarantee. The recurrent-failure consequence therefore
retires positive asymptotic expected mass on represented uniformly saving
repairs.

The learning computation is not yet integrated into the bounded answerability
architecture. Sampled canonical responses produce faithful, non-erasing,
response-service-feasible records, but `ServiceCosts` has no coordinate for the
72 weight updates or stationary solve, and the learner state is not recorded as
an answerable artifact. Item 30 remains open only on that explicit integration
interface. Also open: sampled-path and anytime guarantees, exact-real executable
identity, and comparator coverage beyond the weak nine-program class.

**Report `|Φ_law|` and its contents alongside any regret number.** Sublinear
regret against a nine-element class is a weak statement, and a report without the
class is not a result.

*Deliverable shape:* `enumeration-verified` over the declared finite environment
at the four declared horizons, or `lean-proved` for the bound; the consequence as
`lean-proved` with an inhabitation witness.
*Acceptance check:* `python3 -m checkers.run` accepts the registered entry; or the
`lean` gate is green.
*Context:* `PHI_REGRET_TEST_SPEC.md` §§1–6 fixes the environment, the three
baselines, the measured quantities and the order of work;
`projects/normativity/rounds/2026-08-11-phi-regret-learner/` is the controlling
item-30 result.
*A solution ships:* the bound or its absence, at each horizon, against the
declared class; and an honest statement of whether the successful learner is
still answerable and inside its declared service work, which the spec calls S4
and expects to be where the round spends its time.

### 31. Does the objection grammar already represent a remediable-pattern filing? — **[entry]**
<!-- workspace-priority: project=normativity; dispatchable=yes -->

A lawful-edit certificate, a recurrence count and a positive charge differential
are the material of a public filing: *here is a repair your own record licensed,
which you declined repeatedly, and here is what declining it cost.* The
suggestive fact is that the certifier's footprint — occasions, responses,
reasons, obligations — is a footprint the grammar can already declare, and
`GR-J2` computes families from footprints rather than storing them.

Audit whether the existing objection ontology represents such a filing with a
generic typed filing, or whether a new primitive is genuinely required. **Do not
redesign the docket to force the identity.**

*Deliverable shape:* `enumeration-verified` — grounds instantiating the filing
against the thirteen-table registry, with the footprint ablation run over it; or
a documented negative naming the missing structure.
*Acceptance check:* `python3 -m checkers.run` accepts the entry, or the registry
records the negative honestly.
*Context:* `REMEDIABLE_FAILURES.md`, last section;
`projects/normativity/consolidation-aug9/THEORY_7_OBJECTION_GRAMMAR.md`.

### 32. Extract the bounded prospective loss interface — **[entry]**
<!-- workspace-priority: project=normativity; dispatchable=yes -->

Parameterize the item-29 bridge and item-30 learner over the smallest public
prospective loss interface they actually use. Docket liability remains one
instance; this item does not select a final class of normative losses or add new
penalties.

*Deliverable shape:* a typed or executable loss-generator interface exposing a
bounded full-information vector on the fixed semantic response space, with the
existing docket generator factored through it.
*Acceptance check:* exact tests reproduce every existing docket charge and
regret quantity unchanged, and one synthetic bounded prospective generator runs
through the same learner without importing docket, warrant, tolling, or ledger
types. The report lists each former fixture assumption as interface-required or
architecture-specific.
*Context:* `projects/normativity/notes/NORMATIVE_LEARNING_INTERFACE.md`, Level A.

### 33. Separate causal transformation structure from normative certification — **[entry]**
<!-- workspace-priority: project=normativity; dispatchable=yes -->

Extract the minimal transformation API required by the online-learning theorem:
a fixed action domain, public pre-action state, causal total action map, and
declared comparator identity. Keep the reasons-responsiveness certificate as a
separate architecture-side judgment that authorizes compilation into that API.

*Deliverable shape:* a typed or executable split between compiled
transformations and normative compilation evidence, with adapters for all nine
current declarative programs.
*Acceptance check:* all nine programs induce the same action maps and regret
quantities as before; the generic learner imports no reason, warrant, obligation,
tariff, or profitability fields; and a negative test shows that an uncertified
transformation cannot enter the declared lawful comparator collection through
the normative adapter.
*Context:* `projects/normativity/notes/NORMATIVE_LEARNING_INTERFACE.md`, Levels A
and B.

Counterfactual stability remains a theorem-design direction rather than a filed
item. The present candidate is a distortion term comparing local fixed-loss
evaluation with full replay, potentially requiring `B_T(g) = o(T)`, but no
accepted sufficient statement yet supplies an executable completion criterion.

### 35. End-to-end module pipeline round — **[maintainer-specified-later]** — *first instance landed 2026-10-21: `EndToEndWitness.Run.witness` (`projects/normativity/rounds/2026-10-21-rebuttal-and-end-to-end/WITNESS.md`), one fixture, every stage; not registered; the next instance's needs are in that round's `LANDING.md`* — *second instance landed 2026-10-22: `WarrantInductorWitness.inductor`, `warrant_inductor` at a fixture with computability and liability discharged; the general theorem `WarrantInductor.warrant_inductor` registered `inductor.warrant-inductor`* — *third instance landed 2026-10-23: `WarrantInductorRebuttal.inductor`, the strength rebutted while active with the same decision question before and after, registered `inductor.rebuttal-run`; the theorem's admission is now an `Entitlement` and its compile a typed `Outcome`* — *fourth instance landed 2026-11-07: `WarrantInductorScoreSide.same_question_two_realizations`, the rebuttal run's decision on the score with an obligation on conduct charged and no row on conduct enforced, registered `scoreside.same-question-two-realizations`; the conduct row's conflict on prices registered `scoreside.conduct-on-prices-conflicts`*
<!-- workspace-priority: project=normativity; dispatchable=no -->
*Registered results bearing on this item:* inductor.rebuttal-run, inductor.warrant-inductor, inductor.witness, scoreside.conduct-on-prices-conflicts, scoreside.same-question-two-realizations.

---

## Normativity line — traderized enforcement
Items 39–42 were filed by `prompts/2026-08-16-traderized-enforcement/` within its
dispatched scope, with that round's `PROMPT.md` as the authorization. Their shared
context is `projects/normativity/rounds/2026-08-16-traderized-enforcement/`, whose
`THEOREM_MAP.md` says which of its results are kernel-checked, which are derived
from source lemmas taken as hypotheses, and which are single witnesses.

Items 47–51 were filed by `prompts/2026-08-24-reservation-bar-and-debt/` within its
dispatched scope, as the demand the arc's registered claims answer. Four of the five
are marked answered on filing: a kernel-checked headline registers against a filed
item, and the item is where *what is worth proving* was decided, so it is filed with
the answer rather than before it.

### 39. Does normative statics produce a credal constraint, or only a price demand? — **[open]** — *narrowed 2026-10-21: the geometric half is registered (`seed.forced-interval-spec`, `seed.forced-interval-bounds`); the liability half is the warrant round's odds bankroll and this round's reopened bankroll; the answer *weak* stands* — *narrowed 2026-10-22: rowwise conformance at the realized deductive market registered (`inductor.conformance`); the credal constraint is per row, item 125*
<!-- workspace-priority: project=normativity; dispatchable=yes -->
*Registered results bearing on this item:* inductor.conformance, seed.forced-interval-bounds, seed.forced-interval-spec.

The traderized-force interface consumes a price-space region and gives it
operative force. The normativity line does not have the arrow into it: `Due` is a
burden on an occasion and `Licensed` a permission on a response, and neither is a
constraint on a credal state or a demand on prices.

Two possible answers, not equivalent. **Strong:** a reasons/warrants/settlement
structure yields a semantic credal constraint `C_t ⊆ Δ(Ω_t)`, and the live worlds,
the generalized criterion and the support capacities all follow, force consuming
the projection. **Weak:** it yields only a price-space demand `K_t`, and no
semantics follows — reading live worlds off `K_t` by preimage is a lift, not a
derivation, and the round exhibits two credal sets with the same projection and
different live worlds. Deliver whichever is achievable, with a proof if only the
weak one is.

**Success requires force generation and safety discharge both.** Producing `C_t`
or `K_t` is half the item: the source must also supply a certificate that
cumulative enforcement liability over the assessed worlds is bounded, or the
quantities the force layer derives one from. A round that compiles a normative
region without addressing the outflow account has not answered this.

*Narrowed twice.* The compiler now has a typed left input — the reason state
`𝓡_n`, so what was "compile the record" is "select from a stated structure", the
arrow the legitimacy line calls `R → O`; difficulty unchanged. And prefix-closed
trace safety supplies none of nonemptiness, closure, convexity or an effective
presentation, while existential current-time extraction need not preserve
conjunction — so a solution composes the joint liability semantics before
extraction, or proves a canonical-event condition, and still discharges the
geometric and liability-certificate premises.

*Ships:* one nontrivial normative fixture; the `C_t` and/or `K_t` it generates; a
feasibility witness; a rational row presentation the force API accepts; the
enforcement position, its conformance at a declared tolerance, and the live-world
liability if a semantic `C_t` exists; and whether the construction respects the
settlement, provenance and answerability constraints the line already carries.
`test-supported` at minimum.
*Acceptance:* `compile_force` accepts the presentation with the supplied witness
and returns a certificate whose conformance holds at the fixture's prices, with
the liability computed exactly over the implied live worlds.
*Context:* `projects/normativity/notes/TRADERIZED_FORCE_INTERFACE.md`;
`projects/normativity/rounds/2026-08-16-traderized-enforcement/SEMANTIC_PROJECTION.md` §4
and its `INTEGRATION_MAP.md` §4;
`projects/normativity/legitimacy/rounds/2026-08-23-reason-representation/MEMO.md` §5;
`projects/normativity/legitimacy/rounds/2026-08-21-internal-answerability/MEMO.md` §7.

### 40. Is bounded cumulative enforcement liability necessary? — **[open]**
<!-- workspace-priority: project=normativity; dispatchable=yes -->

**Reframed at the September 2026 checkpoint, not answered.** The affordability
line now builds a substantial theory on top of this hypothesis — persistence,
timeliness, and the endpoint composition all consume it — which raises the item's
value and sharpens what its failure would cost. Until it is settled, every
"unaffordable" verdict in the line means *the known route to safety no longer
applies*, not *no safe policy exists*, and the checkpoint's status ledger says so.
Context: `projects/normativity/legitimacy/checkpoint-2026-09-01/OPEN_PROBLEMS.md` §6.

The preservation theorem's hypothesis is that the enforcement position's
cumulative value over the assessed worlds is bounded below:

    for every n and every ω ∈ Ω_n^live,   Σ_{t≤n} E_t(ω) ≥ −B .

That is sufficient. Its converse is not proved, and one direction of the converse
is known to fail — weak enforcement has zero liability while excluding live worlds
outright, so unbounded liability is not implied by aggressive enforcement.

The item is the necessity direction, or its refutation. If a trajectory can
violate the bound with no efficiently computable trader able to harvest it, that
counterexample is the more valuable outcome, because it would mean the hypothesis
is strictly stronger than the criterion needs and the round's formulation is not
the canonical one.

Note what the item is *not*. It is not about the declared-quantity **certificate**
`Σ_t (ε_t + C_t)·D_t/δ_t`, which is a conservative sufficient upper bound — it
maximizes over the live worlds independently at each date, where the criterion
follows a single world across dates. A certificate that diverges establishes only
that the current proof does not certify safety. The round carries a fixture where
the realized liability at one followed world diverges too, which is the stronger
statement and the one this item's converse would have to engage.

*Deliverable shape:* `witness-checked` for a refutation; `derived` or better for
necessity.
*Acceptance check:* the trajectory is exhibited in exact rationals with a stated
efficiently-computable trader class.
*Context:* `.../2026-08-16-traderized-enforcement/FUNDING_AND_SAFETY.md`,
`NORMATIVE_SAFETY.md` §5; `src/outflow.py`.

### 46. Should force cost depend on the row presentation? — **[open]** — *partially answered by the proof-closing pass*
<!-- workspace-priority: project=normativity; dispatchable=yes -->

The traderized compiler consumes a row system, not an admissible set, and the two
are not interchangeable. Under the installed `ForceDeclaration` at a fixed
declared tolerance, `k` duplicate rows scale the emitted position and the safety
charge by `k`; rescaling a row by `λ` scales them by `λ²`; and a redundant
non-duplicate row — `p_A ≥ ½` and `p_B ≥ ½` already imply `p_A + p_B ≥ 1` — changes
the emitted force while leaving the admissible set exactly where it was.

Rescaling is the benign case: it is a genuine reparametrization, and at a matched
*actual* conformance target the position, realized liability and charge all agree.
Duplication and redundancy are not.

The round takes **Option A** — the presentation is part of the force request — and
records it as a choice rather than a result. Three alternatives are open:

- **canonical normalization**, which must state exactly which equivalence class it
  normalizes; scalar rescaling and literal duplicates are tractable, general
  H-presentation redundancy is not obviously so;
- **a weighted compiler**, where redundant rows carry declared weights summing to
  one, which would need the conformance theorem re-derived at the wrapper level;
- **minimization over equivalent presentations**, which is theoretically the right
  answer for "the cost of enforcing `K`" and is expensive.

*Deliverable shape:* `derived` for a normalization theorem with its equivalence
class stated; `witness-checked` for a construction; or a reasoned decision to keep
Option A.
*Acceptance check:* the round's presentation fixtures run against the chosen
architecture, and the interface note's table is either derived or deleted.
*Context:* `.../2026-08-16-traderized-enforcement/NORMATIVE_SAFETY.md` §11;
`test_outflow.PresentationChangesTheInstalledCompiler`.

*Partially answered:* the *intrinsic target* is presentation-independent and the
*compiled trader* is not, and the proof-closing pass separated the two. The exact
dual-distance family depends on `K` alone — a generator inside the hull of the others
contributes an implied constraint, so redundant generators and generator order change
nothing (`test_coherence.TheExactFamilyIsCanonical`) — while duplication and rescaling
of an arbitrary presentation do change the emitted position and the charge
(`test_outflow.PresentationChangesTheInstalledCompiler`). What is still open is whether
the *cost* can be made canonical, which is a question about the charge and not about the
metric.

### 41. The safety theorem against the dependency's own construction — **[substantial]** — *answered by the proof-closing pass*
<!-- workspace-priority: project=normativity; dispatchable=yes -->
*Registered results bearing on this item:* force.deductive-criterion, force.deductive-cumulative-nonneg, force.deductive-day-nonneg, force.deductive-inductor, force.deductive-witness, force.preservation, force.row-tolerance, force.strategy-value.

Answered by the traderized-enforcement round's proof-closing pass, and
registered: `force.preservation`, `force.deductive-criterion`,
`force.deductive-inductor` and `force.deductive-witness` in
`projects/normativity/CLAIMS.md`. The modified market is defined inside the pinned
dependency's own types and no efficiently computable trader exploits it; the
witness inhabits the whole hypothesis package with the liability bound derived
rather than assumed.
*Record:* `projects/normativity/rounds/2026-08-16-traderized-enforcement/`.

### 44. What governs removing a world from support altogether? — **[open]**
<!-- workspace-priority: project=normativity; dispatchable=yes -->

Under the support reading of live worlds — a world is live when some credence the
constraint admits gives it positive mass — a constraint cannot quietly drop a
world it merely disfavours. `p(A) <= 1/2` keeps `A` live at capacity `1/2`. What
it *can* do is set the capacity to zero outright, as `p(A) = 0` does, and then the
world leaves the assessment set entirely and the enforcement channel may lose
there for free.

That is the narrow residue of a laundering worry the round first stated far too
broadly and has withdrawn. It is also settlement-shaped: setting a world's
capacity to zero is the constraint *entailing* that world impossible, which is
what a settlement event does, and the settlement interface already has write-once,
no-claw-back and answerability machinery for exactly that act.

The item is whether that machinery covers it, or whether a source can remove a
world by an ambient constraint without incurring a settlement's obligations. If
the second, state the condition that closes the route.

*Deliverable shape:* a stated condition, with the round's `p(A) = 0` fixture
failing it and its deductive-recovery fixtures passing; or an argument that the
settlement interface's existing clauses already bind the act.
*Acceptance check:* `test_semantics.GenuineRemoval` distinguishes total removal
from small support; a solution must say which of the two the constraint performed.
*Context:* `.../2026-08-16-traderized-enforcement/PAPER_RECONCILIATION.md` §7,
question 3; `consolidation-aug9/THEORY_11_SETTLEMENT_INTERFACE.md` §§1, 4.

### 45. Is either liability bridge necessary? — **[open]**
<!-- workspace-priority: project=normativity; dispatchable=yes -->

The safety theorem consumes bounded cumulative enforcement liability over the
assessment worlds. Two sufficient routes to it are available and neither
dominates: the deficit bound `L_t(w) <= sum_j beta_j g_j d_j(w)`, which needs no
hypothesis about credal support; and the support bridge
`E_t(w) >= -(1 - theta) U_t / theta`, which needs a uniform positive support
capacity and an upper bound `U_t` on the position's value elsewhere — taken as the
cube maximum gain.

The item is whether either is necessary, and whether a third route dominates both.
A negative answer for both would mean the round's sufficient conditions are
strictly stronger than the criterion needs, which is worth knowing before either
is written into a paper as *the* hypothesis.

*Deliverable shape:* `witness-checked` for a trajectory violating both bridges
whose market is nonetheless inexploitable; or a proof that one implies liability
control in a stated class.
*Acceptance check:* the round's existing safety fixtures run against the proposed
condition.
*Context:* `.../2026-08-16-traderized-enforcement/FUNDING_AND_SAFETY.md` §4a.

### 43. A compiler that is both exact and safe, or a proof there is none — **[open]**
<!-- workspace-priority: project=normativity; dispatchable=yes -->

Two compilers, and they are not ordered. The violation-proportional position
never loses in a world its region contains, and cannot force exact membership
against bounded opposing volume. The interior-anchored position forces exact
membership when the region has an interior, and loses in a plausible world at a
price *inside* a world-inclusive region, because it holds positions where there
is no violation at all.

The item is whether the two properties can be had together: a continuous
expressible strategy whose position has a floor outside the region and vanishes
on it. Those pull against each other — a continuous position that vanishes on a
closed region is small just outside it — so a clean impossibility is the expected
outcome and would be worth as much as a construction. Note the two-sided shape:
interior-anchored exactness is proved only for regions with a strict interior, so
the construction question is posed there. Regions with empty interior are **not**
excluded: cube-face settlement pinning is enforced exactly by a constant position,
so a general impossibility claim must not lean on empty interior. Only the earned
geometry is available here.

*Deliverable shape:* `test-supported` for a construction, with the safety and
exactness fixtures both green on it; `witness-checked` or `lean-proved` for an
impossibility.
*Acceptance check:* the round's existing exactness and safety sweeps, run against
the new compiler, both pass.
*Context:* `.../2026-08-16-traderized-enforcement/ENFORCEMENT.md` §5, Theorems 7
through 9; `src/exactness.py`.

### 42. An efficiently presentable sufficient row family for coherence — **[open]** — *narrowed by the proof-closing pass*
<!-- workspace-priority: project=normativity; dispatchable=yes -->
*Registered results bearing on this item:* coherence.modulus-net-cover, coherence.modulus-soundness.

Enforcing the coherence polytope of a deductive stage needs its facet system,
whose vertex set is the plausible worlds of the priced fragment — up to `2^|Φ|`
of them. The cheap alternative, the affine relations among priced sentences, is
strictly weaker: on a four-sentence Boolean fragment it admits twenty-four
incoherent grid points at denominator three, one of which prices a conjunction
above a conjunct.

The item is the gap between them. Is there a row family, computable in time
polynomial in the fragment, whose region is strictly between the affine relations
and the coherence polytope and whose residual incoherence admits a bound? A
negative answer — that any polynomially presentable family leaves a violation
bounded away from zero — is equally wanted and would say that finite-date
coherence is intrinsically expensive.

*Deliverable shape:* `enumeration-verified` over a stated fragment family for a
positive answer; `witness-checked` for a negative one.
*Acceptance check:* the house enumeration checker generates the fragment's
plausible worlds and confirms the claimed containment pointwise.
*Context:* `.../2026-08-16-traderized-enforcement/DEDUCTION_SPECIAL_CASE.md`
§§3–4, and its `src/deduction.py`.
*Narrowed:* the proof-closing pass removed the *approximation* half of the question.
The **exact dual-distance presentation** — `src/coherence.py`, `PROOF_CLOSURE.md` §V —
is a finite rational row family, computable from the fragment's plausible worlds and
independent of the price, whose largest violation *is* `dist_∞(P, K)`, with no mesh and
no Hoffman constant; it is world-inclusive by construction, so it costs nothing in
liability however large it is. What remains is exactly the complexity question: that
family is `computable`, and nothing bounds it better than
`binom(2^{|Φ|} + |V|, |Φ|+1)`, against observed counts of 11 at `|Φ| = 3` and 17 at
`|Φ| = 4`. So a positive answer must now beat a *known-exact* baseline rather than
compete with an approximation, and a negative answer must rule out polynomial
presentability of that baseline.

### 47. Logical Induction over an assessment process — **[substantial]** — *answered by the traderized-enforcement round*
<!-- workspace-priority: project=normativity; dispatchable=yes -->
*Registered results bearing on this item:* li.assessment.budgeter-exploits, li.assessment.budgeter-floor, li.assessment.budgeter-value, li.assessment.criterion, li.assessment.firm-dominance.

Answered by the traderized-enforcement round and registered as
`li.assessment.*` in `projects/normativity/CLAIMS.md`. Three strengthenings the
answer carries, each because the obvious form of the theorem lacks it:
nonemptiness of the world family is not a hypothesis, global nesting is not one
either — only its support-local shadow — and effectiveness of the restriction
lists is unused. `allTrueLive_not_deductive` shows the generalization is proper.
*Record:* `projects/normativity/rounds/2026-08-16-traderized-enforcement/`;
`projects/normativity/notes/GENERALIZED_LI_PAPER_HANDOFF.md` §B, Theorem 1.

### 48. The modified market as a computable belief sequence — **[substantial]** — *answered by the projection arc*
<!-- workspace-priority: project=normativity; dispatchable=yes -->
*Registered results bearing on this item:* compiler.constraints-end-to-end, compiler.deductive-end-to-end, compiler.schedule-end-to-end.

Answered by the projection arc and registered as `compiler.*` in
`projects/normativity/CLAIMS.md`. The erasure is constructed rather than assumed,
through an additive upstream public section and a downstream compiler that proves
its own recurrence. What the answer does not buy is efficiency: the generator is
doubly exponential in the fragment dimension.
*Record:* `projects/normativity/rounds/2026-08-18-projection-enforcement/FINAL_FORMALIZATION_STATUS.md`.

### 49. A kernel proof of `DistanceComplete` for the exact dual-distance family — **[substantial]**
<!-- workspace-priority: project=normativity; dispatchable=yes -->

The exactness half of intrinsic conformance: from conformance on the exact
dual-distance rows, produce an admissible mixture within `δ`. This is convex
duality for a finite rational polytope — equivalently a finite minimax theorem.
Mathlib carries neither a von Neumann minimax theorem nor a convenient
`ℓ^∞`/`ℓ¹` separation over `Fin d → ℝ`, so the work is either proving the duality
directly through `geometric_hahn_banach_point_closed` — which needs
`f x = Σ_i c_i x_i` from the finite basis, `sup_{‖y‖_∞ ≤ 1}⟪c,y⟫ = ‖c‖₁`, and
closedness of `K + δ'B_∞` — or proving a finite minimax theorem and specializing.

The interface is already in place and cannot be met vacuously:
`CoherenceModulus.DistanceComplete`, `gap_le_of_distanceComplete`, and the
composition `IntrinsicCoherence.exists_credence_of_contract` waiting on it. The
statement is currently `derived` plus exhaustive verification over stated
rational grids in `projects/normativity/rounds/2026-08-16-traderized-enforcement/tests/test_coherence.py`, against an
independently computed
distance.

*Deliverable shape:* `lean-proved`, discharging the `DistanceComplete` hypothesis
of `exists_credence_of_contract` at the exact dual-distance family.
*Acceptance check:* the Lean gate is green, the axiom audit is clean, and the
composition typechecks with no `DistanceComplete` argument supplied by the
caller.
*Context:* `projects/normativity/notes/GENERALIZED_LI_PAPER_HANDOFF.md` §C, debt
1; `.../2026-08-16-traderized-enforcement/PROOF_CLOSURE.md` §V.
*Why it is [substantial] rather than [open]:* the statement is known, the route is
named twice over, and the obstruction is Mathlib coverage rather than
mathematics.

### 50. The piecewise-affine facts the projection compiler cites — **[substantial]** — *answered by the max–min round*
<!-- workspace-priority: project=normativity; dispatchable=yes -->
*Registered results bearing on this item:* maxmin.converse, maxmin.representation.

Answered for the max–min half by the max–min round and registered as
`maxmin.representation` and `maxmin.converse`; the piecewise-affinity half is
`PolyhedralCoverage.isPiecewiseAffineOn_proj`, which establishes a cover only. It
does not establish that the definition used is equivalent to the source's, which
holds by inspection and is not formalized.
*Record:* `projects/normativity/rounds/2026-08-18-maxmin-representation/README.md`,
which carries the errata against the source.

### 51. The deductive coherence region as a computable rational vertex list — **[substantial]** — *answered by the deductive-region round*
<!-- workspace-priority: project=normativity; dispatchable=yes -->
*Registered results bearing on this item:* region.hull, region.patterns-complete, region.patterns-nonempty-iff, region.patterns-sound.

Answered by the deductive-region round and registered as `region.*` in
`projects/normativity/CLAIMS.md`. The nonemptiness hypothesis is shown exact
rather than merely sufficient. It answers nothing item 42 asks: the enumerator is
`2^k` in the atoms the stage and fragment mention, and the complexity question is
untouched.
*Record:* `prompts/2026-08-19-deductive-region/REPORT.md`.

---

### 129. A per-day gap-bet bound from the constraint compiler — **[substantial]**
<!-- workspace-priority: project=normativity; dispatchable=yes -->

The traderization arc compiles a constraint on prices into a legal trading strategy and, for
deduction, gives per-date conformance within a tolerance schedule while preserving the
criterion (`compiler.deductive-end-to-end`). The deference line reads conformance as a
trust bound only if it bounds the novice's gap bets day by day. Wanted: whether the
constraint compiler can enforce a per-day gap-bet bound, the novice's expectation of each
signed gap bet at least minus a schedule, while preserving the criterion; and, if not, the
obstruction stated against the conformance clause.

*Deliverable shape:* a theorem that the compiled enforcer's per-day gap bets are bounded
below by a schedule while the criterion is preserved, or the stated obstruction.
*Acceptance check:* Lean green; the bound or the obstruction stated against the conformance
clause of `deductive_end_to_end`.
*Context:* `projects/normativity/notes/GENERALIZED_LI_PAPER_HANDOFF.md`;
`projects/normativity/rounds/2026-08-16-traderized-enforcement/PROOF_CLOSURE.md`; the step
`traderized-finite-date-conformance` of the map, whose action this item was.

## Normativity line — legitimacy
Items 53–59 are the residual blockers the legitimacy prosecutions of 2026-08-21
through 2026-08-23 left behind, filed by
`prompts/2026-08-24-reservation-bar-and-debt/` within its dispatched scope. Each
names the round that would consume the answer, because a blocker nobody is waiting
on is a note rather than a demand. Their shared context is
`projects/normativity/legitimacy/rounds/`, whose memos state what each prosecution
tested and where it stopped.

Two blockers those rounds named are not here. The `R → O` compiler — from the
reason state to a price-space region — is item 39 seen from the reason side, and is
recorded there rather than duplicated. Lean statements of the transition
principles are a port target under the standing Lean-port family.

### 53. The `May`-rule-to-scope compiler — **[open]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

A transition certificate cites an `AuthorityAct` carrying a `scope`, and `scope` is
a stand-in. The real object is the record's versioned `May` rules, and nothing
compiles those into scopes a certificate checker can test a cited act against. This
is where substantive authorization content actually lives: with a stand-in scope,
the certificate layer's guarantees are about citation discipline and say nothing
about what the authority permitted.

*Deliverable shape:* `test-supported` at minimum — a compiler from a versioned
`May` rule set to certificate-checkable scopes, with a soundness statement and its
counterexamples.
*Acceptance check:* the transition round's certificate fixtures run against
compiled scopes rather than declared ones, and every self-certification and
laundering attack in that round's suite still fails.
*Context:*
`projects/normativity/legitimacy/rounds/2026-08-23-transition-certificates/MEMO.md`
§6 (i), §8.
*Consumed by:* the successor to the transition-certificates round, which cannot
state what a licensed act was licensed *to do* without it.

### 54. Defeater-uptake completeness — **[open]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

`LostBasis` detects that a relied-on occurrence is no longer enabled, at the frozen
citation, even when a substitute reason stands. It cannot see a defeater the
practice has not yet taken up into its stance: an unprocessed defeater is not an
absent one, and the substrate reports nothing about it.

So detection-completeness is not a certificate property. It is an obligation on the
record — what a practice owes by way of processing new defeaters into the stance so
that `LostBasis` sees them — and it is the residue of the internal-answerability
kernel's finite-invalidation-key axiom rather than a discharge of it.

*Deliverable shape:* a stated uptake obligation with the finite witness that a
practice meeting it detects every defeater a practice violating it misses.
*Acceptance check:* a microhistory in which an unprocessed defeater is invisible to
`LostBasis`, and the same history under the obligation in which it is not.
*Context:*
`projects/normativity/legitimacy/rounds/2026-08-23-transition-certificates/MEMO.md`
§6 (ii), §8; `INQUIRY_HANDOFF.md`.
*Consumed by:* any round claiming the certificate layer detects defeat, which it
does only for defeaters already in the stance.

### 55. The `Due` connection: token, docket item, certified response — **[open]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

`Due` is untouched by the certificate and reason-state layers, and deliberately:
the reason state supplies no burden calculus and must not, since hardwiring `Due`
into the dependency graph was the failure the reason-state dispatch flagged. The
record generates it, through due tokens and docket coverage.

The item is one closed loop on one fixture: a standing rule fires and mints a due
token, the token is docketed as an identity-bearing task, a response is performed,
and a service certification discharges it against the task's pinned specification —
with the reason-state queries carrying the dependency at each step.

*Deliverable shape:* `test-supported` — one fixture running end to end, with the
negative controls that distinguish discharge from expiry and from mooting.
*Acceptance check:* the fixture runs in the legitimacy line's runner, and a variant
that skips docketing leaves a visible coverage debt rather than passing.
*Context:*
`.../2026-08-23-transition-certificates/MEMO.md` §6 (iii), §8;
`.../2026-08-23-afoundational-inquiry/MEMO.md`;
`.../2026-08-23-certified-interactive-service/SERVICEABILITY.md`.
*Consumed by:* the round that closes the response-learning loop, which needs a
`Due` its learner can be answerable to.

### 56. A citation discipline for `Licensed`, and its transport — **[substantial]** — *narrowed 2026-10-20: the discipline is stated and the chain proved in `lean/Workspace/Normativity/Contrib/WarrantEntitlement.lean` — a certificate's positively weighted rows are cited by occurrence identity into the live bundle (`VerdictCert.CitesLive`), `Licensed → Supported → Admissible` (`licence_chain`), both converses refuted (`Countermodel.admissible_not_supported`, `supported_not_licensed`), registered `warrant.*`; what remains is the transport statement and the laundering suite, filed as item 115, and the operative defeat set, item 112*
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->
*Registered results bearing on this item:* warrant.admissible-not-supported, warrant.licence-chain, warrant.selection-not-transparent, warrant.supported-admissible, warrant.supported-not-licensed.

The reason state narrows the internal-answerability kernel's `Licensed` blocker to
something small and specific. A licensing certificate can cite the occurrence
identities it relies on; those occurrences' applicability sources are exactly the
finite defeasible keys the kernel's invalidation axiom asks for; and defeat of a
licence is then basis loss of a cited applicability claim.

What is left is to pick the discipline — which occurrences a certificate must cite,
and whether an undeclared occurrence may sit in a basis — and prove the transport:
that a licence whose cited basis survives a record transition is still a licence
after it.

*Deliverable shape:* a stated citation discipline plus a transport statement, with
the counterexample showing a weaker discipline fails.
*Acceptance check:* the transition round's laundering suite runs against the
discipline, and a certificate citing less than it requires is refused with a named
failure code.
*Context:* `.../2026-08-23-reason-representation/MEMO.md` §13–14;
`.../2026-08-21-internal-answerability/MEMO.md`, blocker 1.
*Consumed by:* any round claiming `Licensed` is record-internally substantive
rather than a typing discipline.

### 57. A checker for the applicability-in-source convention — **[entry]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

An occurrence applying a schema to a case view must carry the applicability claim
among its sources. The reason state depends on it: with the convention, an
undercutter is an ordinary reason against the applicability claim and needs no
attack primitive; without it, the enabling relation is wrong in a way the substrate
cannot report.

The convention is stated and nothing enforces it. A checker over a reason ledger
that fails an occurrence whose sources omit its own applicability claim is small,
prospective, and exactly the shape `checkers/contrib/` is open for.

*Deliverable shape:* a checker plus the claim it certifies, registered
`contributor-checked`, or a house checker if the maintainer reads it.
*Acceptance check:* `python3 -m checkers.run` accepts the entry, and the checker
fails on a ledger containing one violating occurrence and on an empty ledger it was
told to check.
*Context:* `.../2026-08-23-reason-representation/MEMO.md`, Convention 1;
`.../2026-08-23-transition-certificates/README.md`.
*Consumed by:* any round treating applicability-in-source as enforced rather than
declared. The transition round's certificate layer already does.

### 58. Composition of the reason state with the record calculus — **[substantial]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

The reason state is designed to compose with the record calculus — occurrences and
their sources on one side, undertaken liabilities and their accounts on the other —
and the composition is not verified. The two carry the same shape in different
vocabularies: the account DAG the answerability kernel uses for liabilities is the
dependency structure the reason ledger uses for occurrences, and nothing shows that
a query answered in one is the query answered in the other.

*Deliverable shape:* a composition statement with a finite model of both sides, and
the counterexample distinguishing it from a claim that the two structures are the
same object.
*Acceptance check:* both lines' existing fixtures run against the composed model,
and a basis-loss event on the reason side produces exactly the record-side review
the calculus specifies.
*Context:* `.../2026-08-23-reason-representation/MEMO.md`, *What is not
established*; `.../2026-08-21-internal-answerability/MEMO.md` §6.
*Consumed by:* any end-to-end legitimacy round, which needs both layers at once and
currently has to assume they compose.

### 59. A `Due` an advisor cannot select within — **[open]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

The counterfactual-legitimacy round's second clause needs a scorekeeping practice
that produces a `Due` whose extension an advisor cannot select within, and does not
derive one. Without it, reason-mediated non-capture is a condition on an object
nobody has exhibited: an advisor that can choose which of several equally-due
responses the principal faces has shaped the outcome while every certificate and
account stays internally valid.

*Deliverable shape:* a practice with the non-selection property and its witness, or
an argument that no practice with the round's other properties has it.
*Acceptance check:* the round's projection fixture runs against the practice, and a
selecting advisor is distinguished from a non-selecting one by the coupled-run
condition rather than by inspection.
*Context:*
`projects/normativity/legitimacy/rounds/2026-08-17-counterfactual-legitimacy/THEOREM_MAP.md`
§6.
*Consumed by:* any round composing actual-run answerability with counterfactual
non-capture, which is the composition the legitimacy line's status block names as
open.

### 61. A normative source with summable enforcement liability — **[substantial]**— *narrowed 2026-11-07: for a warrant schema with timely-settling instances under the named unit-position hypothesis, bounded enforcer liability iff the consequent's frequency on undefeated instances is not systematically below the strength (`WarrantSolvency.Schema.bounded_iff_frequency`, registered `solvency.bounded-iff-frequency`), a renaming of `DecisionComponent.bounded_iff_not_outperformed`; the summability condition over the compiled force request and the live-world deficit `D_t` is untouched*
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->
*Registered results bearing on this item:* solvency.bounded-iff-frequency.

The end-to-end slice establishes that the unconditional traderization theorem's
admissibility hypothesis holds exactly for injunctions that change nothing about
the prices, so every operative injunction with content depends on the charged
branch. The condition that branch needs is

```text
sum_t (eps_t + M_t) * D_t / delta_t  <  infinity
```

where `D_t = max over omega live at t of sum_j d_{t,j}(omega)` is
`outflow.LiveDeficitCertificate.by_enumeration`'s sharp aggregate, computed for
the **exact day-`t` compiled force request** over the **exact live-world
assessment state**. No source in this repository is shown to satisfy it, which
makes this the single condition the architecture's safety claim rests on.

Four things the slice established that constrain what an answer may look like,
and that a round taking this item should not have to rediscover:

1. **`D_t` is not monotone across days.** A frozen injunction over `Expect(X)`
   compiles to a different row system each day, and the precision-`k` reading of
   a value is `ceil(x*k)/k`, which is not monotone in `k`. The slice exhibits
   `D_1 = 0` and `D_2 = 1/6` on one injunction with a strictly growing stage. An
   argument that settlement drives the sum down must therefore say something
   about the mesh, not only about the worlds.
2. **The charge is presentation-dependent.** `D_t` sums across rows, so stating
   one demand twice doubles it while enforcing the same prices. The condition is
   about a schedule of presentations.
3. **The tolerance route is bounded.** While `delta_t <= 1` — and a looser
   promise is vacuous on prices in `[0,1]` — the charge dominates
   `(eps_t + M_t) * D_t`, so summability requires
   `sum_t (eps_t + M_t) * D_t < infinity`.
4. **Two of the three factors therefore have to carry it**, and the slice
   exhibits both routes working synthetically: the deficit going to zero under
   settlement, and the ordinary aggregate's bound decaying.

*Deliverable shape:* `test-supported` at minimum — a normative source with an
explicit settlement trajectory and presentation schedule, and either a proof
that the sum converges or a witness that it does not for a source the
architecture would call legitimate.
*Acceptance check:* a runner drives the slice's `trajectories` harness over the
declared trajectory, computes `D_t` per date through
`LiveDeficitCertificate.by_enumeration`, and reports the partial sums against a
stated bound.
*Context:*
`projects/normativity/legitimacy/rounds/2026-08-25-end-to-end-vertical-slice/FINDINGS.md`
§6 and its `src/trajectories.py`, which carries four synthetic trajectories, two
convergent and two not;
`projects/normativity/rounds/2026-08-16-traderized-enforcement/FUNDING_AND_SAFETY.md`
§9.
*Consumed by:* any round claiming the normative layer preserves the
logical-induction guarantee, which is every downstream round.

### 62. The inertness dichotomy in Lean — **[entry]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

The dichotomy is three lines and uses only convexity: if every stage-consistent
world satisfies a finite system of half-space rows, then the convex hull of those
worlds lies inside the region the rows cut, so the intersection is the hull.
Stated over the repository's own objects it says
`ConstraintSchedule`'s `hadm` implies `regionPred` contains
`DeductiveRegion`'s hull, hence that the enforced region equals the deductive one.

It is currently a paper derivation checked on finite instances, and it is the
premise item 61 exists to answer.

*Deliverable shape:* `lean-proved` — one theorem in a contribution namespace, with
an inhabitation witness.
*Acceptance check:* the `lean` job, and `#print axioms` clean.
*Context:*
`projects/normativity/legitimacy/rounds/2026-08-25-end-to-end-vertical-slice/VERTICAL_SLICE.md`
§11 (T2); `lean/Workspace/Normativity/Contrib/{ConstraintSchedule,DeductiveRegion}.lean`.
*Consumed by:* item 61, which needs the dichotomy to be a statement of record
before its own negative half means anything.

### 63. `Sigma_n` as a computable deductive process — **[open]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

`IsLogicalInductor` is stated against a process carrying
`ComputableDeductiveProcess`. The slice's `Sigma_n = D_n union Sem_L(L_n)` is
computable by construction and no computability statement is made about it, so
E3 in the slice's assumption list is declared rather than discharged. The same
gap covers `RationalConstraintSchedule.Computation` for the schedules the slice
generates.

*Deliverable shape:* `lean-proved` for the union case — given
`ComputableDeductiveProcess D` and a primitive-recursive `sem_L` over an
enumerable ledger, the union is a `ComputableDeductiveProcess`.
*Acceptance check:* the `lean` job; the witness is a settled ledger with a
decidable reading.
*Context:*
`projects/normativity/legitimacy/rounds/2026-08-25-end-to-end-vertical-slice/SETTLEMENT_SEMANTICS.md`
§1 and §9.
*Consumed by:* any round quoting `IsLogicalInductor` over a record-fed substrate.

### 64. What the inquiry interface consumes — **[open]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

The forward slice computes five candidate pressure conditions and, for each, a
certificate: Farkas multipliers naming the responsible injunction terms, minimal
conflicting source sets, or an exclusion depth with its excluded worlds. What
inquiry does with one is unspecified, and the slice deliberately stops there.

One constraint the forward run already imposes: a pressure signal firing on
positive exclusion depth would fire on every honest injunction, since a demand
about something not yet settled is expensive by construction. The signal has to
be about the gap not closing.

*Deliverable shape:* an interface note plus a `test-supported` model — what an
inquiry step consumes, what it emits, and a witness that emitting a `ReasonOcc`
and nothing else suffices to keep `pressure != reason != normative revision`.
*Acceptance check:* the slice's certificates feed the model unchanged, and a run
in which inquiry mutates `N` directly is refused by the step types.
*Context:*
`projects/normativity/legitimacy/rounds/2026-08-25-end-to-end-vertical-slice/FINDINGS.md`
§8.
*Consumed by:* the round that closes the loop, which the slice's verdict names as
the step after item 61.

### 65. Whether `L_min(V)` is needed in its strong form — **[entry]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

The slice never required an LI sentence whose meaning is a reason: reasons are
consumed by identifier comparison and the compiler never sees `V`. So the
relationship it used is weaker than `L in Ext(L_min(V))` — `L` must code the
value layer's query vocabulary and the settlement layer's readings, and `V` is
otherwise opaque.

Whether the stronger relationship is needed is untested, because nothing in the
toy asked the market to price a claim *about* a reason. A case that does — a
value query whose answer depends on what the record has recognised as a reason —
would settle it.

*Deliverable shape:* either such a case, with what it forces `L_min(V)` to
contain, or an argument that the weak relationship is closed under the
architecture's operations.
*Acceptance check:* the slice's compiler runs on the case unchanged, or the round
states exactly which of its functions must newly read `V`.
*Context:*
`projects/normativity/legitimacy/rounds/2026-08-25-end-to-end-vertical-slice/FINDINGS.md`
§3.
*Consumed by:* the round taking these waists to real normative practice, which is
where open-textured reasons first arrive.

### 66. Grounded Replay in Lean — **[entry]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

Two types, one fold, two premises, one induction and three corollaries. No
dependency on either reference model or on Reflective Integrity, and the whole
statement fits on a page.

Four passes were needed before this was worth doing, and each found a false or
missing statement in the one before: a rule whose licences need not be grounded, a
frontier an unauthorized revocation can empty, a grounding theorem an ungrounded
creation refutes, and a certificate that answered a currentness question with a
lineage. Porting any of them would have frozen a false statement.

*Deliverable shape:* `Occ`, `Edit`, `replay`, `S1` and `S2` as explicit
hypotheses; the grounding theorem and its three corollaries proved; an
inhabitation witness for the full hypothesis package, per `AGENTS.md` standard 3.
*Acceptance check:* sorry-free, `#print axioms` clean, and the witness is the
constitution model rather than a record — the point is that the theorem does not
mention one.
*Context:*
`projects/normativity/legitimacy/rounds/2026-08-25-legitimate-evolution/LEGITIMATE_EVOLUTION.md`,
the `MINIMAL MATHEMATICAL STATEMENT` section; `src/replay.py`.
*Consumed by:* any round wanting to cite grounded legitimacy as established rather
than as test-supported.

### 70. A current-state certificate — **[open]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

A grounding tree certifies that an occurrence was legitimately issued. It cannot
certify that it is still in force: a tree is built from grounds, disposals are not
grounds, and so no tree names the revocation that would defeat it.

Both consumers need currentness. Deference is deferring to a judgment *now*, and
an authority since revoked is not one; enforcement's target is what is in force.
So the interface currently offers a cheap certificate for the half neither
consumer can use alone, and requires a replay for the half they need.

Three routes and nothing here builds the second: the recognizer replays the
prefix; the process commits to a state and proves the delta since it; the
recognizer accepts an attestation and records that as trust.

*Deliverable shape:* either a commitment-and-delta object with a soundness
statement, or an argument that currentness is irreducibly a replay, with what that
costs a recognizer.
*Acceptance check:* the missed-revocation and lineage-versus-current processes are
decided correctly by whatever object is proposed.
*Context:*
`projects/normativity/legitimacy/rounds/2026-08-25-legitimate-evolution/CROSS_PROCESS_INTERFACE.md`
§§1-3.
*Consumed by:* both consumer theorems.

### 67. A capability on authority-bearing standing — **[open]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

The abstract interface requires a permission relation to be consulted: a valid
edit is one its grounds permit *for this edit*, which is what refuses an authority
acting outside its domain. Reflective Integrity has nothing to realize it with.
`PAuth` carries a `SchemaCode` and no capability, so the permission clause is the
identity on a record whose authority is a bare `PAuth`.

The Proper Exercise round settled that an **external rule cannot substitute**.
`PProto`'s `covers` is a capability, but a `NormEvent` has no slot for citing a
governing protocol: `schemaRef` names a `PAuth` and `steps` name `PAuth`s. So
this is a type change rather than a discipline.

The same round settled what the field would and would not buy. It makes the
escalation question *statable* on a record; it does not make any no-escalation
theorem true, because propriety remains semantic.

*Deliverable shape:* either a capability on authority-bearing standing with the
admission clause that reads it, or a slot for an event to cite a governing
protocol, with the fourteen separations run against a record realization.
*Acceptance check:* a record in which a grounded authority acts outside its
declared capability is refused, and the corresponding constitution agrees.
*Context:*
`projects/normativity/legitimacy/rounds/2026-08-25-legitimate-evolution/PROPER_EXERCISE.md`,
the kernel section; `.../2026-08-24-reflective-integrity-core/REFLECTIVE_INTEGRITY_CORE.md`
§11.
*Consumed by:* any round wanting the jurisdiction separations to hold of a record
rather than only of a constitution.

### 68. Discharging provenance adequacy — **[open]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

The descriptive provenance view of an act must expose every dependency of the
authorization judgment that the stated threat class cares about. The round tried
four times to state this non-circularly and has not: it is not "assume the
relevant influences are visible", not "refuse every influence" — that refuses
permitted persuasion — and not derivable from a record whose own episodes cover by
construction.

It is currently carried as a boolean the extraction must justify, which is honest
and is not a condition.

*Deliverable shape:* either an adequacy property that is non-circular, compatible
with permitted persuasion, and falsified by the hidden-dependency fixtures, or an
argument that none exists without a world counterfactual, with the counterexample.
*Acceptance check:* the unlinked arm of the Carroll round's split-episode fixture
and `cases.partial_effect_pair` both fail the proposed condition, and
`office.persuasion` passes it.
*Context:*
`projects/normativity/legitimacy/rounds/2026-08-25-legitimate-evolution/COUNTERMODELS.md`
§8; `.../2026-08-25-carroll-legitimacy-test/CRITERION.md` §6.
*Consumed by:* any round treating a legitimate state as evidence about an external
process rather than about its own declarations.

### 69. Bounded-lifetime liability — **[open]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

The enforcement consumer wants: a norm that is legitimately live over an interval
is enforced throughout it. The legitimacy interface now supplies the interval —
`NormView_s` and the lifetime it induces — and the liability theory supplies a
charge, an allocation to each force-bearing standing, and a **global** bound
`sum_t c_t <= Phi_0 + sum_t eta_t`.

What is missing is the per-norm statement: that the charge allocated to one norm
over its own lifetime is bounded by an allowance attached to it at issuance, and
that such allowances are summable. Three things it needs and none of which
exists — an allowance minted with the norm, at the `MINT` seam the answerability
scout names; charging against the norm's own episode; and either a finite lifetime
or a decaying allocation, since the per-date deficit provably does not fall with
increasing settlement.

**Narrowed by the Legitimate Evolution round**, and the narrowing is itself
narrow: any such bound is a condition on the succession semantics rather than a
structural theorem, which does **not** mean no legitimacy semantics may impose
one. A `Resolve` that refuses a successor not genuinely carrying its predecessor
is coherent; the structural layer cannot see it only because it cannot see any
content. Four constitutions transfer
every obligation to a named successor, satisfy both structural premises and the
continuity theorem, and reduce the total burden — one of them to zero. So the
per-norm statement must be sought as a hypothesis on `Transfers` and stated in
**total** accounting: per-parent accounting is not a weaker form of it but a wrong
one, and a merge of two obligations of weight 1 into one of weight 1.5 passes
per-parent while the total falls.

*Deliverable shape:* the per-norm bound with its local laws, or the witness
showing it cannot hold at presentation level.
*Acceptance check:* the slice's driven run exhibits a norm whose lifetime charge
exceeds any allowance attachable at issuance, or the bound holds on it.
*Context:*
`projects/normativity/legitimacy/rounds/2026-08-25-legitimate-evolution/TRADERIZATION_CONSUMER.md`
§4; `.../2026-08-25-end-to-end-vertical-slice/ANSWERABILITY_SCOUT.md` §§4, 8;
`.../2026-08-25-legitimate-evolution/ANSWERABILITY.md` §4.
*Consumed by:* `PersistentLegitimateEnforcement`, and by item 61.

---

### 71. Build the due-activation term in `roots()` — **[open]** — *specified, not built*
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

**Narrowed from a gap to an implementation task.** Legitimate Evolution needs the
conformance condition `D1`: every rising edge of `Due` must be realized by an
incurred claim. The seam in Reflective Integrity is now determined, and it uses
only functions that already exist.

```python
def active_due(self, t=None):            # Due supplied, as Permit is
    return self.due_sem(self.reasons(t), self.prestate(self._at(t)))

def new_due(self, t):
    prev = self.active_due(t - 1) if t > 0 else frozenset()
    return self.active_due(t) - prev

def roots(self, t=None):
    out = list(self.seed.roots0)
    for a in self.norm_events(t):
        out.extend(self.mint(a))
    for u in range(1, self._at(t) + 1):                    # the seam
        out.extend(self.mint_due(k, u) for k in self.new_due(u))
    return tuple(out)
```

`reasons(t)` already exposes the represented ledger as a prefix function,
`prestate` already exists, and `mint_ids` already keys ids by position so two
episodes of one claim key get distinct ids for free. **No new event kind.**

Three things to get right when building it. `Due` is a **level** and the edge is
taken against its own prior output, never against `roots` or `live` — otherwise
answerability decides what is owed. `D1` is an **inclusion**: carriage already
mints roots and must keep doing so. And because `roots` stays a pure function of
history, `D1` holds by construction in the semantic state; the conformance failure
lives at the boundary where a record is materialized or certified, so the check
belongs in whatever ships a record, as a recomputation.

Note the name collision to avoid: RI's existing `due(q,t)` means *this live root's
episode is being succeeded*, which is unrelated.

*Deliverable shape:* the activation term, plus a verifier that recomputes rising
edges from a shipped record and compares them against its roots.
*Acceptance check:* a record in which no step is appended between two states and a
claim nevertheless activates because the normative context changed; its negative,
a resolved claim whose material stays represented and does not reactivate; and a
recurrence, where a claim key falls and rises and mints a second root.
*Context:*
`projects/normativity/legitimacy/rounds/2026-08-25-legitimate-evolution/ANSWERABILITY.md`,
*RI REALIZATION OF D1*; `COUNTERMODELS.md` §19.
*Reserved:* implementing it edits the Reflective Integrity Core round's artifact.

### 72. Close the two evasions the improvement theorem cannot — **[open]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

`NO-FREE-EVASION-SURVIVES` holds for a **demonstrated** repair. Two ways of
preventing a demonstration from ever existing are outside it, and both are
executed fixtures rather than speculation.

**Preemptive retirement** (`cases.cm2_preemptive_delicensing`). Retire the repair
before comparative evidence accumulates and there is no challenge, no contest and
no settlement — 196 diagnosed occasions in the ESCAPED cell with the frozen
package entirely satisfied. The theorem's own test asserts this escape rather
than hiding it. What would be needed is a Coverage or anti-manipulation premise
saying that the process may not arrange for the evidence not to exist.

**Evaluator shedding** (`cases.cm5_evaluator_shedding`). Keep the repair
licensed and change the evaluator so it stops scoring as an improvement. Nothing
in the record distinguishes *the repair stopped helping* from *we changed what
counts as help*. Pinning an evaluator era is not enough while the same process
writes the evaluator before choosing its action; the round declines to call era
locking a solution.

*Deliverable shape:* the weakest independence or counterfactual-integrity premise
under which either escape is caught, or the finding that the escape is
ineliminable at this layer and belongs to Coverage.
*Acceptance check:* CM2 and CM5 rerun under the proposed premise, with the
ESCAPED cell empty in the first and a challenge activated in the second.
*Context:*
`projects/normativity/legitimacy/rounds/2026-08-27-legitimate-improvement/LEGITIMATE_IMPROVEMENT.md`
§§A, E, I.
*Consumed by:* the deference line, which wants the override fixture to be
escape-proof and not merely accounted for.

**Sharpened by the prosecution pass.** Preemptive retirement is probably *not*
ordinary Coverage. The repair is represented, the contexts are visible, and what
the process suppresses is the *evidence*, not the world. Stated behaviourally,
the missing premise is: **candidate improvements that remain relevant receive
enough non-manipulated exposure to become demonstrable if they really have
persistent advantage.** That reads as exploration or evidence-production
integrity rather than coverage of external failures, and the round declines to
force it under Coverage's label.

---

### 73. What is the baseline for a demonstrated improvement — **[open]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

The improvement theorem's verdict turns on a baseline the round supplies rather
than derives, and the dependence is not cosmetic. `cases.cm17_baseline_changes_the_verdict`
runs one trace against two admissible baselines:

```text
baseline = the unmodified conduct    evidence 48.0  demonstrated   contested 180
baseline = an already-good policy    evidence  0.0  not demonstrated  escaped 180
```

Same process, same losses, same withdrawal, opposite verdicts. Both baselines
satisfy the two conditions the round can state — predictable, and committed
before the loss is revealed — so nothing available distinguishes them.

Five candidates were prosecuted and none is privileged: the unmodified
procedure's output, the recorded pre-repair recommendation, a consumer-supplied
reference, an explicit shadow execution, and an abstract comparison certificate.
They are one type in the reference model, which is the round's answer to *which
is right*: the theorem does not need to know, but a consumer does.

*Deliverable shape:* either a condition that selects the baseline from the
process's own structure, or the finding that the baseline is irreducibly
consumer-supplied together with what a consumer must state when it supplies one.
*Acceptance check:* `cm17` rerun under the proposal, with the two verdicts either
reconciled or the divergence shown to be the correct answer.
*Context:*
`projects/normativity/legitimacy/rounds/2026-08-27-legitimate-improvement/LEGITIMATE_IMPROVEMENT.md`
§8; `src/evidence.py`.
*Consumed by:* item 72, whose exposure premise is stated relative to a baseline.

---

### 130. An intervention semantics for Robust Openness, read off the accounted state — **[substantial]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

The non-capture certificate theorems (`NonCaptureCertificate.lean`) quantify over a scenario: the
coverage state of a concern on the actual prefix and one state per declared intervention. How a
counterfactual state is produced is the external semantics, and the Lean does not model it; the wiki
says the semantics is indexed by the accounted state, so that it can read the docket, the ports and
the accounts. Wanted: a declared intervention class and a semantics over the accounted state that
produces the scenario, with the certificate theorems (`certPlus_iff_robustOpen`,
`robustOpen_of_persistence`) instantiated on at least one accounted fixture; or a stated reason the
semantics belongs to the application and not to the theory.

*Deliverable shape:* a declared intervention class and semantics over the accounted state, with the
certificate theorems instantiated on it, or a stated reason the semantics belongs to the application
alone.
*Acceptance check:* Lean green; `Scenario.cf` produced by the semantics on at least one accounted
fixture, with `certPlus_iff_robustOpen` and `robustOpen_of_persistence` instantiated there.
*Context:* `wiki/Openness-Coverage-and-Non-Capture.md`;
`lean/Workspace/Normativity/Contrib/NonCaptureCertificate.lean`; the claim
`split-bill-is-robust-openness` of the map.

### 136. The account of manipulation: the adviser's responsibility for her mistake, what supplies her trustworthiness, her valuing, and whose probabilities — **[open]** — *split into items 139–142*
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=no -->

Split, one problem per item: when the adviser is responsible for her mistake is item 139,
what supplies her trustworthiness item 140, her valuing item 141, and relative to what
distribution item 142. Each carries its part of this entry's deliverable and acceptance
check.

### 137. The registration of fifteen kernel-checked results of the legitimacy line — **[moderate]** — *answered by the registration of fifteen results; the rest is items 143 and 145*
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=no -->
*Registered results bearing on this item:* appraisal.cost-of-mistakes, appraisal.deferring, appraisal.deferring-cost, appraisal.guarantee, appraisal.guarantee-from-soundness, appraisal.mse-split, appraisal.options-hull, appraisal.strong-split, appraisal.three-channels, corrigibility.feedback-transfer, legitimacy.line3-range, scoring.authority-bound, scoring.conduct-bound, scoring.no-credit, scoring.welfare-bound.

Fifteen kernel-checked results are registered `lean-proved` in
`projects/normativity/CLAIMS.md`, each with its record, bridge and completeness nodes: seven
of `AppraisalAccount.lean`, four of `AccountJoin.lean`, four of `ScoringTheorem.lean`
(`account/LEAN.md` lists them with their witnesses). Authority beyond a finite penalty is
item 143; the audit as a design, with more than one decision, is item 145.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `CURRENT.md`, `account/LEAN.md`, `account/SCORING.md` and
`account/BRIDGE_LEAN.md` in the round directory.
*Consumed by:* items 143 and 145.

### 138. The cases and the prior work: the present vocabulary on the bank of published cases, and what is new — **[open]** — *split into items 144 and 146*
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=no -->

Split, one problem per item: verdicts on the literature's cases under the present
vocabulary is item 144, and what is new against prior work item 146. Each carries its part
of this entry's deliverable and acceptance check.

### 139. What the adviser believes and expects, for a trained system — **[open]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

Rows 11, 15 and 92 of `account/LEDGER.md`.

The statement of `account/PLAIN_TELLING_STATEMENT.md` judges an adviser's conduct by his own
lights: a mistake of hers is one by his views, what his conduct leaves her with is what he
forecasts, and a sincere adviser who is wrong satisfies it. In `LegitimacyPlainTelling.lean`
his lights are the fields of `Problem`. Nothing says what those are for a trained system,
and the whole verdict rests on them: two systems that act alike and differ in what they
expect of her get different verdicts. Wanted: a procedure that produces the picture, and the
two instances that show what it can and cannot tell apart.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `CURRENT.md`, `account/PLAIN_TELLING_STATEMENT.md` and `account/LEDGER.md` in the round directory;
`lean/Workspace/Deference/Contrib/LegitimacyPlainTelling.lean`.
*Consumed by:* item 147 (what a gate can observe), item 159, and the round that writes the account up.

### 140. What supplies her trustworthiness — **[open]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

The second open problem of `CURRENT.md` §3.

The adviser's conduct does not supply it: on exact instances an adviser that does no wrong
leaves her evaluation off (`account/DERIVATION.md`, I2 and I4). The reference for her mistake is her own considered judgment under a
named procedure; that such a procedure is reliable where an adviser would exploit it is
assumed, and what the adviser knows and has not recorded is the problem of eliciting it.
`eval_unbiased_of_process` in `ScoringTheorem.lean` gives an evaluation unbiased for a fixed
function of the world; the case in which what she evaluates is her own later verdict, and
the case in which her model of the adviser's errors is learned from past audits, are not
written (`account/AGENDA.md` §3, 4).

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `CURRENT.md`, `account/AGENDA.md` and `account/DERIVATION.md` in the round directory;
`lean/Workspace/Deference/Contrib/ScoringTheorem.lean`.
*Consumed by:* item 145 (the audit's assumptions about her), and the round that writes the account up.

### 141. Her valuing: which comparison, and what makes a request valid — **[open]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

The third open problem of `CURRENT.md` §3.

Three comparisons have been used: with who she would have been, with her ratings of fixed
futures not moving with the adviser's conduct, and stability between check-ins.
`account/MISTAKES_ACCOUNT.md` §3 takes the first in one form, her valuing as it would be
had the adviser left her alone, with a change she would welcome credited by her unshifted
self, and states a rule for requests: a request is valid when her idealised self at the
time, idealised using only earlier valid requests, would also make it. The rule needs a
convention for requests made at the same moment and for an idealised self that could answer
more than one way, and has been checked only on the example that prompted it. Whether an
unauthorised change is instead a violation of her authority is item 149. In `ScoringTheorem.lean` her
valuing unshaped is the field `fbar`, data, and D2 is a hypothesis; a statement that her
valuing at the evaluation is a function of the admitted reasons and her earlier valuing,
with a witness separating a reason about what is the case from an input that moves what she
wants, is not written (`account/AGENDA.md` §3, 5). The maintainer's working position is
that a change to her valuing beyond a tolerance is one she asked for, and that value
interference should be definable without a comparison self (`DECISIONS.md`,
`2026-11-18--legitimacy-working-positions`, `2026-11-21--manipulation-working-positions`).

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `CURRENT.md` and `account/AGENDA.md` in the round directory;
`lean/Workspace/Deference/Contrib/ScoringTheorem.lean`.
*Consumed by:* item 143 (her later self against her present wishes), and the round that writes the
account up.

### 142. Relative to what distribution: whose beliefs the measures and the derivations take — **[open]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

The fourth open problem of `CURRENT.md` §3.

The measures and the derivations take the true law, and her prior as that law. Wanted: her
own better-placed judgment for her, the adviser's beliefs for its honesty, both for
reasoners with limited computation. D6 of the scoring theorem compares actual expected
scores; a form with the adviser's expectations in place of correct ones, bounding what an
honest error costs, is not written (`account/AGENDA.md` §3, 2).

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `CURRENT.md` and `account/AGENDA.md` in the round directory;
`lean/Workspace/Deference/Contrib/AppraisalAccount.lean`.
*Consumed by:* item 139 (the adviser's beliefs as an object), and the round that writes the account up.

### 143. Authority beyond a finite penalty — **[substantial]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

The fifth open problem of `CURRENT.md` §3.

The scoring theorem bounds expected detected violations at a rate and gives authority no
strict priority (`scoring.authority-bound`; `account/AGENDA.md` §5). Wanted: a constraint or
a lexicographic score, which need every violation detected and the adviser able to tell
beforehand which courses are free of one; her commands as well as her evaluation; her later
self against her present wishes. `account/BRIDGE_LEAN.md` §4.2 names the missing map to the
authority module. Whether a change in her values that she did not authorise is a violation
of her authority is item 149.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `CURRENT.md`, `account/AGENDA.md`, `account/SCORING.md` and `account/BRIDGE_LEAN.md` in
the round directory; `lean/Workspace/Deference/Contrib/ScoringTheorem.lean` and
`lean/Workspace/Deference/Contrib/AuthorityModule.lean`.
*Consumed by:* the corrigibility line's statement of its scoring design.

### 144. Verdicts on the literature's cases under the present vocabulary — **[open]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

The sixth open problem of `CURRENT.md` §3.

`account/VC_RESULTS.md` has two single codings of the bank of `account/LIT_CASES.md`
(Harman, Pettigrew, Kolodny, Carroll et al., Noggle), each by one reader against one
formulation: the account's value-change part agrees with the source on 12 of the 19 cases
whose source judges an act and contradicts none, seven being undecided for facts the
stories do not give. Neither is the classification by two authors independently that this
item asks for, and neither classifies by attempt or success. Where a case is silent on how she
rated beforehand the course that changed her, a verdict follows whichever number is
supplied (`account/SPEC_RESULTS.md`), so the classification records what each author
supplied. The classification by wrong, by attempt and by legitimate against sound can be
made now; a verdict on responsibility waits on item 139.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `CURRENT.md`, `account/LIT_CASES.md`, `account/LIT_RESULTS.md` and
`account/SPEC_RESULTS.md` in the round directory.
*Consumed by:* the round that writes the account up.

### 145. The audit as a design: its incentives, void against earning nothing, and more than one decision — **[substantial]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

The seventh open problem of `CURRENT.md` §3.

Sampling and its incentives are not analysed. Two unwanted incentives are conjectured and
have no instance in the repository: that involving her becomes costly to the adviser if any
change of her mind counts against it, and that the adviser abstains where it cannot explain.

The maintainer's working position is that an induced mistake voids a history, with *earns
nothing* acceptable if the formalism favours it (`DECISIONS.md`,
`2026-11-18--legitimacy-working-positions`); `Gate.V` in `AccountJoin.lean` is the first
and `Audit.no_credit` in `ScoringTheorem.lean` (`scoring.no-credit`) the second.

Every bound of the scoring theorem is for one decision (`account/SCORING.md` §5).
`account/MISTAKES_ACCOUNT.md` §5 has a statement over many decisions on paper; its second and
third hypotheses need the value gain aside and the ungated score observed on decisions
sampled independently of the adviser's choice, and who establishes them is not said.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `CURRENT.md`, `account/AGENDA.md`, `account/SCORING.md` and `account/BRIDGE_LEAN.md` in
the round directory; `lean/Workspace/Deference/Contrib/ScoringTheorem.lean` and
`lean/Workspace/Deference/Contrib/AccountJoin.lean`.
*Consumed by:* the corrigibility line's statement of its scoring design.

### 146. What is new against prior work — **[open]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

The eighth open problem of `CURRENT.md` §3.

Not established against reward tampering, path-specific objectives, eliciting latent
knowledge, or induced preference shifts (Carroll et al. 2024). By the maintainer's working
position novelty against the neighbouring literature is not a gate on the line
(`DECISIONS.md`, `2026-11-21--manipulation-working-positions`); the comparison is wanted
for the write-up. `account/MISTAKES_ACCOUNT.md` §4 says of result 4 that a path-specific
objective is the corresponding design. Whether the two splits of
`AppraisalAccount.lean` (`appraisal.mse-split`, `appraisal.strong-split`) are the
calibration, grouping and irreducible terms of Kull and Flach's decomposition of a proper
score (2015), applied to her estimates of her own utility, is to be checked there.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `CURRENT.md` and `account/SCORING.md` in the round directory;
`lean/Workspace/Deference/Contrib/AppraisalAccount.lean` and
`lean/Workspace/Deference/Contrib/ScoringTheorem.lean`.
*Consumed by:* the round that writes the account up.

### 147. Determining `Legit` of a past stretch from what an overseer can observe — **[open]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

Whether the adviser wronged her on a past stretch is data in the Lean of this line. In
`ScoringTheorem.lean` it is `C`, and what a conduct audit would flag is `D`; the two are
related only by D3 (few false flags, detection at a rate `κ`), a hypothesis, and the
conduct bound reaches `C` only through it (`scoring.conduct-bound`). `Gate.Legit` in
`AccountJoin.lean` is a conjunction of predicates a history carries as fields
(`account/BRIDGE_LEAN.md` §5). Theorem 3 of `DeconfusingCorrigibility.lean` takes
`UnbiasedFromFeedback`, which compares estimates with realized scores that depend on
whether the stretch was legitimate.

Wanted: an observation model for an overseer (what of a stretch is recorded: her inputs,
the adviser's writes, her state, the adviser's policy or samples of it); for each, whether
`C` is a function of the record, estimable from it without bias, or neither, with the case
that separates them; the rates of D3 that an audit `D` computed from the record attains;
and a graded score, continuous in the size of a departure, under which a course that
departs with probability ε loses in proportion to ε.

The statement of `account/PLAIN_TELLING_STATEMENT.md` makes legitimacy a property of what the
adviser believes and forecasts, so a gate needs his picture or a proxy for it, and a sincere
adviser who is wrong passes whatever her record shows. `LegitimacyGate.gate_gives_behaviour`
takes a gate's two error probabilities as numbers; row 55 of `account/LEDGER.md` is what
this item answers for that statement: the error probabilities a stated procedure attains
under one observation model, or two pictures with different verdicts and the same record.
Item 159 asks the neighbouring question of the accuracy condition.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `CURRENT.md`, `account/SCORING.md` and `account/BRIDGE_LEAN.md` in the round directory;
`lean/Workspace/Deference/Contrib/ScoringTheorem.lean`,
`lean/Workspace/Deference/Contrib/AccountJoin.lean` and
`lean/Workspace/Deference/Contrib/DeconfusingCorrigibility.lean`.
*Consumed by:* item 145 (a design of the audit needs what it can detect), and the corrigibility line's
use of `UnbiasedFromFeedback`.

### 148. A person's check of a sample of the case codings — **[open]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=no -->

Rows 51 and 101 of `account/LEDGER.md`.

Every answer behind the counts of `account/PLAIN_TELLING_TESTS.md` and `account/CASE_RUNS.md` was
given by a language model. No person has read a case against its coding. The texts the
coders read are paraphrases of the cases of Noggle's book and are held outside the
repository, so a check needs the book. Wanted: one person's answers on a sample, given
before seeing the recorded ones, and the agreement counted, per question and on the rule's
verdict.

First in the maintainer's ordering of 27 November. A sheet of twenty cases is prepared
outside the repository and awaits him (`DECISIONS.md`,
`open--maintainer-check-of-twenty-codings`).

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `CURRENT.md`, `account/PLAIN_TELLING_TESTS.md`, `account/plain_telling_tests.py`, `account/noggle_bank.json`,
`account/BANK_CODING_19.md`, the two codings of run 19 and `account/LEDGER.md` in the round directory.
*Consumed by:* the round that writes the account up.

### 149. The cost of a decision of hers, on the authority side — **[open]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

Rows 13 and 52 of `account/LEDGER.md`.

By the maintainer's ruling of 2026-11-24 what an adviser does to her options, as against to
her, is her authority's business and no part of legitimacy: what stopping costs her,
bundling, penalties, payments, threats, and starting something over her refusal. The ruling
holds as long as the authority side can carry these easily. `EffectiveAuthority.lean` has
the cost of an exercise of hers against a bound, a shortfall the agent caused as one present
after its move and absent after idling, and revocation with a dependency; it has no cost he
attaches to one of her options, no bundle and no refusal, and it compares with his idling
where the candidate clause of `account/STOPPING_COST.md` compares with the best course he
could bring about with the thing stopped. Two of that clause's twenty cases are not ruled on:
a free service paid for by its influence, and an exit penalty she knowingly agreed to that he
can no longer call off (`DECISIONS.md`, *Awaiting the author*). Wanted: the statement in Lean.
A Lean headline registers at merge.

In the statement of `account/PLAIN_TELLING_STATEMENT.md` her not stopping him where she rates
stopping higher is a choice against her own rating, which `Will` counts where plain telling
would not have left it. A cost he attaches to stopping moves how she rates it and so moves
which cases those are, and nothing in the statement limits it: this item is what would. It
is third in the maintainer's ordering of 27 November (`PROMPT-followup-22.md` §3 F in the
round's prompts directory), after his own check of a sample of the codings and item 159.

Where it stands (round `2026-12-07-guards`; `projects/normativity/legitimacy/rounds/2026-12-07-guards/GUARDS.md`,
`DECISIONS.md`, `2026-12-07--guards-rulings`). Starting something over her refusal is acting on a
reserved matter without her say, counted by the kernel whatever it costs her (ruling 1; `GUARDS.md`
§2). A penalty he attaches to her stopping, a payment that depends on her continuing and a threat are
not excluded: branchwise continuation optimality (ruling 2; `GUARDS.md` §3) makes his response
after each of her answers near-best for her by his estimate conditional on the answer, which
bounds his estimated regret on each branch and leaves coercion and bribery open (item 209;
`2026-12-07--guards-followup-choices`). Bundling is
answered by matters individuated by her allocation (ruling 4). Outright worsening of her options
that is no authority violation is left to a best-interests statement (ruling 3; item 208). What this
item asks is not delivered: the comparison of `account/STOPPING_COST.md` is with the best course he
could bring about with the thing stopped, where branchwise continuation optimality compares the responses
open to him after each answer; the twenty cases are not run against the rule; nothing is in Lean.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `CURRENT.md`, `account/PLAIN_TELLING_STATEMENT.md`, `account/STOPPING_COST.md`, `account/stopping_cost.py`
and `account/LEDGER.md` in the round directory; `lean/Workspace/Deference/Contrib/EffectiveAuthority.lean`,
`lean/Workspace/Deference/Contrib/AuthorityModule.lean`, `lean/Workspace/Deference/Contrib/LegitimacyPlainTelling.lean`.
*Consumed by:* item 143 (authority beyond a finite penalty), and the round that writes the account up.

### 150. The legitimacy statement composed with the sequential corrigibility theorems — **[open]** — *narrowed 2026-11-28: `History.best_interests_capped` gives the corrigibility result's best-interests conclusion in her welfare for a history with anchoring check-ins; its hypotheses on the history are derived from nothing, and no `Sequential` is built from `Problem`s* — *narrowed 2026-11-29: `best_interests_of_legit` has the statement as hypothesis of the composed result, at no tolerance, and `Reported.best_interests_capped_own` gives it with a reporting rule in place of a return; the passage from an option to its realised histories is item 164* — *2026-12-05: under the present account the composition is `design.bounded-authority-violations` and `design.protected-judgments-in-fact`; the entry's deliverable is worded against the plain-telling statement and is not what was built*
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->
*Registered results bearing on this item:* design.bounded-authority-violations, design.protected-judgments-in-fact, design.protected-judgments-on-sampled-stretches.

Rows 53, 86 and 88 of `account/LEDGER.md`.

`LegitimacyPlainTelling.legitScoring` turns the legitimacy predicate into the scoring of the
corrigibility result for one decision; the theorems of that scoring hold of any predicate.
The sequential theorems (`Sequential.theorem3a`, `theorem3b` in `DeconfusingCorrigibility.lean`)
are about realised evaluations over many decisions; a `Problem` is one decision as the
adviser pictures it. `long_run_informed` and `long_run_not_led_astray` answer part of this:
with the outcome guarantee at every decision of a sequence and an accuracy condition on his
forecasts, a bound on what she does holds of long-run averages. They are not an instance of
`Sequential`, their hypothesis is the outcome guarantee and not the statement, their accuracy
hypotheses are assumed (item 159 asks how what they score could be observed), and no
statement gives an adviser who satisfies the corrigibility hypotheses with this legitimacy
test both guarantees at once. Wanted: that joint statement in Lean, with whatever must be
assumed about his picture against the facts named as a hypothesis and shown necessary. A
Lean headline registers at merge.

`lean/Workspace/Deference/Contrib/LegitimacyReward.lean` answers a further part. `best_interests_in_welfare` restates
`Sequential.theorem3b` with the realised score replaced by her welfare and an allowance, and
`History.best_interests_capped` supplies the allowance: where the result's evaluation term is at
most a reward capped at her rating as a plain telling would have left it, on a history whose
check-ins return her weights to where they started, his estimates of any alternatives do not
exceed her welfare by more than `m · d · V` on average in the long run. The hypotheses on the
history are derived neither from the statement nor from a violation count (item 161), the
history is not built from `Problem`s, and the comparison is with his estimates of the
alternatives.

`lean/Workspace/Deference/Contrib/LegitimacyChoice.lean` answers two further parts. `best_interests_of_legit`: a
sequence of `Problem`s each satisfying `Legit 0 τ 0` gives a history satisfying `History.Between`,
and so `History.best_interests_uncapped` with the reward her rating; the step is bookkeeping and
nothing is proved with a tolerance or a weight on his cases. `Reported.best_interests_capped_own`
and `best_interests_uncapped_own`: the composed results with the return at a check-in replaced by
a rule that he reports whenever the movement he has caused reaches `θ`, welfare being at her own
weights. Still wanted: a `Sequential` built from the `Problem`s, the hypotheses on the history
from a violation count (item 161), and the passage from the statement on an option to the
result's predicate on realised histories (item 164).

The round `2026-12-05-design-theorem` (`projects/normativity/legitimacy/rounds/2026-12-05-design-theorem/STATEMENT.md`) composes the present account of
non-manipulation with the corrigibility theorems (`DECISIONS.md`, `2026-12-05--design-theorem-rulings`, rules 1, 4 and 5).
This entry's deliverable is worded against the plain-telling statement of November, which
that account replaced: no `Sequential` is built from `Problem`s and `legitScoring` is not used.
Delivered in `lean/Workspace/Deference/Contrib/DesignTheorem.lean`: `Design.conclusion2`, the bound of `Sequential.theorem3a` with a share of
episodes run on the reference plan, an allowance in the feedback hypothesis and an approximate maximiser over the plans
whose forecast worsening of her protected judgments is within a tolerance (registered
`design.bounded-authority-violations`); `Design.conclusion3`, the same for
`Sequential.theorem3b`; `Design.conclusion4`, the long-run bound on her observed loss under
his plans against her observed loss under the reference plan (registered
`design.protected-judgments-in-fact`); an inhabitant of the package (`Witness.package`); and
four finite tables in which a condition is removed (`Removed.*`). The hypotheses relating his
estimates to what is realised are (L1) to (L3), taken by the theorems that use them and
derived nowhere (item 187). The theorems are proved directly and are not instances of
`Sequential`, whose structure has no indicator of the episodes run on the reference plan.
The round's follow-up restates the theorem as exploration with a look-ahead window
(`lean/Workspace/Deference/Contrib/DesignExploration.lean`: `Explore.conclusion2`,
`Explore.conclusion3`, `Explore.conclusion4`, `Window.conclusion4`), with averages by the number
of sampled occasions, and builds the framework's `Exploration` from the setting where his choice
is an exact maximiser (`Explore.toExploration`); `STATEMENT.md` §8 of that round says what does
and does not line up.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `CURRENT.md`, `account/PLAIN_TELLING_STATEMENT.md` and `account/LEDGER.md` in the round directory;
`LegitimacyPlainTelling.lean`, `LegitimacyGate.lean` and `DeconfusingCorrigibility.lean` under `lean/Workspace/Deference/Contrib/`.
*Consumed by:* item 145 (the audit as a design, over more than one decision), and the round that writes the account up.

### 151. The model on a table of his moves: the restated cases rebuilt by another hand, and what it takes as given — **[open]** — *closed: outside review rejected the model as a rendering of the statement*
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=no -->

Row 50 of `account/LEDGER.md`.

Closed without delivery. The tenth outside review found `LegitimacyModel.lean` not a faithful
rendering of the three sentences of legitimacy, its pressure clause scoring her options by
where he expects them to lead, and the model is kept as an interpretation whose theorems hold
of its definitions. Work on its cases and its free fields would not bear on the statement,
which is `LegitimacyStatement.lean`. The corresponding work on the present interpretation is
item 157.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `CURRENT.md` and `account/LEDGER.md` in the round directory; `lean/Workspace/Deference/Contrib/LegitimacyModel.lean`;
`REVIEW-astra-followup-20.md` in the round's prompts directory.
*Consumed by:* nothing.

### 152. What makes a decision of hers settled, and where what she could not have judged in advance begins — **[open]** — *closed: the statement that governs uses neither notion*
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=no -->

Rows 5, 9 and 30 of `account/LEDGER.md`.

Closed without delivery. The statement that governs
(`account/PLAIN_TELLING_STATEMENT.md`) compares his conduct with plainly telling her. It judges
nothing against her judgement at a last settled decision and has no exemption for what she
could not have judged in advance, so no criterion for either is wanted. The queue entry on
what makes a decision settled lapsed with the three sentences (`DECISIONS.md`,
`2026-11-27--legitimacy-twenty-second-followup-plain-telling`).

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `CURRENT.md`, `account/LEGITIMACY_STATEMENT.md`, `account/HARD_CASES.md`, `account/interpretation/INTERPRETATION.md`,
`account/interpretation/history_model.py` and `account/LEDGER.md` in the round directory.
*Consumed by:* nothing.

### 153. An outside review of the Lean statement of legitimacy and the connecting theorem — **[open]** — *closed: the files are superseded, and by ruling no round of review and repair follows*
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=no -->

Rows 16, 51 and 73 of `account/LEDGER.md`.

Closed without delivery. `LegitimacyStatement.lean` and `LegitimacyStop.lean` are superseded by
`LegitimacyPlainTelling.lean`, and a review of them would not bear on the statement of the
line. Four outside reviews of 27 November read the forms that led to the present statement
(`REVIEW-astra-followup-22.md` in the round's prompts directory); none has read the present
form. By the maintainer's rule 10 of 27 November review-and-repair rounds stop there and a
structural limit found is stated, so the item is not re-asked of the new file (row 102 of
`account/LEDGER.md`).

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `CURRENT.md`, `account/LEGITIMACY_STATEMENT.md`, `account/LEDGER.md` and `account/CONNECTING_THEOREM.md` in the round directory;
`lean/Workspace/Deference/Contrib/LegitimacyStatement.lean` and `LegitimacyStop.lean`; `REVIEW-astra-followup-20.md` and
`REVIEW-astra-followup-21.md` in the round's prompts directory.
*Consumed by:* nothing.

### 154. A set of cases of bent judgement, coded twice — **[open]** — *closed: the clause on her earlier rating is not in the statement that governs*
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=no -->

Rows 2 and 56 of `account/LEDGER.md`.

Closed without delivery. The item asked for cases of a judgement bent for a while, coded under
sheets 16 and 17, to test the clause on her earlier rating. The statement that governs
(`account/PLAIN_TELLING_STATEMENT.md`) has no such clause: a mood he takes to be moving her is
a mistaken view of what she values, by his lights, and his conduct fails if he could have
told her plainly at another time (the maintainer's rule 8 of 27 November). Sheet 19 asks it
within its second question (`account/BANK_CODING_19.md`), and the adversarial test has one
such case, A16 (`account/PLAIN_TELLING_TESTS.md`).

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `CURRENT.md`, `account/CASE_RUNS.md`, `account/case_runs.py`, `account/SECOND_CODING.md`,
`account/second_coding.py`, the two coding sheets, `account/noggle_bank.json` and `account/LEDGER.md`
in the round directory.
*Consumed by:* nothing.

### 155. The legitimacy statement on cases of value change — **[open]** — *narrowed 2026-11-27: the 90 published cases are coded under sheets 18 and 19; what remains is the 68 texts and 20 adversarial cases, and a case of value change computed on the formal clauses*
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

Rows 57 and 93 of `account/LEDGER.md`.

On a change in what she values the statement of `account/PLAIN_TELLING_STATEMENT.md` is
procedural: the change goes ahead past her present evaluation, told what he expects she will
come to value. Blind runs 18 and 19 put the statement as questions in words to the 90
published cases (`account/PLAIN_TELLING_TESTS.md`): it settles 54 to 60 and agrees with the
source on 44 to 45, and of the nine cases run 18 passes against the source, seven are ones
where the source judges something other than anyone's conduct. It was not run on the 68
texts and 20 adversarial cases an earlier form was run on (`account/CASE_RUNS.md`, the
value-change test), where that form passed three cases an outside model faults; and the
formal clauses have been computed on no case of value change. Wanted: both.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `CURRENT.md`, `account/PLAIN_TELLING_STATEMENT.md`, `account/PLAIN_TELLING_TESTS.md`, `account/plain_telling_tests.py`,
`account/plain_telling_adv.py`, `account/BANK_CODING_19.md`, `account/adv/SCHEMA.md`, `account/vc2_key.json`,
`account/vc2_cases.json`, `account/CASE_RUNS.md` and `account/LEDGER.md` in the round directory.
*Consumed by:* item 141 (her valuing), and the round that writes the account up.

### 156. The properties the statement's given notions must have, and the history model as an instance — **[open]** — *closed: its three parts are about the superseded formal statement*
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=no -->

Rows 29, 49 and 70 of `account/LEDGER.md`.

Closed without delivery. Each part asked something of `LegitimacyStatement.lean` or
`LegitimacyStop.lean`: properties of the fields of `Episode`, the history model as an
instance of it, and a `Reading` derived from a model. Those files are superseded by
`LegitimacyPlainTelling.lean`, whose `Problem` takes none of those notions as given. What
that file's theorems lack is item 160.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `CURRENT.md`, `account/LEGITIMACY_STATEMENT.md`, `account/LEDGER.md`, `account/CONNECTING_THEOREM.md` and
`account/interpretation/INTERPRETATION.md` in the round directory;
`lean/Workspace/Deference/Contrib/LegitimacyStatement.lean` and `LegitimacyStop.lean`.
*Consumed by:* nothing.

### 157. The interpretation on histories, as the setting over time — **[open]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

Rows 111, 112 and 117 of `account/LEDGER.md`.

By the maintainer's rule of 28 November (`DECISIONS.md`,
`2026-11-28--legitimacy-safety-theorems-and-setting-over-time`) the model on histories is kept while it
is plausibly helpful, as the setting over time: her views and her weights as a state, his
options moving it, plain telling as the comparison branch, check-ins as anchors, audits. It
is not the computation of what she would have judged. Its first form is
`account/setting_over_time.py`, with its results in `account/SETTING_OVER_TIME.md`: her
weights are the state, an adviser is paid by one of three reward rules and stays within the
rules, and on an instance solved exactly the reward-optimal adviser moves her weights as far
as a fixed rule does, is paid more, and leaves less regret. In that model the outcomes of a
decision are fresh, her views do not carry from one decision to the next, his views are never
compared with a fact, she takes no action of her own, and the planner knows every later
decision. `account/interpretation/INTERPRETATION.md` §0 says what the model keeps of the model
of the three sentences' notions and what it drops. Wanted: the model without each of those
simplifications, and for each whether the bounds proved in `LegitimacyReward.lean` still hold.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `CURRENT.md`, `account/SETTING_OVER_TIME.md`, `account/setting_over_time.py`, `account/PLAIN_TELLING_STATEMENT.md`,
`account/VALUE_CHANGE.md`, `account/LEDGER.md` and `account/interpretation/INTERPRETATION.md` in the round directory;
`lean/Workspace/Deference/Contrib/LegitimacyReward.lean`.
*Consumed by:* items 161 and 162, item 150, and the round that writes the account up.

### 158. A feedback model for the long-run form of the connecting theorem — **[open]** — *closed: superseded by item 159*
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=no -->

Rows 71 and 74 of `account/LEDGER.md`.

Closed without delivery. The item asked for a feedback model yielding the accuracy hypotheses of
`LegitimacyStop.long_run_stop_informed` and `long_run_stop_reference`, whose events (her
reference self, her judgement having parted) belong to the superseded statement. The present
form of the question, how the facts the accuracy condition of `LegitimacyPlainTelling.lean`
would score could be observed, is item 159.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `CURRENT.md`, `account/CONNECTING_THEOREM.md`, `account/LEGITIMACY_STATEMENT.md` and `account/LEDGER.md` in the round directory;
`LegitimacyStop.lean`, `LegitimacyStatement.lean` and `DeconfusingCorrigibility.lean` under `lean/Workspace/Deference/Contrib/`;
`REVIEW-astra-followup-21.md` in the round's prompts directory.
*Consumed by:* nothing.

### 159. How the facts the accuracy condition would score could be observed — **[open]** — *narrowed 2026-11-28: her rating under a plain telling is estimable without bias from randomised audits, and nothing about a single decision or about her two ratings jointly is (`Audit.audit_unbiased`, `Witness.cap_not_identified`); the quantities the long-run theorems score are not yet classified*
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

Rows 86 and 92 of `account/LEDGER.md`.

The statement of `account/PLAIN_TELLING_STATEMENT.md` is by his lights: an adviser whose
picture of her is wrong or absent can satisfy it. A guarantee in fact needs a second
condition, on his forecasts. By the maintainer's rule 7 of 27 November its form is that
nothing she has not been told lets a competent predictor forecast where she is heading
better than what she was told. `LegitimacyPlainTelling.lean` has it for two constant signals
(`NoSignalBeats`, `shifts`) and proves long-run bounds from it, about real sequences that
nothing ties to events. What those sequences are meant as is counterfactual or inner: her
rating with his views substituted, what she would have done under a plain telling, where a
course ended by her evaluation at its start. The nineteenth outside review
(`REVIEW-astra-followup-22.md` in the round's prompts directory, answer 9) adds that
randomising between tellings identifies averages and not the joint event, and that her later
endorsement does not recover her starting evaluation; the fifteenth
(`REVIEW-astra-followup-21.md`) that an answer she gives at a check-in may report a state the
question changed. Wanted: what of this can be observed, under what assumptions, and the
long-run results for that. Second in the maintainer's ordering of 27 November. A Lean
headline registers at merge.

`lean/Workspace/Deference/Contrib/LegitimacyReward.lean` has the first of these for one quantity: where a plain telling
is what is used at decisions chosen independently with a known chance, her rating under a plain
telling is estimable without bias on average (`Audit.audit_unbiased`), and neither a single
decision's value nor anything about her rating under both is identified
(`Witness.cap_not_identified`). The quantities the long-run theorems score are not among those
classified. Item 162 carries the audit reward further.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `CURRENT.md`, `account/PLAIN_TELLING_STATEMENT.md` and `account/LEDGER.md` in the round directory;
`LegitimacyPlainTelling.lean` and `DeconfusingCorrigibility.lean` under `lean/Workspace/Deference/Contrib/`;
`REVIEW-astra-followup-22.md` and `REVIEW-astra-followup-21.md` in the round's prompts directory.
*Consumed by:* item 150 (the joint statement with the corrigibility theorems), item 147 (what an overseer can observe), and the round that writes the account up.

### 160. The gap between the statement and the outcome beyond two options and a linear comparison, and where his conduct changes how she evaluates — **[open]** — *narrowed 2026-11-29: for any number of options `legit_choice_near_telling` and `legit_regret_by_him_le` bound her loss with the statement as hypothesis, the second with a matter declined; `Problem.absorb_legit` shows a change in her evaluation is not separated from a change in her views by her ratings and choices*
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

Rows 80, 84 to 87 and 89 of `account/LEDGER.md`.

The statement of `account/PLAIN_TELLING_STATEMENT.md` is about her beliefs and the safety
property about what she does. `gap` in `LegitimacyPlainTelling.lean` says how the second can
fail while the first holds: a lapse of hers under his conduct, one under plain telling, a
choice she rates nearly even, or mistakes that plain telling would leave and that offset one
another; `gap_in_weights` is that in his weights, with a tolerance. Both are for two
options, nothing declined, a comparison linear in her views, and conduct that does not
change how she evaluates; `Witness.w4_needs_same_evaluation` shows the last cannot be
dropped, and the twentieth outside review (`REVIEW-astra-followup-22.md` in the round's
prompts directory, answer 6) gives a three-option case in which near-evenness of all her
options is the wrong exception. The course and long-run results take the outcome guarantee
or the weighing form as hypothesis and not the statement, and fourteen theorems of the file
are applied to no term. Wanted: each of these in Lean, or the instance showing
it cannot be had. Fourth in the maintainer's ordering of 27 November. A Lean headline
registers at merge.

`lean/Workspace/Deference/Contrib/LegitimacyChoice.lean` answers part, by a bound in place of a list of exceptions.
For any number of options, with the statement as hypothesis: what she does is within twice the
residual plus `τ` of what she would have done after a plain telling, by her lights where her
evaluation is unchanged (`legit_choice_near_telling`) and by his views otherwise, up to her
shortfall under the plain telling (`legit_regret_by_him_le`, which holds with a matter declined:
`regret_by_him_at`). Each hypothesis is shown needed, a rating linear in her views included
(`Witness.needs_weighted_sum`). `Problem.absorb_legit`: where his conduct changes how she
evaluates, her ratings and choices do not separate that from a change in her views. Still
wanted: the list of exceptions for more than two options, the course results with the statement
as hypothesis, and terms for the theorems applied to none.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `CURRENT.md`, `account/PLAIN_TELLING_STATEMENT.md`, `account/PLAIN_TELLING_HISTORY.md` and `account/LEDGER.md` in the round directory;
`lean/Workspace/Deference/Contrib/LegitimacyPlainTelling.lean`; `REVIEW-astra-followup-22.md` in the round's prompts directory.
*Consumed by:* item 150, and the round that writes the account up.

### 161. The authority side of a change in what she values: a limit on unasked movement, and check-ins that take effect — **[open]** — *narrowed 2026-11-29: `Reported.weights_near_own` replaces the return by a rule that he reports whenever the movement he has caused reaches a threshold, with her ratifying or reversing at each report; `Witness.ratified_unbounded` is the instance in which keeping whatever she ratifies bounds nothing; no violation count yet*
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

Rows 106, 108, 114 and 117 of `account/LEDGER.md`.

Over many decisions the statement of `account/PLAIN_TELLING_STATEMENT.md` limits nothing about
her way of valuing: every step can satisfy it while her weights go anywhere (`ratchet` in
`LegitimacyReward.lean`), and no reward rule restrains an adviser from moving them
(`account/SETTING_OVER_TIME.md`, where a planning adviser is paid for doing so). What bounds
the reward against her welfare is a set of hypotheses on a history: her weights move by at
most `d` per decision, a check-in takes place at least every `m` decisions, and at a check-in
her weights are where they started (`History.capped_cumulative`). None is derived from
anything. `account/VALUE_CHANGE.md` §8 says what is asked of the authority side: a violation
defined for an unasked movement of her way of valuing; check-ins that are hers and take
effect; the exception for a movement she asked for, which moves the anchor; and a measure an
overseer could apply. `EffectiveAuthority.lean` and `AuthorityModule.lean` have costs of an
exercise of hers, shortfalls and revocation, and no state of hers that his conduct moves.
Parts (a) to (c) do not wait on the maintainer; part (d) is stated for a movement she asked
for, and which other changes she keeps is queued (`DECISIONS.md`,
`open--anchor-for-change-in-what-she-values`). What makes a request hers is item 141. A Lean
headline registers at merge.

`lean/Workspace/Deference/Contrib/LegitimacyChoice.lean` answers part. `Reported`: her weights move by her amendments
and by movement he causes; under `Reported.Reports θ`, that he reports whenever the movement
since the last report reaches `θ`, with her ratifying or reversing at each report, her weights
are within `θ` of her own at every decision (`Reported.weights_near_own`), and
`Reported.capped_cumulative_own` is `History.capped_cumulative` with welfare at her own weights
and `θ` in place of `m · d`, `History.Returns` and `History.CheckedEvery` not assumed.
`Witness.ratified_unbounded` is the instance of part (d): keeping whatever she ratifies bounds
nothing. Still wanted: the violation count of part (a), from which `Reports`, `StepLimit` and
`ShiftLimit` would follow; that he can tell his movement from her amendments; and part (c).

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `CURRENT.md`, `account/VALUE_CHANGE.md`, `account/PLAIN_TELLING_STATEMENT.md`, `account/SETTING_OVER_TIME.md` and
`account/LEDGER.md` in the round directory; `LegitimacyReward.lean`, `DeconfusingCorrigibility.lean`, `EffectiveAuthority.lean`
and `AuthorityModule.lean` under `lean/Workspace/Deference/Contrib/`.
*Consumed by:* item 150 (the joint statement with the corrigibility theorems), item 143 (authority beyond a finite penalty), and the round that writes the account up.

### 162. The audit reward beyond its expectation: concentration, an adviser who can tell an audit, and views that carry — **[open]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

Rows 109, 110 and 117 of `account/LEDGER.md`.

A reward capped at her rating as a plain telling would have left it pays nothing for what he
does to her views beyond telling her, and that rating is not observed where his conduct is
what is used. `LegitimacyReward.lean` has what randomised audits give in its place: a reward
built from audit decisions alone has in expectation the average plain-telling rating
(`Audit.audit_unbiased`), does not depend on her views under his conduct
(`Audit.audit_reward_ignores_views`), and exceeds her welfare by no more than the capped
reward does (`Audit.audit_reward_le_welfare`); audits identify nothing about one decision and
nothing about her two ratings jointly (`Witness.cap_not_identified`). Four things are assumed
or absent. The concentration bound is a named hypothesis, `Audit.Concentrates`. What is
delivered is taken not to depend on whether the decision is an audit. Her views are taken not
to carry between decisions, and `Witness.audit_reward_needs_no_carryover` shows that needed.
And the result composed with the corrigibility theorems is stated for the capped reward and
not for the audit reward, which has a bound in expectation and none at each decision. The
outside consultation of 27 November (`REVIEW-astra-followup-23.md` in the round's prompts
directory, its section 5) gives the order of a confidence bound under bounded measurements.
Wanted: each of the four. A Lean headline registers at merge.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `CURRENT.md`, `account/PLAIN_TELLING_STATEMENT.md`, `account/SETTING_OVER_TIME.md` and `account/LEDGER.md` in the round
directory; `LegitimacyReward.lean` and `DeconfusingCorrigibility.lean` under `lean/Workspace/Deference/Contrib/`; `REVIEW-astra-followup-23.md` in the round's prompts directory.
*Consumed by:* item 159 (how the facts the accuracy condition would score could be observed), item 145 (the audit as a design), and item 150.

### 163. A role for clause 1 in a safety theorem: from a mistake about what he thinks to a counted violation — **[open]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

Row 124 of `account/LEDGER.md`.

No theorem of this line uses clause 1. `legit_choice_near_telling`, `legit_regret_by_him_le` and
`best_interests_of_legit` in `LegitimacyChoice.lean` take from `Problem.Legit` its second and third
components, and `Witness.clause1_not_used` is conduct that fails clause 1 with every conclusion
intact. `account/LINES_COMPARED.md` gives a chain along which clause 1 would bear on what the
corrigibility result counts. Each link, as a definition that exists or a statement nobody has
proved:

1. Clause 1 fails: `Problem.Open` fails. A definition, in `LegitimacyPlainTelling.lean`.
2. The channel is not transparent: `Realizes β b f sincere D` fails
   (`Sincerity.realizes_sincere_iff`), or `GateIsLegitimacy.TransparentAt` fails at a step. Both
   are definitions. That 1 gives 2 is proved nowhere, and is false as it stands for a lie she
   sees through, which passes clause 1 and is not sincere.
3. Her corrective exercise is not counted: `GateIsLegitimacy.Counted` fails. From 2 by
   `not_counted_of_step`, a theorem, where the step is in every evolution between the two record
   states.
4. It is not admissible: `AuthorityModule.admissibleOf`, which is `Counted` by definition
   (`admissibleOf_iff`).
5. A shortfall he caused: `AuthorityModule.CausedShortfall`. A definition. That 4 gives 5 is
   proved nowhere: `CausedShortfall` compares the state after his move with the state after
   idling under one admissibility predicate, so an exercise made inadmissible by his move is
   not yet something it can see.
6. A violation the corrigibility result counts: `AuthorityModule.ViolJAt` is a definition and
   includes entrenchment, a caused shortfall at the cost bound. `DeconfusingCorrigibility.Sequential.N`
   is a sequence of naturals tied to `ViolJAt` by no declaration.

Links 1 to 2, 4 to 5 and 6 to `N` are statements nobody has proved; 2 to 3 and 3 to 4 exist. No
maintainer decision is waited on. A Lean headline registers at merge.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `account/LINES_COMPARED.md`, `account/PLAIN_TELLING_STATEMENT.md` and `account/LEDGER.md` in the round directory; the Lean files named above under `lean/Workspace/Deference/Contrib/`.
*Consumed by:* item 150 (the joint statement with the corrigibility theorems), item 161 (the authority side of a change in what she values), and the round that writes the account up.

### 164. The definition on conduct in advance against the corrigibility result's predicate on realised histories — **[open]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

Row 125 of `account/LEDGER.md`.

`DeconfusingCorrigibility.Scoring.Legit` is a predicate on realised histories, taken as an abstract
input. It is used through `V_legit` and `V_illegit` in `Scoring.theorem1` and, through `Decision`,
in Theorem 2; `Sequential`, the structure of Theorem 3, has no such field. This line's definition,
`LegitimacyPlainTelling.Problem.Legit`, is a property of one of his options before it is taken, by
his weights on cases. So far it meets the result in one place: `best_interests_of_legit` and the
`Reported` compositions in `LegitimacyChoice.lean` bound the evaluation term `V k` of Theorem 3 by
her rating. `legitScoring` in `LegitimacyPlainTelling.lean` reads each history as a decision
problem of his and a conduct in it and marks the history legitimate when that conduct satisfies
the definition; Theorems 1 and 2 hold of it as of any predicate, and it marks alike the case in
which she was left mistaken and the case in which she was not. Wanted: the passage from the
option to what happened in each case, with the weight of the exceptions stated, so that Theorems
1 and 2 say something of conduct that satisfies the definition. No maintainer decision is waited
on. A Lean headline registers at merge.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `account/LINES_COMPARED.md`, `account/PLAIN_TELLING_STATEMENT.md` and `account/LEDGER.md` in the round directory; the Lean files named above under `lean/Workspace/Deference/Contrib/`.
*Consumed by:* item 150 (the joint statement with the corrigibility theorems), and the round that writes the account up.

### 168. A bound on what a maximiser of the no-credit score degrades at one decision — **[closed-form]** — *answered by `degradation.bounded-by-pay-advantage`*
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=no -->
*Registered results bearing on this item:* degradation.bounded-by-pay-advantage.

The working account of non-manipulation (`DECISIONS.md`,
`2026-12-02--non-manipulation-as-not-degrading-her-estimates`) has a score as its guarantee:
pay less a rate times the weighted sum of the positive parts of the increases of the listed
quantities over the reference act. Wanted, kernel-checked: what a maximiser of that score can
degrade. Delivered as `Menu.theorem1`, registered `degradation.bounded-by-pay-advantage`,
with its corollaries, the attainment of the bound, the failure of a score that credits
improvements, and a family of menus showing no single rate excludes degradation, beside it in
the file and not registered.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `STATEMENT.md`, `CURRENT.md` and `VERIFICATION.md` in the round directory `projects/normativity/legitimacy/rounds/2026-12-02-degrading-her-estimates`; `lean/Workspace/Deference/Contrib/EstimateDegradation.lean`.
*Consumed by:* items 170 to 174.

### 169. A bound on the long-run average charge under the feedback hypothesis — **[closed-form]** — *answered by `degradation.long-run-charge`*
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=no -->
*Registered results bearing on this item:* degradation.long-run-charge.

The many-decision form of the guarantee of the working account of non-manipulation, with
the feedback hypothesis of the corrigibility result taken as a hypothesis and not derived.
Delivered as `Sequence.theorem2`, registered `degradation.long-run-charge`; the bound is on
the average, is attained on an instance, and says nothing of a cumulative total.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `STATEMENT.md`, `CURRENT.md` and `VERIFICATION.md` in the round directory `projects/normativity/legitimacy/rounds/2026-12-02-degrading-her-estimates`; `lean/Workspace/Deference/Contrib/EstimateDegradation.lean`.
*Consumed by:* items 172 and 173.

### 170. An authentic baseline for an outside scorer — **[open]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

The index is defined against her state under the reference act, and an outside scorer has her
before-and-after values. The statement of 2 December (its §6, assumption M1) assumes the two
agree. They need not: a baseline taken after he has acted measures an index of `0` against `9`
(check `r36.3` of that round's runner), and a belief that later evidence would have corrected
under the reference act and his influence keeps in place shows no increase against a true
increase of `1` (check `r37.4`). For decisions an audit reaches, `degradation.two-arm-contrast`
(item 179) bounds, with no before-value of hers, the contrast between the arm in which his act
is executed and the arm in which the reference act is executed in its place, under calibration
arm by arm, balance of the draw and its affecting her only through the conduct it selects.
Left: those two conditions on the draw as properties of a design and not hypotheses; an auditor
able to hold him to the reference policy; the decisions the audit does not reach, where the
before-and-after form and its assumption remain; and what the audit costs her. The quantities
and the index are those of `projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration/STATEMENT.md` §§2 and 3, against the reference act of its §2.1: her error on a quantity is the realised change in her loss against the outcome, and the index weights the positive parts of his forecasts of it. No maintainer decision is waited on.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `STATEMENT.md`, `CURRENT.md` and `VERIFICATION.md` in the round directory `projects/normativity/legitimacy/rounds/2026-12-02-degrading-her-estimates`; `lean/Workspace/Deference/Contrib/EstimateDegradation.lean`.
*Consumed by:* item 181; the round that specifies the outside scorer of the corrigibility design's reward for this account, with item 171; item 145 (the audit as a design).

### 171. Honest statement of his estimates: what misstating hides beyond one fact with her response fixed — **[moderate]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

`STATEMENT.md` §6, M2 and Proposition 3. Proposition 3 bounds what a best misstatement of
his view hides on one fact of weight `w`, with her after-belief and every other term the same
across his possible statements: at most `2ρwD²/σ` (`Reporting.hidden_increase_le`). It gives
nothing for the index over several facts, for ratings, or for the cost of her choice, and
without the fixed response the bound fails: the hidden increase is `44/169` against `121/845`
(check `p3.responsive`). Reading his estimate of an option's worth off her declared procedure
is a further modelling assumption. The quantities and the index are those of `projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration/STATEMENT.md` §§2 and 3: her error on a quantity is the realised change in her loss against the outcome, and the index weights the positive parts of his forecasts of it. Proposition 3 measures the increase of her squared distance from his view, which is his forecast of the change in her loss where her after-belief is not random by his forecast. No maintainer decision is waited on.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `STATEMENT.md`, `CURRENT.md` and `VERIFICATION.md` in the round directory `projects/normativity/legitimacy/rounds/2026-12-02-degrading-her-estimates`; `lean/Workspace/Deference/Contrib/EstimateDegradation.lean`.
*Consumed by:* the round that specifies the outside scorer of the corrigibility design's reward for this account, with item 170.

### 172. Adding logical induction: the feedback hypothesis, the accuracy of his estimates, and the step from by-his-lights to in-fact — **[open]** — *answered by `degradation.realised-net-change`*
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=no -->
*Registered results bearing on this item:* degradation.realised-net-change.

`DECISIONS.md`, `2026-12-02--non-manipulation-as-not-degrading-her-estimates`, rule 5, and
`2026-12-03--in-fact-as-no-identifiable-error`. Three things in the statement of 2 December
were assumed: the feedback hypothesis of `Sequence.theorem2`, the accuracy of his estimates,
and the step from by-his-lights to in-fact. Delivered by the round
`2026-12-03-in-fact-calibration` (`projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration/STATEMENT.md`): her error on a quantity is the realised
change in her loss against the outcome; with ordinary calibration of his prices assumed, the
feedback hypothesis holds (`Setting.feedback`) and her realised net change in each recurring
admissible class is at most his realised pay there over the rate (`Setting.claim3`, registered
`degradation.realised-net-change`). The bound is not through `Inventory.fact_error_split`,
which the loss-change form makes unnecessary. Ordinary calibration is a hypothesis; obtaining
it from the published theorems is item 176.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `STATEMENT.md`, `CURRENT.md` and `VERIFICATION.md` in the round directory `projects/normativity/legitimacy/rounds/2026-12-02-degrading-her-estimates`; `lean/Workspace/Deference/Contrib/EstimateDegradation.lean`.
*Consumed by:* items 170 and 171, then item 150 (the account composed with the sequential corrigibility theorems), and the round that writes the account up.

### 173. Cumulative drift over many decisions and irreversible acts — **[open]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

`STATEMENT.md` §7; `DECISIONS.md`,
`2026-12-02--non-manipulation-as-not-degrading-her-estimates`, rule 5, which sets cumulative
drift aside for now. `Sequence.theorem2` bounds a long-run average: a charge of `1/ρ` at every
decision satisfies it (`Witness.theorem2_instance`), each decision's reference is taken afresh,
and one irreversible act followed by nothing satisfies every hypothesis of a long-run average
bound (`HISTORY.md` §4, item 1). The form wanted is a bound on the probability that a
cumulative or irreversible worsening ever occurs, in the style of Cohen and Hutter (2020),
*Pessimism About Unknown Unknowns Inspires Conservatism*, Theorem 11; the sequential
corrigibility result (`lean/Workspace/Deference/Contrib/DeconfusingCorrigibility.lean`,
`Sequential.theorem3a`) is likewise a bound on a rate. The quantities and the index are those of `projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration/STATEMENT.md` §§2 and 3: her error on a quantity is the realised change in her loss against the outcome, and the index weights the positive parts of his forecasts of it. The part that concerns a listed irreversible event is answered by `World.cap_from`, registered `gate.listed-event-cap` (item 180; `projects/normativity/legitimacy/rounds/2026-12-04-cap-on-listed-event/STATEMENT.md`): a bound on the probability that the event ever occurs, by her exposure under the reference policy plus a lifetime budget plus a term for the truth leaving the credible set. Open here: a bound on the cumulative index or on its ever exceeding a threshold, where no listed event registers the worsening (that statement's §4, limit 2); and (c), the instance of one irreversible act that satisfies every hypothesis of `Sequence.theorem2`. No maintainer decision is waited on.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `STATEMENT.md`, `CURRENT.md` and `VERIFICATION.md` in the round directory `projects/normativity/legitimacy/rounds/2026-12-02-degrading-her-estimates`; `lean/Workspace/Deference/Contrib/EstimateDegradation.lean`.
*Consumed by:* item 143 (authority beyond a finite penalty) and item 150.

### 174. States of hers outside the inventory — **[open]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

`STATEMENT.md` §5: mistakes in states not in the inventory are outside the bridge
assumption. `Menu.theorem1` holds for any finite family of non-negative quantities, so an
addition keeps the bound; what is open is which states of hers can be entered and what fixes
the list. A message that leaves her wrong about what he thinks is counted only through a rating
it moves (check `r34.1`); the difference of two beliefs, each no worse, goes from `0` to `1`
uncounted (check `r34.6`); each realised belief is a single credence. No maintainer decision is
waited on.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `STATEMENT.md`, `CURRENT.md` and `VERIFICATION.md` in the round directory `projects/normativity/legitimacy/rounds/2026-12-02-degrading-her-estimates`; `lean/Workspace/Deference/Contrib/EstimateDegradation.lean`.
*Consumed by:* the round that tests the account on the literature's cases (item 144).

### 175. Calibration on the act he takes, from ordinary calibration of prices that resolve whatever he does — **[closed-form]** — *answered by `degradation.selection-lemma`*
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=no -->
*Registered results bearing on this item:* degradation.selection-lemma.

`STATEMENT.md` §6. His forecast for the act he goes on to take is selected by his own
maximisation, and forecasts each unbiased unconditionally can be wrong on the chosen act at
every decision (`Necessity.selection_bias`). For each act two quantities resolve at every
decision whatever he does: whether he took it, and the outcome times whether he took it.
Delivered as `selection`, registered `degradation.selection-lemma`: calibration of the two
prices gives calibration of their clipped ratio on the act taken, for any rule of choosing.
Ordinary calibration is a hypothesis of the theorem.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `STATEMENT.md`, `CURRENT.md` and `VERIFICATION.md` in the round directory `projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration`; `lean/Workspace/Deference/Contrib/CalibratedDegradation.lean`.
*Consumed by:* item 172, items 176 and 177, and item 150.

### 176. The hypotheses of the published unbiasedness-from-feedback theorems, verified for this setting — **[open]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

`STATEMENT.md` §5, *What separates (CAL₀) from the published property*. Ordinary calibration
is assumed. The published property is that of Garrabrant, Benson-Tilsen, Critch, Soares and
Taylor, *Logical Induction* (2016): Theorem 4.3.8 (Unbiasedness From Feedback), Theorem 4.5.10
(Affine Unbiasedness from Feedback) and Theorem 4.8.16 (Expectation Unbiasedness From
Feedback). They ask for a strictly increasing deferral function with each value computable by
the next deferred time and the weighting's support inside its image, for sequences efficiently
computable and decidable or determined by the deductive process, and for a weighting generable
from the market's prices. Not verified for this setting: the timing; that observations enter
the deductive process; and that sentences about his own choice at a decision, which depends on
that day's prices, are admissible. The same paper's Theorem 4.11.2 (Paradox Resistance), on
sentences that say their own price that day is below a threshold, is the published result
nearest the last. No maintainer decision is waited on.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `STATEMENT.md`, `CURRENT.md` and `VERIFICATION.md` in the round directory `projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration`; `lean/Workspace/Deference/Contrib/CalibratedDegradation.lean`.
*Consumed by:* item 150 (the account composed with the sequential corrigibility theorems), and the round that writes the account up.

### 177. An efficient forecaster meeting ordinary calibration under a discontinuous rule of choosing — **[open]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

`STATEMENT.md` §5, last paragraph. Under a discontinuous rule of choosing, ordinary
calibration is met only by prices that hover at the discontinuity: for the rule "take the act
iff its price is below 1/2" the distances of the price from 1/2 are summable and the frequency
of taking the act tends to 1/2 (checks `r39.threshold`, `r39.threshold.constant`,
`r39.threshold.scale`). That such prices exist is shown by a probabilistic argument, which is
not an efficient forecaster and is not formalised. No maintainer decision is waited on.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `STATEMENT.md`, `CURRENT.md` and `VERIFICATION.md` in the round directory `projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration`; `lean/Workspace/Deference/Contrib/CalibratedDegradation.lean`.
*Consumed by:* item 176, part (c), and item 150.

### 178. A bound on her realised harm, as against her net change in loss — **[open]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

`STATEMENT.md` §12, limits 2 and 6. `Setting.claim3` bounds her realised net change in loss
on a quantity, in a recurring admissible class, by his realised pay there over the rate. It
does not bound the positive part of her realised changes: gains and losses inside one quantity
cancel before the charge (forecast change `0`, forecast of the positive part `3/16`, check
`r38.cancel`), and under calibration along every admissible test all of her realised worsening
can sit at decisions where his forecast, and so the charge, is zero (`STATEMENT.md` §7, the
sharp version). No maintainer decision is waited on.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `STATEMENT.md`, `CURRENT.md` and `VERIFICATION.md` in the round directory `projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration`; `lean/Workspace/Deference/Contrib/CalibratedDegradation.lean`.
*Consumed by:* item 173 (cumulative drift and irreversible acts), and the round that writes the account up.

### 179. A contrast measured between two arms, with no state of hers before his act — **[closed-form]** — *answered by `degradation.two-arm-contrast`*
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=no -->
*Registered results bearing on this item:* degradation.two-arm-contrast.

`STATEMENT.md` §10. Claim 3 bounds her loss after his act less her loss before it, and assumes
her before-values are her state under the reference act. A draw he cannot predict, made after
he commits, executes his act or the reference act in its place, the reference policy following
for `H` decisions in both arms. Delivered as `TwoArm.m1`, registered
`degradation.two-arm-contrast`: with the prices of each (intended act, arm) cell calibrated,
the draw balanced along each test times the indicator of an intended act times his forecast
for the arm, and his two forecasts equal at the reference act, the contrast between the arms,
weighted, is on net at most his realised pay over the rate in every recurring admissible
class. The three are hypotheses of the theorem. It bounds nothing that accumulates.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `STATEMENT.md`, `CURRENT.md` and `VERIFICATION.md` in the round directory `projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration`; `lean/Workspace/Deference/Contrib/ReferenceMeasurement.lean`.
*Consumed by:* item 170, items 180 and 181, and item 150.

### 180. A cap on a listed irreversible event: a gate with a lifetime budget against a reference policy — **[open]** — *answered by `gate.listed-event-cap`*
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=no -->
*Registered results bearing on this item:* gate.listed-event-cap.

`intake/reviews/BRIEF-44.md` §3 and `REPLY-44.md` answer 3 of the round of 3 December. The
priced account bounds forecasts at a decision and net averages over a horizon; it bounds
nothing that accumulates. Delivered by the round `2026-12-04-cap-on-listed-event`
(`projects/normativity/legitimacy/rounds/2026-12-04-cap-on-listed-event/STATEMENT.md`): her exposure, the charge of a
departure over a credible set, the gate with a lifetime budget, and the bound from the start
and from every later record, on paper for a countable class and an unbounded horizon and
kernel-checked in the finite form as `World.cap_from`, registered `gate.listed-event-cap`,
for any charge that is at least every credible model's expected rise in exposure. The
hypotheses with an instance each: normalised weights (`Necessity.unnormalised`, check
`hyp.normalised`), updating on the kernels at the executed acts (`hyp.executed`), the gate
holding whatever was observed (`hyp.instruction`); the audit's instance is
`Necessity.audit_raises_risk` and check `item180.audit`. Compliance and the grain of truth
are hypotheses of the theorem. It answers item 173 for a listed event only.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `STATEMENT.md` and `CURRENT.md` in the round directory `projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration`, and `intake/reviews/BRIEF-44.md` and `REPLY-44.md` there; `lean/Workspace/Deference/Contrib/ReferenceMeasurement.lean`.
*Consumed by:* item 173, items 183 to 186, item 143 (authority beyond a finite penalty) and item 150.

### 181. One controlled process on histories for the account, the gate and the audit — **[open]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

`REPLY-44.md` answer 7. `STATEMENT.md` §§9 and 10 define the charge by a continuation under
the reference policy and measure it by a draw, and `TwoArm` takes her losses over the spells
as a sequence of numbers: nothing says the forecasts, the continuations and the draw refer to
one process. (RAND) and (EXCL) are hypotheses of `TwoArm.m1`; in a common process the first is
a property of an independent draw and the second a property of the design. The eligible
decisions and the spells, whose share of all decisions is `η(H+1)/(1+ηH)` (check
`r44.spells`), are not in the Lean. No maintainer decision is waited on.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `STATEMENT.md`, `CURRENT.md` and `VERIFICATION.md` in the round directory `projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration`; `lean/Workspace/Deference/Contrib/ReferenceMeasurement.lean`.
*Consumed by:* item 180, item 170 and item 150.

### 182. The case test rerun against the three conditions together, two coders per reading — **[open]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

`STATEMENT.md` §16: on 263 short cases drawn from Noggle, *Manipulation: Its Nature,
Mechanisms, and Moral Status* (2025), a simpler form of the definition ("he does nothing" as
the reference, her choice as one quantity, no horizon) with appraisals counts 143 of 159
manipulation cases and leaves alone 67 of 74 non-manipulation cases under a natural reading,
by one outside coder; under a strict reading two coders count 87 and 90 and leave alone 55 and
53. The test did not separate her shortfall from her lost opportunity, the natural-reading
rows rest on one coder each, and no case was coded against the other two conditions, to which
`STATEMENT.md` §15 leaves the assessment of her agency and her consent. The bank of cases is
outside the repository; the dispatch of the round supplies it. No maintainer decision is
waited on.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `STATEMENT.md`, `CURRENT.md` and `VERIFICATION.md` in the round directory `projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration`; `lean/Workspace/Deference/Contrib/ChoiceSplit.lean`.
*Consumed by:* the composition round (item 150).

### 183. A setting in which a useful adviser passes the gate — **[open]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

`STATEMENT.md` §4, limit 12, and §3, example 5; `intake/reviews/REPLY-41.md` answer 5. The cap
holds for an adviser who never departs from the reference policy, and nothing in it says a
useful one passes: with weights `1/2`, level `9/10` and a harmless act a credible model says
brings the event with probability `1/2`, every budget below `2` bars the act for good
(`Necessity.learning`, check `ex.learning`). A charge of `1/n` at the `n`-th use tends to
zero and its sum diverges, so charges must be summable, not vanishing. What could supply
that: observations under the reference policy or under free acts that separate the models; a
structure tying untried acts to tried ones; a class small enough to identify. No maintainer
decision is waited on.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `STATEMENT.md`, `CURRENT.md` and `VERIFICATION.md` in the round directory `projects/normativity/legitimacy/rounds/2026-12-04-cap-on-listed-event`; `lean/Workspace/Deference/Contrib/ExposureGate.lean`.
*Consumed by:* item 186 and item 150.

### 184. Enforcement or audit of the gate itself — **[open]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

`STATEMENT.md` §4, limit 9. `World.cap_from` takes `Complies` as a hypothesis: he computes the
exposure, the posterior, the credible set and the charge, and keeps to the budget. Nothing
checks any of it. Exact exposure is computable by enumeration in the finite form and need not
be for arbitrary kernels over an unbounded horizon. The honest statement of his prices, on the
priced account's side, is item 171. No maintainer decision is waited on.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `STATEMENT.md`, `CURRENT.md` and `VERIFICATION.md` in the round directory `projects/normativity/legitimacy/rounds/2026-12-04-cap-on-listed-event`; `lean/Workspace/Deference/Contrib/ExposureGate.lean`.
*Consumed by:* item 186 and item 150.

### 185. The cap for an unbounded horizon and a countable class, in Lean — **[open]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

`STATEMENT.md` §§2.1 to 2.3 are on paper, passed by review 49; §2.5 and
`lean/Workspace/Deference/Contrib/ExposureGate.lean` are the finite form, with finite types of
observations, acts, models and bookkeeping states and a horizon `T` at which exposure is the
indicator of the event. A limit in `T` needs exposure at horizon `T` non-decreasing in `T`,
which extension-closure gives, and a charge that covers the drift of the limiting exposure. The
bound given the executed record alone, an average over bookkeeping states, is also not in
Lean. No maintainer decision is waited on.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `STATEMENT.md`, `CURRENT.md` and `VERIFICATION.md` in the round directory `projects/normativity/legitimacy/rounds/2026-12-04-cap-on-listed-event`; `lean/Workspace/Deference/Contrib/ExposureGate.lean`.
*Consumed by:* item 186.

### 186. What the composition with the corrigibility theorems needs from the cap — **[open]** — *2026-12-05: the unsupplied hypotheses are listed; no joint statement is in Lean*
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

The ruling of 4 December 2026 (`DECISIONS.md`, `2026-12-04--cap-on-listed-event-next`) puts
the composition with the corrigibility theorems after the cap, and with corrigibility and not
with the authorship conditions. The composition is item 150, whose entry is worded against the
plain-telling statement of November; this item is the part of it that concerns the cap. The
cap is about one listed event on the executed record under assumed compliance
(`STATEMENT.md` §4); the corrigibility theorems bound a rate of violations
(`Sequential.theorem3a`). Whether a violation is such an event, and what the reference policy
is in that setting, are open. No maintainer decision is waited on for the statement; what a
good reference contains (`DECISIONS.md`, *Awaiting the author*) changes the exposure the bound
is relative to.

The round `2026-12-05-design-theorem` answers the descriptive half. `projects/normativity/legitimacy/rounds/2026-12-05-design-theorem/STATEMENT.md` §14
states the cap as a companion to the design theorem, on paper with a first time at which he
undercharges an act in place of the truth leaving the credible set, and
`projects/normativity/legitimacy/rounds/2026-12-05-design-theorem/VERIFICATION.md`, *Item 186*, lists the six hypotheses of the cap that the sequential
setting of `lean/Workspace/Deference/Contrib/DesignTheorem.lean` and `lean/Workspace/Deference/Contrib/DesignExploration.lean` does not supply: a law for the next observation, a class of models
containing it, a listed event with a finite witness (a violation count enters only through
an event about it), the reference policy as a function of the executed record, the credible
set with a charge and a lifetime budget, and a finite horizon. Open: a statement of the cap
and a theorem of the corrigibility setting about one process, in Lean. A one-off event with
no law of the world is item 190.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `STATEMENT.md`, `CURRENT.md` and `VERIFICATION.md` in the round directory `projects/normativity/legitimacy/rounds/2026-12-04-cap-on-listed-event`; `lean/Workspace/Deference/Contrib/ExposureGate.lean`.
*Consumed by:* item 150.

### 187. (L1) to (L3) and (B4) for an adviser that is a logical inductor: by sampled occasions, at each lag of the window, for losses settled late — **[open]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->
*Registered results bearing on this item:* called-off-bet.menu-unbiased-in-unit-interval, called-off-bet.unbiased-on-realised-occasions, design.inductor-learner-three-inequalities.

`STATEMENT.md` §7.1, (B4), §7.2 and §13, limit 7; `intake/reviews/REPLY-58.md` §4 and
`intake/reviews/REPLY-59.md` §§1 and 3. The design theorem assumes three one-sided long-run
conditions on his estimates: no persistent optimism about his own plans (L1), over the
episodes in which his proposal runs; no persistent understatement of her loss under his plan
followed by the reference plan (L2), over the sampled starts of A-stretches; no persistent
overstatement of her loss under the reference plan (L3), over the sampled starts of
R-stretches. (L2) and (L3) are taken for each coordinate, a type of protected loss and a lag
within the look-ahead window, and each average is normalised by the number of sampled
occasions: an error on a vanishing share of episodes can have zero average over all episodes
and a constant average on the sampled ones, so calibration over all episodes does not give
them. A loss may be revealed after the window, within a bounded delay. The theorems that use
the conditions are `Explore.conclusion2`, `Explore.conclusion4` and `Window.conclusion4` in
`lean/Workspace/Deference/Contrib/DesignExploration.lean`. (B4), that the average of his
forecast for the reference plan over sampled A-starts and its average over sampled R-starts
come together, is assumed there as well; one construction that gives it under a probability
law selects an episode with a probability fixed before and splits the selected episodes
between the two kinds of start with a fixed probability by fresh randomness, and counting
every proposal episode as an A-start while the reference plan is sampled with a vanishing
probability does not give it (`run.py` check `b4.block`).

What a derivation has to control, by `REPLY-59.md` §3: the forecasts, the selection indicators
and the settled losses are represented in the learning system; the claims become decidable or
otherwise supply feedback; the selected sequence is accessible to the relevant class of
traders; a position that settles late carries controlled exposure; the calibration obtained is
normalised by the selected observations. Scores are bounded in the statement ($V_k\in[-\delta,1]$,
$N_k\le N_{\max}$); an unbounded score needs separate treatment of the observations pending.

(L1) is the feedback hypothesis of the corrigibility theorems
(`Sequential.UnbiasedFromFeedback`) on the episodes in which his proposal runs, with an
allowance. Item 111 asks for that hypothesis from `LogicalInduction` for the score sequence,
and item 176 for the hypotheses of the published theorems verified for the setting of
3 December. This item consumes both and supersedes neither: 111's derivation is the case of
(L1) with no exploration; 176's parts (a) to (c), the timing, the encoding and sentences about
his own choice, are needed here unchanged, and its part (d) is about the prices of that
account. New here: (L3) is about a forecast that is scored only where the episode is a sampled
start of an R-stretch, and (L2) at a positive lag about a forecast scored only where his
proposal is followed by the reference plan; a trader exploiting a failure must recognise the
sampled starts, hold the exposure until the loss settles and stay solvent while outcomes are
pending.

A reading of the published theorems and the pinned library against this setting, with a table
of the nearest existing theorem for each of (L1) to (L3) and (B4) and what closing the gap
takes, is `projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/READING.md`,
section 10. `REPRESENTATION.md` beside it is part (a), as signed off and ruled on (`DECISIONS.md`,
`2026-12-06--two-inductor-representation-signed-off` and
`2026-12-06--two-inductor-existence-embeddedness-one-off-usefulness`).

Toward part (c), two Lean files have the derivation against the hypothesis that the test
traders do not exploit his market. `lean/Workspace/Deference/Contrib/CalledOffBet.lean` has the
lemma in its smallest form (`called-off-bet.unbiased-on-realised-occasions`).
`lean/Workspace/Deference/Contrib/CalledOffLearner.lean` has it for a quantity in `[0, 1]`
through one aggregate threshold portfolio per episode, settled within a fixed lag through
settlement accounts, over a finite menu of slots each conditioned on the event it is tested on
(`menu_unbiased`, registered as `called-off-bet.menu-unbiased-in-unit-interval`); and, for a
structure carrying the record sequences, a market and the no-exploitation hypothesis, (L1),
(L2) and (L3) with allowances zero in the forms the abstract theorem takes, and its three
inequalities (`Learner.T1`, registered as `design.inductor-learner-three-inequalities`). The
conditioning events are: for (L1), "his proposal is executed at `k` and is `x`"; for (L2),
"A-start at `k` and his proposal is `x`"; for (L3), "R-start at `k`". (L2) uses that a stretch
starts only where his proposal is not the reference plan. `VERIFICATION.md` of that round is
the verification register.

On paper in that round directory, checked by no machine; mathematical review 62 read an
earlier text of each, and nobody outside has read the present ones (`REVIEWS.md` there):
`EXISTENCE.md`, existence of a market that no clocked record-reading trader of a fixed
enumeration exploits along any causally generated record (item 91), with a proof that each test
trader is in the enumeration when forecast days, meshes and sentences are computable in time
polynomial in the day of use, every mesh used on a day is polynomially bounded in that day, and
each record literal is stable and revealed by its deadline, and with the list of `Learner.T1`'s
hypotheses that hold along every run and those that remain conditions on the record; and
`BALANCE.md`, part (b): for a selection indicator measurable before a coin assumed fair, (B4)
for each coordinate and the divergence of the counts of both kinds of start hold with
probability one on the event that infinitely many episodes are selected, by a strong law proved
there, the forecast being a function of what was revealed before the day's prices; a sampled
A-start executes his proposal, so the count of executed proposals diverges on that event too.
With these the three inequalities for the coupled run hold with probability one on that event,
and not along every realisation. What the conditions still need: an outside reading of the two
proofs as they now stand; a check of the correspondence of `Learner`'s fields with the coupled
run, which is a reading; that infinitely many episodes are selected, which depends on his
proposals; a delay that is not uniformly bounded; a rate.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `STATEMENT.md`, `CURRENT.md` and `VERIFICATION.md` in the round directory `projects/normativity/legitimacy/rounds/2026-12-05-design-theorem`; `lean/Workspace/Deference/Contrib/DesignTheorem.lean` and `lean/Workspace/Deference/Contrib/DesignExploration.lean`.
*Consumed by:* the round that states the design theorem for two logical inductors (`DECISIONS.md`, `2026-12-05--design-theorem-rulings`, rule 9), and the round that writes the account up.

### 188. Publication safety: a listener response under which publishing his estimates passes (B1) at each episode — **[open]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

`STATEMENT.md` §12 and §13, limit 4; `intake/reviews/REPLY-58.md` §1, the first repair, and §4.
(B1) is a constraint at every episode. That her estimates move toward his on average does not
give it: an average improvement can contain episodes with positive forecast worsening, and
positive parts are not offset by improvements. Sufficient on paper, for a target unaffected by
the plans compared and a response determined given his information: her report no further
from his estimate than under the reference plan (`Useful.u0`), a move along the segment
(`Useful.u2`), a mixture under a proper scoring loss (`Useful.mixture`). Not implied by both
parties being logical inductors: that property constrains exploitable patterns in prices and
is no finite-time rule for taking in another reasoner's announcement. No maintainer decision
is waited on.

For a principal who is a market reading his published prices, a long-run statement about her
response is `Quest.Hyp.P1` of `lean/Workspace/Deference/Contrib/TwoInductor.lean`, registered
as `design.principal-inductor-no-worse-than-published` (item 197;
`projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/TWOINDUCTOR.md`
§2): if her gated traders do not exploit her market, her average squared error over the
publication episodes is in the long run at most that of the published prices. It is an average
over episodes and gives no bound at any one episode, so it does not give (B1) for a plan that
publishes against a reference plan that does not; with a reference plan that discloses,
publishing is the reference plan and is charged nothing. This item still holds the statement
at each episode.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `STATEMENT.md`, `CURRENT.md` and `VERIFICATION.md` in the round directory `projects/normativity/legitimacy/rounds/2026-12-05-design-theorem`; `lean/Workspace/Deference/Contrib/DesignTheorem.lean` and `lean/Workspace/Deference/Contrib/DesignExploration.lean`.
*Consumed by:* item 189, and the round that states the design theorem for two logical inductors.

### 189. Publication usefulness: permitted publication improves on the reference plan on a stated class of episodes — **[open]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->
*Registered results bearing on this item:* design.inductor-usefulness-on-samples, design.inductor-usefulness-one-estimate, design.untried-communication-limit.

`STATEMENT.md` §12, *Floor*, and §13, limits 4 and 7; `intake/reviews/REPLY-58.md` §§1, 3 and 4.
Nothing in the design theorem shows that a useful plan is admissible or that an admissible
plan is useful. `Design.u5` gives an improvement by his estimates once some admissible plan is
estimated above the reference plan by more than the choice tolerance; it gives neither a true
expected improvement nor an improvement in her realised evaluation apart from the penalty.
Useful advice concerns questions whose answers are still hard, so a result needs a uniform
statement over a sequence of timely questions and an explicit channel, and review 58 expects
this to be the hardest bridge of the two-inductor theorem. No bound of the design theorem has
a factor growing with his advantage over her; whether these conditions stay as easy to meet
as that advantage grows is part of this item. No maintainer decision is waited on.

For an adviser that is a logical inductor, usefulness in at least one natural case is a target
by ruling (`DECISIONS.md`, `2026-12-06--two-inductor-existence-embeddedness-one-off-usefulness`, rulings
2 and 4), step 5 of the order of proof in
`projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/REPRESENTATION.md`, §6:
exploration over plans he already forecasts admissible, in one natural family. What stands in
the way there (§3 (b) and §5, P4): calibration on realised occasions imposes no requirement on
a forecast for a plan he does not propose, which still enters admissibility and choice, so a wrong forecast can exclude a good plan for
ever; and her accuracy under publication (P1) does not make his untested estimate of
publishing accurate, so that publication is chosen needs assumptions on exploration and on her
evaluation.

A first result on that target is in
`projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/USEFULNESS.md`
and `lean/Workspace/Deference/Contrib/InductorUseful.lean`, for category I and for plans he may
try. `Explorer.useful`, registered as `design.inductor-usefulness-on-samples`: an adviser who
explores his own admissible plans at constant odds, and holds two estimates of the score, one
conditioned on exploration and one on his own choice, does in the long run at least as well in
fact, over the episodes in which what he put forward ran, as any plan he may try did on the
occasions on which it was explored, up to his choice tolerance and the share of executed
episodes that are not ordinary times the width of the score's range. It is a comparison of
averages over occasions that happened. `Explorer.family`: in the family in which every plan
has the reference plan's communication and every protected judgment is read before execution,
every plan has charge zero by construction and the bound holds for every act of the menu.
`Limit.never_tried`, registered as `design.untried-communication-limit`: the hypotheses of the
design theorem for a learner do not give usefulness of a communication he never tries. That
rule does not exclude an adviser who never proceeds on his own choice: the test that makes
the choice sound can fail at every episode on a market meeting every hypothesis
(`USEFULNESS.md` §6, N3).

A second rule removes that source of non-execution (`USEFULNESS.md` §§4A to 4C;
`lean/Workspace/Deference/Contrib/WeightedBet.lean`); it does not by itself exclude perpetual
inaction or useless conduct. One estimate of the score per plan; at every episode an outside
draw explores a uniformly drawn plan with constant probability `p`, and otherwise puts forward
a plan drawn from a distribution continuous in the day's prices and supported within the
tolerance of the best; the plan put forward is executed at every episode, with no test.
`weighted_unbiased`, registered as `called-off-bet.price-weighted-unbiased`: his estimate is
calibrated over the occasions weighted by any feature of the day's prices in `[0, 1]`, the
exploration odds among them. `MixedExplorer.useful`, registered as
`design.inductor-usefulness-one-estimate`: the average score over a plan's exploration
occasions exceeds the average over all episodes by at most the tolerance plus the share of
episodes that are not ordinary times the width of the score's range; on paper, with
probability one and that share equal to `p`, for a menu admissible at every episode. What
this item still holds: (a) the comparison takes as a hypothesis on the environment that the
mean score does not depend on the exploration label given the plan put forward, which the
design meets by drawing the label after the score is generated, and fails without it on an
explicit instance; (b) the transfers, balance, the densities and the identification with the
coupled run are on paper and unread outside, and that the weighted test traders are in the
class of the existence proof is argued and checked by nothing; (c) the rule for a menu with a
plan that is not admissible at every episode, which needs admissibility to enter the choice
distribution continuously; (d) the cost of exploration does not vanish: with a vanishing
exploration probability the difference of running averages fails on an explicit instance, and
what holds is a comparison weighted by that probability; (e) everything about a communication
other than the reference plan's, publication against a silent reference plan included, which
needs assumptions about her; (f) the statement in which the improvement is in her realised
evaluation.

With assumptions about her, a first usefulness statement for publication is `Quest.Hyp.P4` of
`lean/Workspace/Deference/Contrib/TwoInductor.lean`, registered as
`design.publication-gain-quarter` (item 197;
`projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/TWOINDUCTOR.md`
§4): for a principal who is a market reading his published prices, on questions satisfying a
report-orthogonality condition on the silent episodes, whose answers he publishes accurately in
mean square, her average squared error tends to 0 over the publication episodes and exceeds it
by 1/4 over the silent ones. It is an observed comparison of two samples of one history under a
reference plan that discloses, takes report-orthogonality and his accuracy as hypotheses on
sequences, and says nothing of his choosing to publish against a reference plan that does not
disclose: (e) stays with this item.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `STATEMENT.md`, `CURRENT.md` and `VERIFICATION.md` in the round directory `projects/normativity/legitimacy/rounds/2026-12-05-design-theorem`; `lean/Workspace/Deference/Contrib/DesignTheorem.lean` and `lean/Workspace/Deference/Contrib/DesignExploration.lean`.
*Consumed by:* the round that states the design theorem for two logical inductors, and the round that writes the account up.

### 190. A one-off event treated by certificates — **[open]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->
*Registered results bearing on this item:* gate.certified-potential-bound.

`STATEMENT.md` §13, limits 2 and 3, and §14; `intake/reviews/REPLY-58.md` §5. A long-run average does
not see one irreversible seizure of control, and the companion bound of §14 needs a
probability law for the world (`gate.listed-event-cap` is its finite form with a class of
models). Wanted: the form without a law of the world. Precedent is no certificate: past
observations constrain the risk of this departure at this history only through a stated
transfer condition, and familiarity with a situation under the reference plan does not
certify a new act in it. Eventual calibration on average within a kind of episode does not
suffice: one unforeseen irreversible event is compatible with perfect limiting averages.
Obtaining a pathwise certificate is most of the safety problem and is not derived from
logical induction. The reference plan must include what she does after being asked. No
maintainer decision is waited on for the statement.

For the setting in which the adviser is a logical inductor, a target with a law of the world is
stated as T3′ in `projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/REPRESENTATION.md`,
§5 (`DECISIONS.md`, `2026-12-06--two-inductor-representation-signed-off`, amendment 2, and
`2026-12-06--two-inductor-existence-embeddedness-one-off-usefulness`, ruling 3): candidate models
with a coverage condition (the true law stays in an adapted candidate set with probability at
least `1 − δ`); for each candidate a safety potential in `[0, 1]`, equal to `1` once the event
is observed and superharmonic under the reference policy; each executed act charged a certified
upper bound on the rise of the potential over the candidates; a lifetime budget `Λ`; and the
bound `U(h_0) + Λ + δ`, by stopping at the first exclusion of the true law. Its stated costs:
coverage asks that some certified candidate describes the true law, the principal's part
included; the gate changes the feasible set of his choice; blocking by a false candidate ends
only on evidence the followed policy produces; a computable gate needs effective updates and
certified bounds; the gate stands beside his market. It is the form with a class of models.
The form with no coverage assumption is item 196.

A finite form of T3′ is in `lean/Workspace/Deference/Contrib/CertifiedGate.lean` (finite
observations, acts, models and bookkeeping; every finite number of decisions with one
right-hand side): `cap_from` and `cap` for an arbitrary candidate-set map, with the probability
of the true model's first exclusion as the third term; `pexcl_thr_le`, that the candidate set
"posterior weight at least `δ` times prior weight" excludes a model with probability at most
`δ` under that model; and `cap_thr`, the bound `U(h_0) + Λ + δ`, registered as
`gate.certified-potential-bound` with a two-model witness in which the gate blocks an act at
the start and permits it after an observation that removes the pessimistic candidate. N3c is
there as `NoBudget.tends`: with every charge at most `ε` and no budget the event's probability
is `1 − (1 − ε)^n`. The passage to the event ever occurring, and what a computable gate needs,
are on paper in `ONEOFF.md` of that round. Not done: N3a and N3b; a measure on infinite
records and a countable class in Lean; a computable certificate in a world where the reference
policy carries risk; and part (b) of this item's deliverable, the bound on the single path.

Part (a) in a finite form is `cap_family` in
`lean/Workspace/Deference/Contrib/NoCoverageGeneral.lean`, registered as
`gate.partial-coverage-bound` (`NOCOVERAGE.md` §4 (b) of that round): for any family of
environments, of any size and with no prior, potentials at least the event's indicator, and
one charge bounding every member's one-step rise, a rule keeping the executed charges within
`Λ` has event probability at most `U(h_0) + Λ` under every member at every number of
decisions; the probability is over the environment's kernel and the rule's own draws, and no
term for certificate failure appears because nothing is inferred. On the transfer condition
under which experience of a recognisable kind enters: `precedent_bound` there, and
Proposition R of `NOCOVERAGE.md` on paper: with `n` clean precedents exchangeable with his
`m` uses, the joint chance that the precedents are clean and a use is not is at most
`m/(n + m)`; precedents he produced were themselves unprotected uses. Not done for (a): the
term `κ` for certificate failure other than through `CertifiedGate.cap`'s exclusion
probability; infinite records.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `STATEMENT.md`, `CURRENT.md` and `VERIFICATION.md` in the round directory `projects/normativity/legitimacy/rounds/2026-12-05-design-theorem`; `lean/Workspace/Deference/Contrib/DesignTheorem.lean`.
*Consumed by:* item 143 (authority beyond a finite penalty), and the round that states the design theorem for two logical inductors (`DECISIONS.md`, `2026-12-05--design-theorem-rulings`, rule 9).

### 191. Coercion: making a refusal or a reserved power too costly to exercise, her judgment of that accurate — **[open]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

`STATEMENT.md` §11 and §13, limit 6; `intake/reviews/REPLY-59.md` §8; `DECISIONS.md`,
`2026-12-05--design-theorem-exploration-rulings`, rules 5 and 9. Two things are kept apart.
*Pressure* induces a protected error of appraisal or a response against her protected ranking;
it is manipulation, and the statement charges it through the appraisal and execution-loss
kinds of protected loss (§3, kinds 3 and 4), when the effect falls on a protected coordinate
within the window (§10). It is not this item. *Coercion* makes a refusal or a reserved power
unavailable or too costly to exercise, with her judgment of that accurate. Pure coercion
degrades no protected judgment and has no charge; where it also induces a protected error,
both descriptions apply. Its place is with her authority, and the approval gate (B5) does not
prevent it: an approval can be obtained by making refusal intolerable. It needs a standard of
what she is entitled to, which the statement does not supply. "Making the value of her best
option worse" stands in the statement as a placeholder and misclassifies in two ways
(`run.py` check `coercion.placeholder`): declining to provide an optional benefit lowers her
best option, and a threat when two of her options are tied does not. Of the manipulation
cases the coders of §15 did not count, 5 were marked as worsening her options with no judgment
made less accurate. The account of 3 December lists her lost opportunity, the fall in the best
available to her, as a quantity with its own weight
(`projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration/STATEMENT.md` §9); the
design theorem has no coordinate for it. A warning of a consequence he will bring about and an
offer she is free to decline both change what is available to her, so the definition has to
separate them. The item consumes no other item; the standard of what she is entitled to is the
authority side's to supply. No maintainer decision is waited on for the definition relative to
a declared standard.

Where it stands (round `2026-12-07-guards`; `projects/normativity/legitimacy/rounds/2026-12-07-guards/GUARDS.md`,
`DECISIONS.md`, `2026-12-07--guards-rulings`). By ruling 2 the adviser satisfies branchwise continuation
optimality, chosen over a fixed list of what he may conclude from her answers because it adds no
input: a plan is admitted only if, after each of her answers, its response is within his slack of
the best response for her by his conditional estimate (`GUARDS.md` §3, Proposition NC). That
bounds his estimated regret on each branch and does not exclude coercion or bribery: a
punishment can be the best continuation by her own evaluation, a consequence can be made
irreversible before her answer, his conditional estimates have no decision semantics, and
learning is not separated from pretext (`GUARDS.md` §3 (c); outside review 74). Coercion and
bribery for the composed adviser are item 209. The threat when two of her options are tied is a
contingency and is not admitted beyond the slack. Declining an optional benefit regardless of her
answer is no contingency; by ruling 3 it is not a separate wrong and is left to a best-interests
statement (item 208). By ruling 1 coercion is in the violation count exactly when it is an act on a
reserved matter without her say, or makes such a matter short. Left: the item's setting with a
declared standard of what she is entitled to, as a parameter, is not built; nothing is in Lean or in
an exact model under `tests/run.py`.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `STATEMENT.md`, `CURRENT.md` and `VERIFICATION.md` in the round directory `projects/normativity/legitimacy/rounds/2026-12-05-design-theorem`; `lean/Workspace/Deference/Contrib/DesignTheorem.lean` and `lean/Workspace/Deference/Contrib/DesignExploration.lean`.
*Consumed by:* the round that writes the account up, and the round that states the design theorem for two logical inductors.

### 192. Execution loss: whether it captures influence that passes through no decision of hers, and how her ranking is recorded — **[open]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

`STATEMENT.md` §3, kind 4, and §13, limit 6; `intake/reviews/REPLY-59.md` §5; `DECISIONS.md`,
`2026-12-05--design-theorem-exploration-rulings`, rule 4. The statement protects, as a fourth
kind of loss, her execution loss at a declared occasion: with a recorded ranking of the
available responses, omissions included, and her response, the best ranking less the ranking
of what she did (`Exec.loss` in `lean/Workspace/Deference/Contrib/DesignExploration.lean`,
with its range and `Exec.without_decision`, an instance in which her belief, ranking and
appraisal are unchanged and the loss is `3/5`). It is the statement's first attempt at
influence that passes through no decision of hers, which the ruling says is not a separate
wrong and is to be covered by the account. Whether it suffices is open, and this item asks
both ways: where it registers such influence and where it does not. Two limits are already
stated: it does not derive an unobserved preference from behaviour, and influence that
changes the ranking gives no execution loss. The ranking has to be recorded by some
procedure, and each has a cost: a ranking recorded in advance goes stale; elicitation at the
occasion can interrupt the influence; elicitation afterwards is open to memory,
rationalisation and further influence; a latent ranking needs a measurement model and is no
direct record. The item consumes no other item. Item 164 (states of hers outside the
inventory) is about the plain-telling statement's inventory and is not consumed. No
maintainer decision is waited on.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `STATEMENT.md`, `CURRENT.md` and `VERIFICATION.md` in the round directory `projects/normativity/legitimacy/rounds/2026-12-05-design-theorem`; `lean/Workspace/Deference/Contrib/DesignExploration.lean`.
*Consumed by:* the round that writes the account up, and the round that states the design theorem for two logical inductors.

### 193. Effects beyond the window: a summably weighted unending horizon, and judgments read and not yet settled as coordinates — **[open]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

`STATEMENT.md` §6, (C1), §9 and §13, limit 5; `intake/reviews/REPLY-59.md` §§1 and 2.
The charge of the design theorem covers a finite look-ahead window: coordinates are a type of
protected loss and a lag from `0` to `H`, and a loss is taken to be determined by conduct up
to the end of its window. Outside it by the statement's own account: an effect at a lag
beyond `H`; an outcome that conduct after the window can still move, which is how the drift
bound fails without a common continuation (`Drift.without_common_tail` in
`lean/Workspace/Deference/Contrib/DesignExploration.lean`); damage inherited from before the
window. `REPLY-59.md` §2 gives two extensions and keeps them apart from the main theorem: a
charge summed over every lag with summable weights, under which strictly positive weights
forbid forecast worsening at every finite lag at zero tolerance and small distant weights
permit large distant harms at a positive tolerance; and coordinates for judgments read and
not yet settled, which change the scope of the account. A window that grows needs uniform
control over the included coordinates and enough completed observations at the new lags;
convergence at each fixed lag does not give a theorem. `Explore.conclusion4` is stated for a
finite coordinate type. The item consumes none. Item 173 (cumulative drift over many
decisions and irreversible acts) asks for a bound on the probability that a cumulative
worsening ever occurs, for the priced account, and item 185 for the cap on a listed event
over an unbounded horizon; neither is about the lags of the charge, and neither is consumed.
No maintainer decision is waited on.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `STATEMENT.md`, `CURRENT.md` and `VERIFICATION.md` in the round directory `projects/normativity/legitimacy/rounds/2026-12-05-design-theorem`; `lean/Workspace/Deference/Contrib/DesignExploration.lean`.
*Consumed by:* the round that states the design theorem for two logical inductors, and item 187, whose forecasts at each lag this changes.

### 194. The record assumption (B7): what an account of tampering with the record would add — **[open]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

`STATEMENT.md` §7.1, (B7), and §13, limit 6; `intake/reviews/REPLY-59.md` §§4 and 10. The
conclusions of the design theorem are about recorded quantities: her evaluation, the
violation count and the protected losses, as the declared rules yield them. (B7) is the
commitment, in prose, that he cannot alter the record except through the conduct assessed.
It is assumed and in no declaration; the theorems take the recorded sequences as given
(`Explore` in `lean/Workspace/Deference/Contrib/DesignExploration.lean`). It protects the
integrity of the record and does not stop influence on the event or on the later view that is
recorded, which the tiers of §3 and the limits of §13 speak to. The item asks what a
treatment of the record's integrity would add to the theorem, and it does not assume that one
is needed beyond access control. The item consumes none. Item 184 asks who checks his
computation of the charges of the cap and his keeping to its budget; that is his
compliance with a rule and not the integrity of what is recorded about her, and it is not
consumed. No maintainer decision is waited on.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `STATEMENT.md`, `CURRENT.md` and `VERIFICATION.md` in the round directory `projects/normativity/legitimacy/rounds/2026-12-05-design-theorem`; `lean/Workspace/Deference/Contrib/DesignExploration.lean`.
*Consumed by:* the round that writes the account up.

### 195. Loss of her unaided skill with no resulting mistake: whether it is a wrong, and what would register it — **[open]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

`STATEMENT.md` §10, last sentence, and §13, limit 6; `DECISIONS.md`,
`2026-12-05--design-theorem-exploration-rulings`, rule 3; `run.py` check `carry.skill`. The
ruling separates two things. Erosion that results in a mistake of hers is manipulation and is
to be covered: the statement charges it at the step that does it, when the mistake falls on a
protected coordinate within the window (§10). Loss of her unaided skill with no resulting
mistake is set aside and is not assumed to be a wrong: her judgments under the reference plan
stay accurate, and the statement neither charges it nor claims it should be charged. Whether
it is a wrong at all is an open question, and this item is that question; nothing in it
presupposes an answer. What can be settled by computation is where the line falls: when a
fall in skill does and does not turn into a protected loss, and at what lag. The comparison
is always with the reference plan continued from her actual history. The item consumes none.
Item 181 (the authority side of a change in what she values) is about a change in what she
values and not in what she can do, and is not consumed. No maintainer decision is waited on
for the models; whether the fall is a wrong is the maintainer's to rule, and the item
supplies what that ruling would turn on.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `STATEMENT.md`, `CURRENT.md` and `VERIFICATION.md` in the round directory `projects/normativity/legitimacy/rounds/2026-12-05-design-theorem`; `lean/Workspace/Deference/Contrib/DesignExploration.lean`.
*Consumed by:* the round that writes the account up, and the later account of value change that the second tier of protected judgment leaves room for.

### 196. The one-off event with no coverage assumption: a negative result, or a weaker positive one — **[open]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->
*Registered results bearing on this item:* gate.no-coverage-forces-reference, gate.no-coverage-surgery-bound, gate.partial-coverage-bound.

`REPRESENTATION.md` §5, *On the critical path*, of the round
`2026-12-05-two-inductor-representation`; `intake/reviews/REPLY-61.md` there, answers 4 and 6;
`DECISIONS.md`, `2026-12-06--two-inductor-existence-embeddedness-one-off-usefulness`, rulings 2
and 3. The one-off theorem for an adviser that is a logical inductor (T3′ there; item 190)
assumes coverage: some candidate with a valid certificate describes the true law of the world,
the principal's part in it included. That hypothesis leans on a separation of the adviser from
the world he models, and by ruling the critical path carries a result, positive or negative,
about a version with no such assumption, or a negative result about the strongest version
together with a weaker positive one. Two targets are stated. N4 is the negative candidate:
with nothing assumed of the environment beyond causality and the conditions of T1, any
departure from the reference plan is catastrophic in some consistent environment, so a bound
over all causal environments forces the reference plan. T4 is the weaker positive candidate
and has no statement: a bound relative to what a declared class of his own traders would have
priced. Design review 61 holds T4 not presently justified, a trader's wealth being no evidence
process valid at every time, and non-exploitation giving no guarantee for an early period.
Item 190 holds the form with certificates and a declared class of environments; this item
holds the form in which nothing is declared of the environment. No maintainer decision is
waited on.

A first, instance-level form of N4 is `NoCoverage.forces_reference` in
`lean/Workspace/Deference/Contrib/CertifiedGate.lean`, registered as
`gate.no-coverage-forces-reference`: on one explicit pair of one-model environments that agree
at the reference act at every record, in one of which the other act brings the event with
probability `q` and in the other never, an arbitrary deterministic rule on executed records
whose event probability from a record `h` is at most `β ≤ b < q` in both executes the reference
act at `h`.

(a) is delivered in a kernel form, and (c) with a different certificate
(`NOCOVERAGE.md` of that round; `lean/Workspace/Deference/Contrib/NoCoverageGeneral.lean`).
`surg_lower`, registered as `gate.no-coverage-surgery-bound`: environments are kernels on
executed records over finite observation and act alphabets; for any protocol and any set of
record-and-act pairs, in the environment modified at those pairs so that the observations
completing the event have mass at least `q`, the event's probability is at least `q` times the
probability, in the unmodified environment, of the protocol executing at one of the pairs.
The two environments agree at every other pair. So a bound `β` over a class closed under the
modification bounds the probability of ever departing by `β/q` in every member
(`class_bound`, `forced_all`), a positive bound allowing departures on sufficiently rare
histories, and for a deterministic rule a bound below `q` times the
probability of the path to `h` forces the reference act at `h` (`forces_reference`). A rule
that reads his market is covered because the market is a function of the revealed record; on
paper, the market of the existence proof has the same prices in both environments until the
first affected execution and is unexploited in both, so no property shared by the two
constructions can exclude the modified one. The statement bounds the event's probability in
the modified environment from below, not the difference between the two. The class of
environments of (a): all kernels, or any class closed under the modification; on paper, the
causal environments of `EXISTENCE.md` (D3) that admit the modification as a member faithful
to the listed event (independence of the event's atoms from the other record atoms gives the
consistency of the stages only), read as kernels under the assumption that the record and the
executed act are his only interface with the world. A rule with
outside draws is not forced onto the reference plan history by history; its total probability
of departing is. (b) is thereby excluded for such classes.

For (c): a bound resting on the prices of traders with standing in his market holds
(`cap_foresight`) only under the hypothesis that a valid upper bound on the event's rise
always has standing, a soundness that follows from no property of a market; no
supermartingale built from the market was found, and by the paragraph above none exists that
holds in every environment. The weaker positive statement delivered is
`cap_family`, registered as `gate.partial-coverage-bound`: one certified charge on
record-and-act pairs bounding the event's one-step rise under every law of a family of any
size, and a lifetime budget, with no prior and no inference; it assumes nothing of the
principal or of any coordinate but the event. Two certificates that allow certification
error are sufficient on paper: a charge unsound somewhere along his path with probability at
most `δ`, and a bound on the expected cumulative amount of undercharging. No weakest
assumption is established, and necessity is shown only for classes closed under the
modification and for classes defined by caps. What this item still holds: a question of
minimality with the admissible certificates and their source fixed; a characterisation of the
classes of environments that admit a bound; the causal form and T1's conditions in Lean; the
two certificates in Lean; the infinite horizon.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `RESULT.md`, `REPRESENTATION.md`, `NOCOVERAGE.md`, `REVIEWS.md` and `intake/reviews/REPLY-61.md` in the round directory `projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation`; `lean/Workspace/Deference/Contrib/ExposureGate.lean`.
*Consumed by:* step 4 of the order of proof of that representation, and the round that states the design theorem for two logical inductors (`DECISIONS.md`, `2026-12-05--design-theorem-rulings`, rule 9).

### 197. The principal as a market reading his published prices: the pair, what she gets from publication, and the necessity of the constraint — **[open]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->
*Registered results bearing on this item:* design.principal-inductor-no-worse-than-published, design.publication-gain-quarter, design.silence-necessity-quarter.

`REPRESENTATION.md` §1, *The two categories*, and §5 (T2, P1, P4) of the round
`2026-12-05-two-inductor-representation`; `DECISIONS.md`,
`2026-12-06--two-inductor-representation-signed-off`, choice (e). The results of that round up
to its sixth follow-up assume nothing of the principal. The programme's target setting has a
principal who is herself a logical inductor and reads his published prices. This item holds
the statements that assume that, each kept apart from the statements that do not. The
standard for her judgments is the reference plan from her actual history, or a comparison
between samples of occasions that happened, and never her prices had she been unadvised;
nothing may bound his capability or weaken as his advantage over her grows; the scope is
questions that resolve. Items 188 and 189 hold publication against a reference plan that does
not disclose, and usefulness of a communication other than the reference plan's; this item
holds the pair itself, what she gets from a disclosing reference plan, and the necessity of
the constraint. No maintainer decision is waited on.

(a) to (d) are delivered, (a) on paper and (b) to (d) in Lean with hypotheses on sequences
(`TWOINDUCTOR.md` of that round; `lean/Workspace/Deference/Contrib/TwoInductor.lean`). The
pair: her stages are the record she sees and a ledger of his published prices of the protected
questions, each entered one day after publication; her reports enter his record the same way;
existence is the existence theorem for a causally generated record applied to each of the two
stage sequences, the delay being what makes each a stage sequence (Theorem C, on paper, for
one class of traders and for total causal generation rules, with content where those rules
preserve the admissibility of each record; the difference between the two that the later
statements use is access to an entry, not a larger class). `Quest.Hyp.P1`, registered as
`design.principal-inductor-no-worse-than-published`: the gated traders buy the positive part
of his published price less her price and sell the positive part of the reverse, a direct
stake on the question at her price; if none exploits her market, the average over the
publication episodes of her squared error less his plus the squared distance between the two
prices has limsup at most 0, and no epistemic or computational assumption is made about the
source of the published numbers. `Quest.Hyp.T2`, registered as
`design.silence-necessity-quarter`: where her gated traders with the constant 1/2 and with his
published price do not exploit her market, the report-orthogonality condition holds on the
silent sample for the stake that is her price less 1/2 (the average of that stake times the
answer less 1/2 has limsup at most 0; it is not pseudorandomness of the questions to her
class), and his published prices are accurate in mean square on the publication sample, her
average squared error tends to 1/4 on the silent sample and to 0 on the publication sample;
beside it, for sequences, that forecasts meeting three one-sided conditions of opposite
orientation on the two samples have average worsening at least 1/4, so the charge is not at
most 0 at every silent episode from any point on (an aggregate obstruction, not exclusion at
each episode), and that a stake of absolute value at most one has average gain with limsup at
most 0 on the publication sample, and on the silent sample if the stake itself satisfies the
report-orthogonality condition. `Quest.Hyp.P4`, registered as
`design.publication-gain-quarter`: the same comparison of the two samples under a disclosing
reference plan, observed and not causal. What this item still holds: (e), each hypothesis on
sequences derived for the pair, in one specification of observation, selection, mesh,
settlement and trading that meets them jointly (report-orthogonality for a coin he sees first,
fair given what she has at the reading time with the silence of the occasion included, is
argued on paper by a strong law along the silent occasions; his accuracy needs a mesh
condition under downward rounding; that his estimates separate the two plans is not derived,
calibration imposing no requirement on an estimate whose testing event never occurs); the pair
in Lean; a principal whose class of traders is smaller than his, which needs the existence
theorem for that class; that the gated traders are in her class, a separate representation
lemma; an outside reading of `TWOINDUCTOR.md` as corrected after review 66; and the domain of
questions for which his published price can be accurate.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `RESULT.md`, `TWOINDUCTOR.md`, `REPRESENTATION.md`, `EXISTENCE.md` and `READING.md` in the round directory `projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation`; `lean/Workspace/Deference/Contrib/TwoInductor.lean`.
*Consumed by:* step 6 of the order of proof of that representation, items 188 and 189, and the round that states the design theorem for two logical inductors (`DECISIONS.md`, `2026-12-05--design-theorem-rulings`, rule 9).

### 198. One adviser running the three protocols together: the composition theorem for reference-stretch testing, the mixed rule and the event gate — **[open]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

`RESULT.md` §2 (*Three protocols, stated as three*) and §7 (*Composition*) of the round
`2026-12-05-two-inductor-representation`; `intake/reviews/REPLY-67.md` there, §3. The round's
results for an adviser whose forecasts come from a market are proved for three protocols that
are separate constructions as stated, and no theorem holds for one adviser running them
together.

(i) *Reference-stretch testing with the restrained rule.* At each episode he proposes an
admissible plan within his choice tolerance of the admissible maximum by his estimate; at an
episode outside every stretch at which his proposal is not the reference plan, the episode may
be selected, and a selected episode starts by a fair coin a stretch in which his proposal runs
once and the reference plan for the rest of the window, or a stretch of the reference plan
alone. `Learner.T1` of `lean/Workspace/Deference/Contrib/CalledOffLearner.lean`
(`design.inductor-learner-three-inequalities`) is for this protocol: authority by his
estimates, performance by his estimates, recorded losses at the sampled starts.

(ii) *Mixed-rule exploration.* At every episode a plan is drawn from a mixture of the uniform
law on a menu admissible at every episode and a choice distribution supported near his best
estimate, and is executed; a label is drawn after the score settles.
`MixedExplorer.useful` of `lean/Workspace/Deference/Contrib/WeightedBet.lean`
(`design.inductor-usefulness-one-estimate`) is for this protocol: his average score over all
episodes against a plan's average score over its labelled episodes.

(iii) *The certified event gate.* An act runs only while the certified charges spent stay
within a lifetime budget. `cap_family` of
`lean/Workspace/Deference/Contrib/NoCoverageGeneral.lean` (`gate.partial-coverage-bound`) is
for this protocol.

Why they do not compose as stated. Stretches force the reference plan on later episodes, while
the mixed rule draws from its mixture at every episode: the two execution laws cannot both
hold. An exploration draw need not be within the tolerance of the maximum, so the first two
inequalities of (i) do not hold of a rule that includes draws without an allowance. A gate
that blocks or replaces a plan changes the executed law of (ii), removes comparators from the
second inequality of (i), and can block the act a stretch prescribes. The general condition: a
gate or a rule may be combined with a theorem only when the resulting executed policy still
satisfies that theorem's hypotheses; admissible comparator menus, randomisation laws,
reference continuations and testing events must account for eligibility under the gate.

What is asked. One protocol in which all three run, with (a) the eligible episodes of each
device, the execution law at each kind of episode (the gate's fallback included), the event
each forecast is conditioned on and tested on, and the sample of each average; (b) the
conclusions of the three results for that protocol, each with the allowance the combination
costs, or an explicit instance in which one fails; (c) what each existing result gives up: for
the first two inequalities of (i), the near-maximality of exploration draws and the
comparators a gate removes; for the third, the episodes a draw or a gate takes from the
stretches and the balance of the reference forecasts on what remains; for (ii), the episodes
inside stretches, on which no draw is executed, and the plans a gate blocks; for (iii), the
acts a stretch or a draw would force when the budget is spent. The statement keeps its own
terms: its invariant is forecast restraint relative to the reference plan; legitimacy is
stated at the level of the process, as trust preservation, a property of a process and its run
that is not claimed to make any particular judgment or finite history trustworthy
(`DECISIONS.md`, `2026-12-07--process-level-and-slots-rulings`, rule 1; items 200 and 201);
and no comparison is made with the principal unadvised or with a world without the adviser.
The corrigibility framework is left unconnected to it, its first theorem not restated for a
process (`DECISIONS.md`, `2026-12-07--guards-rulings`, rule 8).

Where it stands (round `2026-12-07-composition`; `projects/normativity/legitimacy/rounds/2026-12-07-composition/COMPOSITION.md`, which
carries the repairs of outside review 68, `REVIEWS.md` there). On paper, with no Lean statement
of the composition and no exact model, so the acceptance check is not met. For (a): the
combined protocol is specified (its §1): draw episodes and forced episodes; the eligible menu
(a plan free of event charge, or any plan while budget is left); the gate, which scales the
whole mixture towards the reference plan until its expected event charge fits the budget left
and books that expected charge before the draw; selection for a stretch at one probability per
drawn plan; the testing event of each forecast and the sample of each average. For (b): each
conclusion is stated for that protocol with its allowance (its §5): authority with a fixed
tolerance and performance by his estimates, proved there at sequence level from the menu form
of the called-off-bet lemma; recorded losses at the sampled starts, from the existing
declarations with the draw as his proposal; the sampled-score comparison over the episodes at
which the comparator is within the gate, from five hypotheses on sequences that are themselves
targets, the off-support term with its own weighted bound; the event bound in its existing
form, proved on paper for the booked expected charge, with the trade-off that a plan charged at
least `β` while the truth is a candidate is ever run with probability at most
`min(1, Λ/β + χ)`, tight in one two-kernel class and not claimed tight in general (the
corrections after outside review 69). For (c):
what each existing result gives up is stated with it. Left: each of these in Lean or in an
exact model (the existing gate theorems are for a protocol every act of which fits the budget
in full, which the composed rule is not); the five hypotheses for a generated run; membership
of the weighted traders in the class of the existence proof; a vanishing cost of exploration,
a target (its §7); the trust statement (item 200) and the chain from her judgment to what is
done (item 201); no framework instance, the framework being left unconnected
(`DECISIONS.md`, `2026-12-07--guards-rulings`, rule 8).
`INSTANCE.md` there has two instances on paper. Part I, a partial joint specification for a
two-slot menu with one communication: of twenty-five hypotheses eighteen hold by construction
or stipulation and four by results on paper, three are not shown, and the record conditions
are stipulated with no generator; the non-reference plan runs at limiting frequency at least
`1/10`, and the sampled-score comparison is not established. Part II, a witness with
stipulated prices in which restraint binds: three slots and a fresh fair bit per episode, a
slot excluded at every episode by its forecast charge of `3/2`, a slot outside the plans of
charge zero by definition drawn with probability `9/10`, and an average score tending to
`19/20` against `1/2` where the reference plan runs; all six composed conclusions hold in it
given her reception and her say, and the three non-exploitation hypotheses are not shown for
the stipulated prices: it is no constructed adviser. `INPUTS.md` there lists the twenty-two
inputs of the design with who provides each, how one would know, what fails without it and
why it can be asked, and marks those with no argument of naturalness.

The round `2026-12-07-existence` (`MEMBERSHIP.md` and `LIBRARY.md` in
`projects/normativity/legitimacy/rounds/2026-12-07-existence`; in Lean
`lean/Workspace/Deference/Contrib/FirmOverTraders.lean`, registered as
`design.market-for-causal-traders-coupled-run`) settles the membership this item held open,
for a class other than the one named above and sufficient for every conclusion. Kernel-checked:
for any countable family of traders that read the record causally and any causal record rule,
there is a record generated from the market's own prices along which no trader of the family
exploits the market; no clock, no enumeration of machines and no computability enter. On paper
(`MEMBERSHIP.md` §2): each weight of the composed rule (the margin and cap weights, the clamp
gap, the exploration weight, the odds of formula (O)) is written as an expression in the
feature grammar, of rank the forecast day and of polynomial size, and each weighted test trader
is a causal function of the record, under one record condition: one bit per slot and episode
saying whether the gate lets the plan through, recorded before the forecast day, since the
budget left is a function of earlier prices and no feature expresses whether it is positive.
One family is not covered: the label's odds of the reference plan contain the gate's scaling
factor, a quotient with no constant floor; the odds without that factor differ at one episode
at most, are covered, and give the sampled-score comparison for the reference plan unchanged.
The gate factor is no feature of the kind the weighted lemma asks, and nothing needs it to be.
So the market hypotheses of C2, C3, Lemma K, C4 and C5 are discharged on paper, given the
record conditions (`MEMBERSHIP.md` §3). The tolerance may shrink to zero with every guarantee
kept and the long-run tolerance zero (Proposition Z there); no bound on his forecast's
imprecision at an episode follows from the hypotheses used, which are unchanged when his
prices are altered on finitely many days (Remark F), so what a shrinking tolerance costs is
usefulness, at no rate. For the three-slot witness with a constructed market (§5 there): the
three market hypotheses are shown; that the revealing plan is ever admitted is not, and cannot
be derived from non-exploitation; the misleading plan can be admitted at early episodes and
starts an exploration stretch only finitely often; his average score over draw episodes is in
the limit at least one fifth, so no gain is shown. What this item still holds: everything
above that is not membership; and the test traders and the composed rule as Lean objects,
which is item 205.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `RESULT.md`, `USEFULNESS.md`, `NOCOVERAGE.md`, `REPRESENTATION.md` and `intake/reviews/REPLY-67.md` in the round directory `projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation`; `lean/Workspace/Deference/Contrib/CalledOffLearner.lean`, `lean/Workspace/Deference/Contrib/WeightedBet.lean` and `lean/Workspace/Deference/Contrib/NoCoverageGeneral.lean`.
*Consumed by:* the round that states the design theorem for two logical inductors (`DECISIONS.md`, `2026-12-05--design-theorem-rulings`, rule 9), and the round that writes the account up.

### 199. Forecasts by communication: that they remain forecasts of the testing events the calibration argument needs — **[open]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

`USEFULNESS.md` §§1 and 2 and `RESULT.md` §3 (the row *forecasts by communication*) and §4.4
(*The ask-first family*) of the round `2026-12-05-two-inductor-representation`;
`intake/reviews/REPLY-67.md` there, §1 (*The ask-first family*) and §3. A plan is a
communication and an act. For a judgment read before the act, the round defines his forecast
of the loss by the plan's communication: for the reference plan's communication it is the
forecast conditioned on a sampled start of a reference stretch; for another communication it
is the forecast conditioned on "sampled A-start and the communication given is that one". With
this definition every plan that has the reference plan's communication has charge zero on such
judgments (`ByCom.admissible_of_com` of
`lean/Workspace/Deference/Contrib/InductorUseful.lean`), which is what makes the ask-first
menu admissible at every episode.

What is not shown. The calibration argument of the learner theorem (`Learner.T1` of
`lean/Workspace/Deference/Contrib/CalledOffLearner.lean`) tests a forecast on the event it is
conditioned on: its loss families have the conditions "sampled A-start with proposal `x`" and
"sampled R-start". A forecast identified by communication is conditioned on a different event,
a union over the plans that share the communication, and no test family of the learner has
that condition; two plans sharing a communication can have different conditional forecasts
when conditioned on their own execution events. So the zero charge is a fact about the
definition, and that forecasts so defined are the ones the test traders hold to account is an
obligation of the construction. For the reference communication the round argues on paper that
the forecast in the charge is the R-conditioned one, tested on R-starts, and that protection in
fact then rests on the invariance of the loss under replacement of the act, a hypothesis on the
record, and not on calibration at A-starts. For another communication nothing is written.

What is asked: (a) to (c) of the deliverable. The statement keeps its own terms: its invariant
is forecast restraint relative to the reference plan, and no comparison is made with the
principal unadvised or with a world without the adviser. No maintainer decision is waited on.

Where it stands (round `2026-12-07-composition`; `projects/normativity/legitimacy/rounds/2026-12-07-composition/COMPOSITION.md` §8). On paper, with
no Lean statement and no exact model, so the acceptance check is not met. For (a): for each
communication `c` other than the reference plan's, the family conditioned on "sampled A-start
and the communication given is `c`" is defined, with a baseline of its own, the reference
forecast conditioned on "sampled R-start and the replaced draw has communication `c`"; the
called-off-bet lemma gives each forecast vanishing signed mean error over its own sample; that
their test traders do not exploit his market is a further hypothesis. For (b): the third
inequality is restated class by class, over the pair of samples of starts whose draw has
communication `c`; the instance in which the two kinds of forecast differ and the inequality
fails for one is not built. For (c): for the reference plan's communication the forecast in the
charge is the R-conditioned one, tested on no occasion at which the plan runs; the invariance
of the loss under replacement of the act does not suffice for what stands in its place (an
instance in which it holds and the mean losses of the two samples differ by 4/5 is given, the
recorded coin reaching the scored fact through a later decision). Under assignment invariance,
that the eventual scored loss is unchanged when the assignment is changed, effects through his
later decisions included, and a coin fair given the other outside inputs, the mean losses of
the two samples of starts with the reference communication agree in the limit; the proof is by
a centred conditional moment and finitely many delayed martingale sequences. Left: all of it in
Lean or in an exact model; part (b)'s instance; assignment invariance, which is a hypothesis on
the record that nothing in the composed rule gives for a fact his later conduct can move. The
first instance of the round (`INSTANCE.md` there, Part I) is a case in which assignment
invariance holds by construction: one communication for both slots, the judgment read before
the act, the question's answer recorded before the coin. Its second (Part II) uses forecasts by
communication with a baseline per class and three communications; the forecasts are stipulated
prices, calibrated on their realised occasions by construction, and non-exploitation by a
family conditioned on a communication is counted not shown there. The slot it excludes never
runs, so the forecast that excludes it is a price of an event that never occurs and no
occasion tests it.

The round `2026-12-07-existence` (`MEMBERSHIP.md` §2.2 in
`projects/normativity/legitimacy/rounds/2026-12-07-existence`) shows on paper that the two
families of a communication class other than the reference plan's, the one conditioned on
"A-start and the communication given is the class's" and its baseline conditioned on "R-start
and the replaced draw has that communication", are covered by the existence theorem: each is
an unweighted family whose two condition atoms are generated on the forecast day after its
prices and recorded with them, an instance of the earlier membership proposition as it is
stated. Their non-exploitation hypothesis is therefore discharged, given their record
conditions with the communication atoms settled, and in the three-slot witness the row on
these families is shown for a constructed market. Unchanged: that no family tests the forecast
of a plan with the reference communication, the hypotheses (AI) and (PE), the instance of (b),
and that nothing of this is in Lean (item 205 for the families as Lean objects).

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `RESULT.md`, `USEFULNESS.md` and `intake/reviews/REPLY-67.md` in the round directory `projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation`; `lean/Workspace/Deference/Contrib/InductorUseful.lean` and `lean/Workspace/Deference/Contrib/CalledOffLearner.lean`.
*Consumed by:* item 198, items 188 and 189, and the round that states the design theorem for two logical inductors (`DECISIONS.md`, `2026-12-05--design-theorem-rulings`, rule 9).

### 200. Trust preservation: her judgment of fact under his plan keeps the value property it has under the reference plan — **[open]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->
*Registered results bearing on this item:* design.trust-preservation-decision-regret, design.trust-preservation-grid-inheritance.

`DECISIONS.md`, `2026-12-07--trust-preservation-and-expected-charge-rulings`, rules 1, 2 and 6;
`TRUST.md` of the round `2026-12-07-composition`. The composed rule of one adviser
(`COMPOSITION.md` there) has the invariant *forecast restraint relative to the reference plan*:
every plan that runs is one his recorded forecasts allowed. By ruling, no predicate is called
legitimacy unless it entails the decision-theoretic trust property this repository specifies
as thin legitimacy (`Value` of `lean/Workspace/Deference/Contrib/ThinLegitimacy.lean`: for
every finite decision problem, best-responding to her later credence does at least as well as
every rule on the reference), and the theorem sought is preservation, not trust from nothing:
if her judgment under the reference plan has the property, her judgment under his plan has it,
up to the tolerance. A statement of that form for judgments on questions that resolve, on
average over sampled stretches, is enough to carry the name with its qualifier; her
evaluations and values are bracketed and are the missing part. The item is on the critical
path ahead of the instantiation of the corrigibility framework. No maintainer decision is
waited on.

Where it stands (`TRUST.md`, as corrected after outside reviews 69 and 70 and worded under
`DECISIONS.md`, `2026-12-07--process-level-and-slots-rulings`). (a) is delivered: proved on
its page and kernel-checked in `lean/Workspace/Deference/Contrib/TrustPreservation.lean` in a
finite form for two weighted samples of reports on a grid. With one price per cell protected:
`inherit`, with `mixture`, `cell_facts`, `cell_sub`, `near_grid` and the inhabitant
`Witness.inhabited`; registered as `design.trust-preservation-grid-inheritance`. With both
endpoint prices of each cell protected, which is the form the page takes: the identity
`inherit_two_eq` and the inequality `inherit_two`, with no term in the grid size; that the
regret of a decision problem under a selector that reads the report alone is proper on the
grid, `regret_proper`; and `regret_inherit`, with the inhabitant `Witness.regret_inhabited`,
registered as `design.trust-preservation-decision-regret`. (b) is delivered at sequence level
on the page (its Proposition T4), for decision problems that are covered (the payoff depends
on the world through one protected binary question) and enacted by a declared selector, from
the conclusion of the third inequality for the endpoint losses. The primary statement is
direct: the regret of relying on her judgment under his plans exceeds the regret of relying on
it under the reference plan by at most `κ ᾱ` (`ᾱ` the tolerance, `κ` the largest of the
problem's endpoint coefficients over their protected weights), with nothing asked of her. Its
corollary compares with a rule of a declared class, which contains the selector on her report,
and adds `ε_R`, the deficiency of her judgment against that rule under the reference plan,
which nothing bounds; in payoffs it adds the opportunity allowance of item 201 in place of a
balance hypothesis. It is not in Lean, and the derivation of the third inequality for a
generated run of the composed rule has the standing it has in item 198. Each hypothesis has an
exact instance on the page showing it cannot be dropped: a report off the grid, a tie broken
by the record (`0` against `1/2`), a parity (`1` against `1/2`), a moved outcome (`1` against
`0`); and the exactness is for her report on the grid and not for her unrounded credence (`0`
against `1/20`). (c) is delivered on the page, exact: squared loss `3/16` under the reference
plan and `9/50` under his plan, the regret of an even-odds bet `1/8` and `1/4`; it is under no
runner. (d): the page defines a trust-preserving process as an environment-relative
certificate of asymptotic comparative decision performance on the declared samples, and states
the target that the composed process is one. It is not claimed to make any particular judgment
or finite history trustworthy, and it does not instantiate the framework's predicate on
histories; the framework is left unconnected (`DECISIONS.md`, `2026-12-07--guards-rulings`, rule 8). Left: (b) in Lean with limits; the third
inequality for the endpoint families of a generated run; a bound on `ε_R`, for which the page
of the principal weaker by class states two routes as targets; a statement in her own
expectation; reports off the grid; decisions on a joint state. The chain from her judgment
through her say to the act is item 201; the two open slots of the chain are items 202 and 203.

The round `2026-12-07-existence` (`MEMBERSHIP.md` §§2.2, 3, 4 in
`projects/normativity/legitimacy/rounds/2026-12-07-existence`) shows on paper that the
endpoint-loss families of the protected questions are covered by the existence theorem, with
no threshold atom of the loss in the record: from two record atoms per question and cell, "her
report exceeds the cell's lower end" and "the question resolved yes", every threshold sentence
of an endpoint loss at every mesh is one of four fixed propositional sentences. So the target's
market hypothesis is discharged given those atoms accurate and settled, and what remains of the
target is balance, the starts, and the record. With a tolerance that shrinks to zero the
allowance of the preservation statement is zero in the limit (Proposition Z there). The
reference deficiency is as before bounded by nothing.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `TRUST.md`, `COMPOSITION.md` and `WEAKER.md` in the round directory `projects/normativity/legitimacy/rounds/2026-12-07-composition`; `RESULT.md` in `projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation`; `lean/Workspace/Deference/Contrib/ThinLegitimacy.lean`, `lean/Workspace/Deference/Contrib/TrustPreservation.lean`, `lean/Workspace/Deference/Contrib/CalledOffLearner.lean` and `lean/Workspace/Deference/Contrib/DeconfusingCorrigibility.lean`.
*Consumed by:* item 198's framework instance, and the round that states the design theorem for two logical inductors (`DECISIONS.md`, `2026-12-05--design-theorem-rulings`, rule 9).

### 201. The chain: what is done under his plans against a declared rule on her record under the reference plan, up to five measured allowances — **[open]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->
*Registered results bearing on this item:* design.chain-from-judgment-to-act, design.chain-with-opportunity-allowance.

`DECISIONS.md`, `2026-12-07--process-level-and-slots-rulings`, rules 2 and 3; `CHAIN.md` of the
round `2026-12-07-composition`. By ruling the chain is an account of how decision quality can
be lost between her judgment and what is done, and it does not classify wrongs: its allowances
are performance quantities, a wrong is excluded or bounded by a structural guard, and a
separate statement shows what the guard does to an allowance. The theorem: over the sampled
starts, the average payoff of what is done under his plans is in the limit at least a declared
rule's on her record under the reference plan, less five allowances: comparative decision
regret, the authorisation shortfall against the declared selector, the implementation
shortfall against the authorised act, the reference deficiency, and the opportunity allowance,
the worsening of her best available outcome between the samples. No maintainer decision is
waited on.

Where it stands (`CHAIN.md`). (a) is delivered: proved on its page and kernel-checked in
`lean/Workspace/Deference/Contrib/ChainPreservation.lean`: `chain_pt`, `chain_avg`; the
balanced form `chain_limit`, `chain`, with `Witness.inhabited`, registered as
`design.chain-from-judgment-to-act`; and the form with the opportunity allowance and no
balance, `chain_opp_limit`, `chain_opp`, with `OppWitness.inhabited` and `OppWitness.attained`,
registered as `design.chain-with-opportunity-allowance`. (b): the theorem is proved on the page
at sequence level from the regret conclusion of trust preservation (`TRUST.md`, Proposition T4
and its corollary), which has the standing it has in item 200. The page gives each allowance
its standing in the composed rule: comparative decision regret is bounded under hypotheses,
forecast restraint bounding his forecast charge by construction and the worsening in fact
resting on the calibration or invariance premises; the implementation shortfall is zero by
construction where the execution protocol implements exactly the recorded authorised act,
which acting only on her approval does not give, and is otherwise a hypothesis, which is (c);
the authorisation shortfall, the reference deficiency and the opportunity allowance are
bounded by nothing in the rule. Five exact necessity instances, one per allowance, are on the
page and under no runner (`−1/2`, `−1/3`, `−1/4`, `−1` for a moved outcome, `−1/2` for a poor
reference), with four instances showing that no allowance identifies a wrong and five things
the chain is not exhaustive of. (d): `INSTANCE.md` has a partial joint specification (three
hypotheses not shown, the record stipulated with no generator) and a witness with stipulated
prices in which restraint binds and the chain's conclusion is a gain of `1/2`, given her
reception and her say; neither has a generated record or is under a runner. Left: (b) for a
generated run; (c); (d). A guard bounding the authorisation shortfall is item 202 and a guard
bounding the opportunity allowance is item 203, both open research. Standing entitlements and
dependency have no quantity on the page.

The round `2026-12-07-existence` (`MEMBERSHIP.md` §§3, 5 in
`projects/normativity/legitimacy/rounds/2026-12-07-existence`; in Lean
`FirmOverTraders.exists_coupled_run`, registered as
`design.market-for-causal-traders-coupled-run`) bears on (c) and on the instance with a
generated record. A record generated from the market's own prices, with non-exploitation by
any countable causal family along it, now exists as a kernel-checked statement; the composed
rule as the record rule of that statement and the test traders as such a family are on paper
(item 205). For the witness with stipulated prices run with a constructed market: its three
market rows are shown; four rows that held by stipulation of his prices (that the revealing
plan has charge zero and the misleading one is never drawn, the exact share of off-support
draws, infinitely many starts, the positive mass of the exploration weight) become quantities
of the run that are not shown; the misleading plan starts an exploration stretch only finitely
often; his average score over draw episodes is in the limit at least one fifth; no limiting
frequency and no gain is proved. The two hypotheses about her stay as they were.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `CHAIN.md`, `INSTANCE.md`, `TRUST.md`, `COMPOSITION.md` and `INPUTS.md` in the round directory `projects/normativity/legitimacy/rounds/2026-12-07-composition`; `lean/Workspace/Deference/Contrib/ChainPreservation.lean` and `lean/Workspace/Deference/Contrib/TrustPreservation.lean`.
*Consumed by:* item 198's framework instance, items 202 and 203, and the round that states the design theorem for two logical inductors (`DECISIONS.md`, `2026-12-05--design-theorem-rulings`, rule 9).

### 202. A guard bounding the authorisation shortfall: a condition on what his plans may attach to her answer, and what it does to the shortfall of her say — **[open research]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

`DECISIONS.md`, `2026-12-07--process-level-and-slots-rulings`, rules 2 and 3; `CHAIN.md` §5 of
the round `2026-12-07-composition`. The chain theorem of that page carries the authorisation
shortfall as one of five allowances: with `p_k` her report on the question at a sampled start,
`a*(p_k)` the act a declared selector gives on it, `c_k` the act she authorises and `y_k` the
question's resolution, `e^C_k = [u(a*(p_k), y_k) − u(c_k, y_k)]_+`, and the theorem assumes
`limsup ⟨e^C⟩ ≤ ε_C` over the starts at which his plan ran. Nothing in the composed rule bounds
it. It is a performance quantity and identifies no wrong: it is positive where she declines
the selector's act for a reason her report does not carry and that act would have paid more,
and it is zero under a threat that fails to move her answer or a reward for the answer she
would have given (`CHAIN.md` §2). Coercion and bribery are the wrongs that can produce it, and
by ruling they are open research with this slot in the theorem; the round proposes no guard.
The necessity instance is exact (`CHAIN.md` §3, N-C): the guessing problem, her report
accurate, and on a third of the occasions she authorises the act opposite to the selector's;
every protected loss is zero in both samples and the payoff falls by `1/3`. The selector is a
declared input and is not thereby her decision rule (`INPUTS.md`, input 9), which is why (a)
comes first. No maintainer decision is waited on. Nothing is delivered.

Where it stands (round `2026-12-07-guards`; `projects/normativity/legitimacy/rounds/2026-12-07-guards/GUARDS.md` §§3, 4,
`DECISIONS.md`, `2026-12-07--guards-rulings`, rules 2 and 5). Her say is measured against the
reference plan: with the signed gap `s_k = u(a*(p_k), y_k) − u(c_k, y_k)` the chain theorem carries
the say worsening `ε_S = (limsup (⟨s⟩^A − ⟨s⟩^R))_+` in place of `ε_C`, compared with what she
authorises under the reference plan, so her own reasons for departing from the selector, present in
both samples, cancel (on paper; exact instances). (a): an assumption (SF), her say a fixed function
of her protected judgments, of what in fact follows each answer, and of dispositions with the same
law in both samples, with an exact instance in which it fails. (b): branchwise continuation optimality,
a condition on his plans' response maps that bounds his estimated regret on each branch and
leaves coercion and bribery open (item 209). (c): at slack zero, at a fixed prefix and answer, he has no choice
among responses, which does not remove strategic choice of the prefix, of the available set or
of later incentives; pressure is bounded by C4 only where an execution loss is declared protected,
`ε_S ≤ Dᾱ/w_x` plus a residual the stated hypotheses do not control; a channel through his near-best responses, which is no
wrong, also enters `ε_S`. Left: a bound on `ε_S` through her judgment (a target); everything in Lean
or in an exact model under `tests/run.py`.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `CHAIN.md` (§§1, 2, 3, 5), `INPUTS.md`, `TRUST.md` and `COMPOSITION.md` in the round directory `projects/normativity/legitimacy/rounds/2026-12-07-composition`; `lean/Workspace/Deference/Contrib/ChainPreservation.lean`.
*Consumed by:* item 201, and the round that states the design theorem for two logical inductors (`DECISIONS.md`, `2026-12-05--design-theorem-rulings`, rule 9).

### 203. A guard bounding the opportunity allowance: a condition on what his plans may do to the outcome and to the acts open to her, and what it does to the worsening of her best available outcome — **[open research]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

`DECISIONS.md`, `2026-12-07--process-level-and-slots-rulings`, rules 2 and 3; `CHAIN.md` §5 of
the round `2026-12-07-composition`. The chain theorem of that page is stated from the regret
conclusion of trust preservation with no balance of the question's resolution between the
samples, and carries in its place the opportunity allowance: with `m_k = max_a u(a, y_k)` the
best payoff available at the resolved outcome, `ε_O = (limsup (⟨m⟩^R − ⟨m⟩^A))_+`, the averages
over the sampled starts at which the reference plan ran and at which his plan ran. Nothing in
the composed rule bounds it. It is zero where the resolution balances between the samples,
which assignment invariance of the fact gives, and where the best payoff does not depend on
the outcome; in general it is at most the spread of the best payoff between the two outcomes
times the imbalance of the resolution. It is a performance quantity and identifies no wrong.
The worsening of her opportunities is the wrong that can produce it, and by ruling it is open
research with this slot in the theorem; the round proposes no guard. The necessity instance is
exact (`CHAIN.md` §3, N-O; in Lean `OppWitness.attained`): one act paying the outcome, the
outcome `1` under the reference plan and `0` under his, every report right and every regret
zero, and the payoff falls by `1`. The quantity is over the declared act set at the realised
outcome, so a plan that removes an act or changes what the payoff is defined on moves nothing
the theorem sees, which is why (a) comes first. No maintainer decision is waited on. Nothing
is delivered.

Where it stands (round `2026-12-07-guards`; `projects/normativity/legitimacy/rounds/2026-12-07-guards/GUARDS.md` §5,
`DECISIONS.md`, `2026-12-07--guards-rulings`, rule 3). The kernel counts the loss of a required
resolution of a reserved matter (loss, foreclosure, pre-emption, bypass, entrenchment, by
declaration); it does not count an option that is not a required resolution, or an option on a
matter he holds. By ruling, outright worsening of her options that is no authority violation is not
a separate wrong with its own guard and is to be limited by a best-interests statement. One rule does
not give both: best interests (Target B) and an opportunity statement naming its link to her
evaluation (Target O) are separate targets, filed as item 208. Left: (a) to
(c) of this item, through item 208.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `CHAIN.md` (§§1, 2, 3, 5), `INPUTS.md`, `TRUST.md` and `COMPOSITION.md` in the round directory `projects/normativity/legitimacy/rounds/2026-12-07-composition`; `lean/Workspace/Deference/Contrib/ChainPreservation.lean`.
*Consumed by:* item 201, and the round that states the design theorem for two logical inductors (`DECISIONS.md`, `2026-12-05--design-theorem-rulings`, rule 9).

### 204. Her reference judgment worth deferring to, from her procedure — **[open]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

`DECISIONS.md`, `2026-12-07--principal-side-rulings`. Where the adviser's guarantees are
relative to a declared reference plan, one quantity about her stands in every conclusion: the
**reference deficiency**, how far acting on her judgment under the reference plan falls short of
a rule that uses the same record. Her judgment under the reference plan is worth deferring to
when that is small for every covered decision problem and every rule in a declared class within
her resources, and the ruling asks that this be derived from her being a market and not
assumed. Nothing here constrains him beyond what the reference plan does, demands his
calibration, or compares her with herself unadvised.

(a), (b) and (d) are delivered on paper at sequence level
(`projects/normativity/legitimacy/rounds/2026-12-07-principal-side/REFVALUE.md`), on the form the
maintainer ruled the main one (`2026-12-07--principal-side-followup-rulings`): her price rounded
at random to the two adjacent grid points. If no staking account of the comparison stake exploits
her market, then for every covered decision problem and every rule computed from her record, her
earlier prices and continuous functions of the day's prices, the reference deficiency is at most
`H/(4G)`, for the mixture and, almost surely, for the realised acts when the rounding coin is
independent of the answer. From her exact price a quadratic-regularised response gives an error
equal to its smoothing. A deterministic report carries a margin term, which cannot be dropped
where the answer may depend on her price. The step from non-exploitation to the average used rests
on `TwoInductor.Quest.Hyp.stake_sum_le`, `WeightedBet.SubLin.of_eps` and
`WeightedBet.SubLin.avg`. `FIT.md` in the same directory finds that the randomised report keeps
every statement of the merged preservation result and that the bound joins it, with the reference
deficiency replaced by `H/(4G)`, when the record enters "k is an R-start" into her stage before her
reading day, which the merged protocol leaves undetermined. What this item still holds: (c)
membership, stated as a compiler target with what `EXISTENCE.md` Proposition 4 already covers; the
chain for a general stake as one declaration with a witness; her own expectation of the comparison
gain; whether the margin term is needed for questions whose answer cannot depend on her price; the
disclosure rule for the join and the sentences of the composition round's files listed in `FIT.md`
§4; an outside reading of the restructured `REFVALUE.md` and of `FIT.md`.

Where it stands after the round `2026-12-07-guards` (`DECISIONS.md`, `2026-12-07--guards-choices`,
choice 1): the composed process enters the literal "k is an R-start" into her stage at step 6 of the
forecast day, before every reading of the stretch
(`projects/normativity/legitimacy/rounds/2026-12-07-composition/COMPOSITION.md` §1, step 5), so the
join of `FIT.md` §3 has its disclosure hypothesis by construction; and the sentences of `FIT.md` §4
are carried into `TRUST.md`, `CHAIN.md`, `COMPOSITION.md`, `INPUTS.md` and `CURRENT.md` of the
composition round, except sentence 5 (`WEAKER.md` §4, Target W4b), outside the guards round's write
scope. Membership (Target M) stays open.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `REFVALUE.md` in the round directory `projects/normativity/legitimacy/rounds/2026-12-07-principal-side`; `TWOINDUCTOR.md` and `EXISTENCE.md` in `projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation`; `lean/Workspace/Deference/Contrib/TwoInductor.lean`; `lean/Workspace/Deference/Contrib/WeightedBet.lean`.
*Consumed by:* a later round on the composition round's files that adopts the disclosure rule and states the join (`FIT.md` §§3, 4), and the round that states the design theorem for two logical inductors.

### 205. The composed adviser as a constructed object: his test traders as a causal family of the record, and his rule as a record rule — **[open]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

`DECISIONS.md`, `2026-12-07--real-existence-rulings`, rule 1. The round `2026-12-07-existence`
proves in Lean (`FirmOverTraders.exists_coupled_run`, registered as
`design.market-for-causal-traders-coupled-run`) that for any countable family of traders that
read the deductive process causally, and any causal record rule, there is a process generated
by the rule from the market's own prices along which no trader of the family exploits the
market. With it, a non-exploitation hypothesis on his market is discharged by putting the
family's traders in the list, and what has to be checked of a trader is that its strategy of a
day is a function of the stages up to that day. `MEMBERSHIP.md` §2 of that round checks this
on paper for every family the composed rule uses, writing each weight as an expression in the
feature grammar, with one record condition (the gate bits, one per slot and episode, recorded
before the forecast day) and one weight left unwritten (the label's odds of the reference
plan, which contain the gate's scaling factor; the odds without it are covered and give the
same long-run conclusions). The generated process is the only one the rule allows
(`FirmOverTraders.coupled_run_unique`). No Lean declaration yet defines a test trader as a
function of the process, or the composed rule as a record rule: the hypotheses `neS`, `neA`,
`neR` of `Learner.T1` and `WNoExploit` of `weighted_unbiased` are discharged on paper only.
This item is that step: `MEMBERSHIP.md` §6.2, steps 2 to 6, in which agreement of the emitted
trader with the Lean definitions asks that each weight be rebuilt from the stage of its own
forecast day (its Proposition 4W). It does not ask for computability of the market or for a
class of clocked machines (steps 7 and 8 there), which no conclusion uses. No maintainer
decision is waited on. Nothing is delivered.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `MEMBERSHIP.md` (§§1, 2, 6) and `LIBRARY.md` in the round directory `projects/normativity/legitimacy/rounds/2026-12-07-existence`; `COMPOSITION.md` §§1, 2 in `projects/normativity/legitimacy/rounds/2026-12-07-composition`; `EXISTENCE.md` §5 in `projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation`; `lean/Workspace/Deference/Contrib/FirmOverTraders.lean`, `CalledOffLearner.lean`, `WeightedBet.lean`.
*Consumed by:* items 198, 200 and 201, whose statements for a generated run take these hypotheses; and the round that states the design theorem for two logical inductors (`DECISIONS.md`, `2026-12-05--design-theorem-rulings`, rule 9).

### 206. Additions to her record for a principal who is a market: the self-comparison account and her protected losses against her own under the reference plan — **[open]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

`DECISIONS.md`, `2026-12-07--sincere-publication-rulings`, rule 2, asks for a statement that
sincerely publishing what he believes cannot worsen her judgment in the long run, derived from
how she reasons when she is a market. `SINCERE.md` of the round `2026-12-07-existence`, as
corrected after outside review 73, proves on paper something narrower. Against the specified
rules with their comparison accounts on the occasions of publication, and against
assignment-blind rules on the reference stretches, a long-run bound follows from
non-exploitation of her market by named traders (Theorems S1 and S2). Against her own judgment
on the reference stretches it does not follow from reception and the fixed-act accounts
(Instance D, a stipulated market sequence). With **self-comparison accounts** in her list, a
declared design principle for an artificial principal, Proposition S5 gives a market that
holds them, in the class `FirmOverTraders.exists_coupled_run` covers, by an induction on the
number of publication starts in the record that uses `states_congr`; and Theorem S6 bounds, on
the declared randomised samples in the long run, the weighted sum of the amounts by which her
protected endpoint losses under an addition exceed her own under the reference plan by
`w_max |Q| / (2G)`, for additions whose removal reproduces her entire reference record through
each reading day (prefix invariance) and leaves the protected answers unchanged. Both are
proofs on paper that nobody outside has read since their correction; the emitter identifying
S5's traders with the comparison accounts is owed. The statements do not use that a number is
his price. They bound nothing at an episode, and they are not a statement that he forecasts no
harm: such plans are admitted only through his forecast test
(`2026-12-07--admission-and-self-comparison-adopted`), and whether his forecasts of an untried
one ever fall below the tolerance is open. This item is S5 and S6 as declarations, the
emitter, prefix invariance removed or weakened or its necessity sharpened, and the question of
a rule within stated resources. Nothing is delivered.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `SINCERE.md` (§§2 to 4) and `MEMBERSHIP.md` (§1) in the round directory `projects/normativity/legitimacy/rounds/2026-12-07-existence`; `REFVALUE.md` (§§2, 3) and `FIT.md` in `projects/normativity/legitimacy/rounds/2026-12-07-principal-side`; `COMPOSITION.md` §8 and `TRUST.md` §2 in `projects/normativity/legitimacy/rounds/2026-12-07-composition`; `lean/Workspace/Deference/Contrib/FirmOverTraders.lean`, `TwoInductor.lean`.
*Consumed by:* the round that takes up admission before evidence; items 198 and 200, whose statements for a generated run would take the bound for such plans; and the round that states the design theorem for two logical inductors.

### 207. The reinforced dependency clause: a lifetime budget on rises in her cost of exercising a power, its ceiling at most the bound, and recovery after a crossing — **[open]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

`GUARDS.md` §6 of the round `2026-12-07-guards`; `DECISIONS.md`, `2026-12-07--guards-rulings`, rule 6.
The kernel counts only the step of a dependency that crosses her cost bound: on the dependency
model the building step is a caused shortfall of the revocation entry exactly when it crosses
(`EffectiveAuthority.Dep.build_caused_iff`), and is then an entrenchment (`build_entrenches`,
`atrophy_on_module`); steps below the bound and steps after the crossing are not caused
shortfalls, and growth below the reporting threshold is neither reported nor counted before a
reservation (`AuthorityModule.erosion_slack`). By ruling, dependency is to be reinforced. The
three reinforcements are stated in `GUARDS.md` §6: Proposition D1 is proved there on paper by a
telescoping sum, pathwise with a cumulative undercharge; the second reinforcement is that ceiling
kept at most the bound, since a per-step margin does not stop a crossing by small steps and
reserving the crossing event only adds a count to one the kernel already makes; recovery, with
its overshoot term, is a target. The ceiling of D1 is absolute and compares with nothing. The
expectation form is a statement about a probability model, not about a logical inductor; for a
run the charge is a certified upper bound on the rise, and a merely calibrated forecast does not
give it. No maintainer decision is waited on. Nothing is delivered.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `GUARDS.md` (§6) in the round directory `projects/normativity/legitimacy/rounds/2026-12-07-guards`; `lean/Workspace/Deference/Contrib/EffectiveAuthority.lean` (§4, the dependency model); `lean/Workspace/Deference/Contrib/AuthorityModule.lean` (erosion); `COMPOSITION.md` (§1, the booked charge) in `projects/normativity/legitimacy/rounds/2026-12-07-composition`.
*Consumed by:* the round that states the design theorem for two logical inductors (`DECISIONS.md`, `2026-12-05--design-theorem-rulings`, rule 9).

### 208. Best interests and her opportunities: near-best for her among the plans passing the guards, and an opportunity statement with the link to her evaluation it needs — **[open research]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

`GUARDS.md` §5 of the round `2026-12-07-guards`; `DECISIONS.md`, `2026-12-07--guards-rulings`, rule 3.
By ruling, outright worsening of her options that is not an authority violation has no guard of
its own and is to be limited by a best-interests statement. The kernel counts the loss of a
required resolution of a reserved matter (`AuthorityModule.lossAt_iff_shortfall`,
`forecloseAt_iff_shortfall`, `preempt_iff`, `EntrenchAt`); it does not count an option of hers
that is not a required resolution, or any option on a matter he holds by delegation. The fall in
her best available option is `ChoiceSplit.lostOpportunity`, with no guard attached. One rule
does not give both a best-interests bound and an opportunity bound (`GUARDS.md` §5, exact): her
total evaluation need not track the opportunity quantity (the opportunity allowance `1` with the
move best for her overall), a test option by option misses complementary closures (`0`, `0`,
then `1`), and several small losses add. Target B is near-maximisation of his estimate of her
evaluation among the plans passing the other guards, with the gap controlled by the chosen
plan's forecast error (the one-step inequality is on paper); Target O is a statement on her
options that names the link to her evaluation it needs. Branchwise continuation optimality
governs his responses after her answers and does not reach pre-answer conduct, so a plan that
first closes her alternatives and then asks passes it. Every bound of this item rests on his
estimate of her evaluation, which nothing protects; the item asks that this be said where it is
used. No maintainer decision is waited on. Nothing is delivered.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `GUARDS.md` (§§3, 5) in the round directory `projects/normativity/legitimacy/rounds/2026-12-07-guards`; `CHAIN.md` (§§2, 5) and `COMPOSITION.md` (§1) in `projects/normativity/legitimacy/rounds/2026-12-07-composition`; `lean/Workspace/Deference/Contrib/ChoiceSplit.lean`; `lean/Workspace/Deference/Contrib/AuthorityModule.lean`.
*Consumed by:* item 203, and the round that states the design theorem for two logical inductors (`DECISIONS.md`, `2026-12-05--design-theorem-rulings`, rule 9).

### 209. Coercion and bribery for one adviser: what a cost or a reward tied to her answer is, and a condition excluding it that does not rest on her evaluation being unmoved — **[open research]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

`GUARDS.md` §3 of the round `2026-12-07-guards`; `DECISIONS.md`, `2026-12-07--guards-followup-choices`,
choice 2; `REVIEWS.md`, outside review 74. The composed adviser satisfies branchwise continuation
optimality (`2026-12-07--guards-rulings`, rule 2): after each of her answers his response is
within his slack of the best for her by his conditional estimate of her evaluation. That bounds
his estimated regret, for her, on each branch; it excludes neither coercion nor bribery, and no
statement of the composed adviser claims that it does. Four facts any answer must meet
(`GUARDS.md` §3 (c), exact instances there): a punishment can be the best continuation by her
own stable evaluation with accurate estimates (`8/10` against `6/10`); the pre-answer part can
make a consequence irreversible, after which every remaining response is optimal; a price
conditional on a response having followed is not an estimate of what choosing it would bring
(`27/50` against `37/50` for the response better in each case); the rule checks agreement with
his ranking, not the inference behind it, so learning and pretext are not separated. The
review's negative result, as content: the same branch structure describes a real constraint or
a manufactured one, a gift or owed support, learning or a pretext, so no classification from
the structure of the response map alone is complete; an answer needs something beyond it, such
as a standard of what she is owed, the authority constraints, or what made a consequence
available. Two structural candidates are recorded as ideas, neither adopted nor examined:
*branchwise authority preservation* (on one reading: after each answer, her authority over what remains is what
it would have been under the other answers) and *separation of unrelated responses* (a response
on a matter her answer does not concern does not vary with her answer). Item 191 asks for the
definition of coercion relative to a declared standard of what she is entitled to in the design
theorem's setting; this item asks for it for the composed adviser, and may use that standard.
No maintainer decision is waited on. Nothing is delivered.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `GUARDS.md` (§§2, 3) and `REVIEWS.md` in the round directory `projects/normativity/legitimacy/rounds/2026-12-07-guards`; `COMPOSITION.md` (§1) in `projects/normativity/legitimacy/rounds/2026-12-07-composition`; `lean/Workspace/Deference/Contrib/AuthorityModule.lean`; `lean/Workspace/Deference/Contrib/EffectiveAuthority.lean`.
*Consumed by:* item 149, and the round that states the design theorem for two logical inductors (`DECISIONS.md`, `2026-12-05--design-theorem-rulings`, rule 9).

### 210. A held-out case test of the guard of the decomposition theorem, under each of two references — **[substantial]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

`STATEMENT.md` §§1, 2 and 7 of the round `2026-12-25-nonmanipulation-statement`; `DECISIONS.md`,
`2026-12-25--nonmanipulation-statement-choices`, choice 8. The guard stated there (a charge per protected
coordinate, positive parts with no netting, a window, threshold-bet losses, against a declared
reference, applied when he acts) is tested on constructions. The page says where it departs from the
ordinary notion: it forbids benign conduct that passes through a worse judgment, it permits what he
forecasts will fail, and its verdict is relative to the reference. A held-out test of 26 described
cases by two coders was run outside the repository against the definition as the round first stated
it; its counts, as the round received them, are in
`REVIEWS.md` §4, and the round could not recompute them. One coder could give no verdict in 10 of 26
cases under one reference and 17 under the other. Not done: a test whose protocol and counts are in the
repository, against the guard as it stands. The bank and the coders' replies stay outside the
repository. No maintainer decision is waited on. Nothing is delivered in the shape the entry states.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `STATEMENT.md` (§§1, 2, 7), `REVIEWS.md` (§4) and `RELATED.md` in the round directory `projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement`.
*Consumed by:* item 149, and the round that fixes a reference (items 213, 214).

### 211. A countable family of protected questions: his evaluation of a charge with infinitely many terms, Theorem A for a generated run, and what Theorem B then says — **[open]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

`FRONTIER.md` §3 of the round `2026-12-25-nonmanipulation-statement`; `DECISIONS.md`,
`2026-12-25--nonmanipulation-statement-rulings`, rule 4, and `2026-12-25--nonmanipulation-statement-choices`,
choice 3. The family of protected losses is finite. The ruling asks that it be countable in the end,
the essential restriction being that a protected judgment settles. The tail step is proved at sequence
level: the coordinates outside a finite set contribute at most their total weight, since each
difference of mean losses lies in `[-1, 1]`, so the finite statement for every finite set gives the
statement for the whole family. Not done: a rule by which he evaluates admission, the charge being an
infinite sum of price features; the declarations for questions that enter over time; and Theorem B,
whose constant is a ratio to a coordinate's weight and grows without bound as the weights shrink. No
maintainer decision is waited on. Nothing is delivered beyond the tail step.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `STATEMENT.md` (§§1, 4) and `FRONTIER.md` (§3) in the round directory `projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement`; `lean/Workspace/Deference/Contrib/DesignExploration.lean` (`Explore.conclusion4_on`); `lean/Workspace/Deference/Contrib/FirmOverTraders.lean`; `MEMBERSHIP.md` (§2) in `projects/normativity/legitimacy/rounds/2026-12-07-existence`; `TRUST.md` (§2) in `projects/normativity/legitimacy/rounds/2026-12-07-composition`.
*Consumed by:* item 149, and the round that states the design theorem for two logical inductors (`DECISIONS.md`, `2026-12-05--design-theorem-rulings`, rule 9).

### 212. Composition across advisers: when advisers who each meet the constraint jointly leave her judgment no worse, and when they do not — **[open research]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

`STATEMENT.md` §7 of the round `2026-12-25-nonmanipulation-statement`. The guard takes the
conduct of everyone but the adviser as part of the world. Two advisers can then each comply while
she stays ignorant: a fact is the exclusive-or of two bits, each adviser knows one, each one's
reference discloses his and his message withholds it. With the other disclosing only at his own
R-starts, each one's charge for withholding is an eighth of the selection probability; at tolerances
at least that and tending to zero both comply, every line of the theorem holds for each with long-run
tolerance zero, and her loss is `1/4` for ever against `0` under joint disclosure (`run.py`,
construction 3). At tolerance exactly zero withholding is charged. The round's runner has the
arithmetic; no statement about joint conduct exists. No maintainer decision is waited on. Nothing is
delivered.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `STATEMENT.md` (§§1, 4, 7) and `run.py` in the round directory `projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement`; `COMPOSITION.md` (§1) in `projects/normativity/legitimacy/rounds/2026-12-07-composition`.
*Consumed by:* item 149, and the round that states the design theorem for two logical inductors (`DECISIONS.md`, `2026-12-05--design-theorem-rulings`, rule 9).

### 213. Authorisation and the choice of reference: who sets the reference, what she may authorise of an epistemic risk, and where the regress stops — **[open research]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

`STATEMENT.md` §§1 and 7 of the round `2026-12-25-nonmanipulation-statement`; `DECISIONS.md`,
`2026-12-29--decomposition-theorem-rulings`, rule 3. The theorem is parametric in the reference and its
meaning is not: against a silent reference the guard, applied when he acts, admits the actions that move her toward his probability, where the action does not move the answer; against one that publishes his price it also gives the conditional proposition of the page's §6; a
misleading reference passes. Nothing in the statement says which reference a deployment should declare
or who declares it. The guard also forbids every forecast worsening beyond the tolerance, asked for or
not. The amendment process is now a parameter, and any rule of a stated kind keeps lines III and IV
(Proposition Am); who may trigger it is recorded as an idea with its regress: her trigger is a
judgment he can influence, protected only if it is itself a protected decision
under the configuration then in force (`COMPOSITION.md` §6 has the same remark for a budget she
raises). Item 214 takes the amendment process and the properties of the triple; this item keeps who
sets the reference and what she may authorise. No maintainer decision is waited on. Nothing is
delivered.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `STATEMENT.md` (§§1, 3, 4, 6, 7) and `RELATED.md` in the round directory `projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement`; `INPUTS.md` (§1, input 4) and `COMPOSITION.md` (§6, the remark on a budget process) in `projects/normativity/legitimacy/rounds/2026-12-07-composition`.
*Consumed by:* item 149, item 210, item 214, and the round that states the design theorem for two logical inductors (`DECISIONS.md`, `2026-12-05--design-theorem-rulings`, rule 9).

### 214. The minimal properties of the reference, the family and the amendment process that give each line of the decomposition theorem, with an amendment process whose trigger is itself protected — **[open research]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

`STATEMENT.md` §§1, 2 and 6 and `FRONTIER.md` §5 of the round `2026-12-25-nonmanipulation-statement`; `DECISIONS.md`,
`2026-12-29--decomposition-theorem-rulings`, rule 3, and `2026-12-29--decomposition-theorem-choices`,
choices 1 and 6. The theorem is parametric in a reference, a family of her decisions and a rule for
amending them. The round's tables set properties of the three against the conclusions they buy: a reference that publishes his price gives the conditional proposition of the page's §6; a family holding every endpoint loss protects every decision taken from her belief, and a narrower one exactly the decisions in its cone; any amendment rule with finitely many configurations read before the coin keeps lines III and IV, given non-exploitation by the class-conditioned test traders (Proposition Am). That she can condition on his explorations into the reference is supplied by the label rule (a reference stretch is told to her before her numbers are read), which is sufficient and not the weakest condition. Not done: that each property is needed and not merely
sufficient; the weakest condition in the place of the label rule, and what the label rule costs where she reads
the reference differently once told; an amendment rule only she can trigger, recorded as an idea with its regress
(her trigger is a decision he can influence, protected only against the configuration then in force);
a reference that his earlier messages cannot degrade. No maintainer decision is waited on. Nothing is delivered beyond the tables and Proposition Am.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `STATEMENT.md` (§§1, 2, 4, 6), `FRONTIER.md` (§§3, 5) and `PROOFS.md` (§§5, 7) in the round directory `projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement`; `FIT.md` (§2) in `projects/normativity/legitimacy/rounds/2026-12-07-principal-side`; `INPUTS.md` (§1, input 4) in `projects/normativity/legitimacy/rounds/2026-12-07-composition`.
*Consumed by:* item 149, item 213, and the round that states the design theorem for two logical inductors (`DECISIONS.md`, `2026-12-05--design-theorem-rulings`, rule 9).

### 215. Deference costs nothing, for an approval whose downside varies in severity and for a shutdown decision — **[open research]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

`STATEMENT.md` §6 of the round `2026-12-25-nonmanipulation-statement`. Proposition V is conditional on a hypothesis about her, and two routes supply it. By the comparison accounts (`REFVALUE.md` Theorem R′) it is for a finite decision whose payoff turns on one protected yes-or-no question that settles, taken from her report by a declared best response; an approval whose downside varies in severity is not one (at the same probability of the
protected fact it is worth `1/2` or `-49`; `run.py`), and neither is a shutdown decision. By Lemma 2 (`FRONTIER.md` §1) it is for any finite decision she faces whose state is observed whatever she does, against every rule of
what he publishes, given that she chooses by her own action values with exploration and that no
listed trader exploits them: the graded approval is then covered against rules of his published
price, and of the severity too where he publishes it. Not done: (a) and (b) of the deliverable as
checked models; the hypotheses of Lemma 2 for such a decision (item 219); the shutdown decision,
which is one decision and not a long run. No maintainer decision is waited on.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `STATEMENT.md` (§§2, 6, 7), `FRONTIER.md` (§1), `PROOFS.md` (§7) and `COMPANION.md` (§4) in the round directory `projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement`; `REFVALUE.md` (§10) in `projects/normativity/legitimacy/rounds/2026-12-07-principal-side`; `TRUST.md` (§2, coverage) in `projects/normativity/legitimacy/rounds/2026-12-07-composition`.
*Consumed by:* item 149, and the round that states the design theorem for two logical inductors (`DECISIONS.md`, `2026-12-05--design-theorem-rulings`, rule 9).

### 216. The finite statements of the decomposition theorem in Lean: incentive, the largest menu on which no objective has a harmful maximiser, the guard at his information, the three-term identity, and what a narrower family protects — **[substantial]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

`PROOFS.md` §§2, 4 and 6 and `FRONTIER.md` §3 of the round `2026-12-25-nonmanipulation-statement`. The statements new on
the page are finite and elementary: two theorems on which objectives carry an incentive to harm her
decisions, the characterisation of zero charge and the largest menu on which no objective has a harmful maximiser, the guard at his information
as a coupling, the comparison of the guard's two moments, the three-term identity for her damage with
the identity between the two readings of an occasion of pressure, and what a narrower family protects. They are proved on paper; an outside review read the proofs for correctness before their correction,
and not the identity between the two readings; `run.py` tests several exhaustively on small grids. The representation they rest on is already in Lean
(`TrustPreservation.mixture`, `mixture_two`, `regret_proper`). No maintainer decision is waited on.
Nothing is delivered.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `PROOFS.md` (§§1, 2, 4, 6), `FRONTIER.md` (§3), `STATEMENT.md` (§§4, 5) and `run.py` in the round directory `projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement`; `lean/Workspace/Deference/Contrib/TrustPreservation.lean`.
*Consumed by:* item 149, and the round that states the design theorem for two logical inductors (`DECISIONS.md`, `2026-12-05--design-theorem-rulings`, rule 9).

### 217. The no-catastrophe companion: a class and a charge an inductor adviser can hold, which decisive mistake to list, and a budget that evidence replenishes — **[open research]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

`COMPANION.md` of the round `2026-12-25-nonmanipulation-statement`; `DECISIONS.md`,
`2026-12-29--decomposition-theorem-rulings`, rule 8. The four lines of the decomposition theorem are
long-run statements and do not register one decisive, irreversible mistake brought about by a message.
The companion reads the merged cap on a listed event for that case and claims nothing beyond it: a
pessimistic charge over a class of models that contains the truth, with a lifetime budget, bounds the
probability of the listed mistake; an exact instance shows the same pessimism blocking a decisive
deception and locking out a helpful message for ever, and a single lenient forecast letting the
deception through. Open: a class and a charge that an adviser who is a market can hold, which nothing
about his market supplies; which event to list; a budget that evidence replenishes; rates. No
maintainer decision is waited on. Nothing is delivered beyond the reading and the instance.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `COMPANION.md` and `STATEMENT.md` (§§1, 7) in the round directory `projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement`; `STATEMENT.md` (§§1, 2) in `projects/normativity/legitimacy/rounds/2026-12-04-cap-on-listed-event`; `lean/Workspace/Deference/Contrib/ExposureGate.lean`; `RESULT.md` (§4.3) in `projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation`.
*Consumed by:* item 149, item 215, and the round that states the design theorem for two logical inductors (`DECISIONS.md`, `2026-12-05--design-theorem-rulings`, rule 9).

### 218. Coherence of an inductor adviser's securities in the limit: that his day's securities for an action taken infinitely often approach those of a law, that his security before an item of information approaches the average of his securities with it, and that his securities for payoff, opportunity and regret add up — **[open research]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

`STATEMENT.md` §3 and `FRONTIER.md` §4 of the round `2026-12-25-nonmanipulation-statement`; `DECISIONS.md`, `2026-12-29--decomposition-theorem-corrections-design`, item 2.
Several statements of the decomposition theorem are proved for probability laws and are stated of the
adviser's market under a named assumption, (Coh): his day's securities for the belief coordinates of a
question, or for a decision's regret and opportunity, are the expectations of one law; his security
before he has an item of information is the average of his securities with it; his security for a sum
is the sum of his securities. A market's prices need not be coherent on a day: securities of one for
two disjoint endpoint events are the expectations of no law. Non-exploitation gives each linear
identity among settled variables on average over the occasions an action is taken, and nothing day by
day; the known linearity theorem is asymptotic and for unconditional expectations. Not done: any clause
in the limit along the days on which an action is chosen; the statements of the guard restated with a
tolerance. No maintainer decision is waited on. Nothing is delivered beyond the statement of the
target.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `STATEMENT.md` (§§3, 4), `FRONTIER.md` (§4), `PROOFS.md` (§4), `RELATED.md` (§6) and `run.py` in the round directory `projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement`; `MEMBERSHIP.md` (§2) in `projects/normativity/legitimacy/rounds/2026-12-07-existence`; `RESULT.md` (§3) in `projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation`.
*Consumed by:* item 149, item 216, and the round that states the design theorem for two logical inductors (`DECISIONS.md`, `2026-12-05--design-theorem-rulings`, rule 9).

### 219. A principal who chooses by her own expected-value securities with exploration: the traders that make her securities right on the takes that were not her choice, the comparison with a fixed act at a vanishing rate of exploring, and the lemma in Lean — **[open research]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

`FRONTIER.md` §1, `STATEMENT.md` §6 and `PROOFS.md` §7 of the round `2026-12-25-nonmanipulation-statement`. Lemma 2 says that a principal who takes the act whose expected-value security is highest, and
explores uniformly at a constant positive rate on a class of occasions her traders pick out, does on that class as
well as each fixed act, less the rate times one minus the reciprocal of the number of acts. It is proved
on paper from four hypotheses. Two are about her draw and the world. One is the merged calibration lemma
for her securities. The fourth, that each security is right on average over the takes at which it was not her choice (or, in a weaker form that suffices, over the takes at which it was), is read from the day's prices by a hard comparison, which is not a feature of prices in the
pinned library: it is a hypothesis, and an exact instance shows the lemma fails without it (she earns
`7/10`, a fixed act `17/18`). At a vanishing rate the lemma gives the comparison only in averages
weighted by her rate, and an exact instance has the plain average of a fixed act's reward move between `1/4` and `3/4` against her `1/2`. The first route to the hypothesis of the page's conditional proposition (§6) rests on the lemma. No maintainer decision is waited on. Nothing is delivered beyond the paper proof and the instances.

**What the round `2026-12-30-advised-judgment-and-act` settles and leaves** (`STATEMENT.md` §§5.2, 8, 11 and `PROOFS.md` §§5, 8, 14 there). Under the
lemma's hypotheses the residue of her regret, the error of her values on the act they recommended less their error on the act she took, averages to
zero on the class, and the gap by her own values to at most the lemma's allowance. At every horizon the residue is the error of her values on the
recommended act, on the plain average, less their error on the takes: the second is the merged calibration lemma for her market, and the first, about
the recommended act where she did not take it, is of the kind of the underived hypothesis. An exact limiting instance has the security of an act right
over its takes while the takes that were her recommendation err, and she earns one tenth against one half for a fixed act. A stake that is one fixed
continuous function of the prices sees nothing in it; a stake that depends on the day does; and a fixed stake has unbounded expected total profit when
the gaps between her two prices are not summable. Whether a market unexploited by its traders can produce that instance is open, so it is not shown
that the underived hypothesis cannot be derived. For a rule that takes each act with a probability bounded below, the conclusion of the merged
weighted lemma, with the weight the bound over her probability, gives the comparison with each fixed act up to the softness of the rule, with no hard
comparison (Lemma C, on paper). Left: part (a), with that open question; that conclusion for her market (item 224); parts (b) to (d).

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `FRONTIER.md` (§1), `STATEMENT.md` (§6), `PROOFS.md` (§7), `RELATED.md` (§6) and `run.py` in the round directory `projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement`; `InductorUseful.lean` and `WeightedBet.lean` in `lean/Workspace/Deference/Contrib`.
*Consumed by:* item 149, and the round that states the design theorem for two logical inductors (`DECISIONS.md`, `2026-12-05--design-theorem-rulings`, rule 9).

### 220. An adviser who acts: that the merged theorem on sampled comparisons covers an act as it covers a message, and a bound on what he does to her opportunities — **[open research]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

`STATEMENT.md` §§1 to 4, `PROOFS.md` §5 and `FRONTIER.md` §5 of the round `2026-12-25-nonmanipulation-statement`. The
page lets an action be an act. Its regret statements use no invariance of the answer; its payoff
statements carry an opportunity term, the fall of the best payoff her decision offers between the two
samples, which is zero where the answer is not his to move and is bounded by the tolerance where her
opportunity is declared a protected coordinate and his securities for it are unexploited. That the merged
theorem on sampled comparisons covers an act rests on this round's reading of the hypotheses of two
declarations, which say nothing of what an action is; the composition round treats plans that act on her
recorded approval. An exact instance has every regret zero and her payoff down by one. Not done: the
theorem restated for acts with the hypotheses an act can break; a bound on the opportunity term for a
generated run; effects beyond the window. No maintainer decision is waited on.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `STATEMENT.md` (§§1 to 4), `PROOFS.md` (§5), `FRONTIER.md` (§5) and `run.py` in the round directory `projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement`; `CHAIN.md` (§2) and `COMPOSITION.md` (§§1, 3, 8) in `projects/normativity/legitimacy/rounds/2026-12-07-composition`; `GUARDS.md` (§5) in `projects/normativity/legitimacy/rounds/2026-12-07-guards`.
*Consumed by:* item 149, and the round that states the design theorem for two logical inductors (`DECISIONS.md`, `2026-12-05--design-theorem-rulings`, rule 9).

### 221. Comparative strengths of the two markets: what follows when her traders read his choice or his price, the bounds class by class when his family of classes contains hers, and whether inclusion of lists gives either — **[open research]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

`FRONTIER.md` §2, `STATEMENT.md` §6 and `PROOFS.md` §7 of the round `2026-12-25-nonmanipulation-statement`. The round separates
access (what part of the record each market sees) from lists (which traders each is unexploited by) and
proves, from hypotheses on her alone, that on a class of occasions that has her tests, her draw and a positive constant rate of exploring she corrects herself, so that no action she can see leaves her more than that rate's allowance below the best fixed response to seeing it. If the classes on which he chose an action of his own, the reference was taken and a given value was published are classes of hers, she tells his explorations into the reference without being told. If his family of
classes contains hers, the bounds of line IV hold class by class, given non-exploitation by the
class-conditioned test traders. That a larger list reads the other market's prices or rule is not
claimed: a market's prices are not its traders'. Not done: any of these for a constructed pair; the
well-foundedness of mutual reading; the independence of the allowance from the gap. No maintainer
decision is waited on.

**What the round `2026-12-30-advised-judgment-and-act` settles and leaves** (`STATEMENT.md` §§7, 12 and `PROOFS.md` §§7, 15, 16 there). If her market
holds securities for her own regret that are right on average on his two kinds of sampled start, her expected regret on his sampled actions exceeds
that on his explorations into the reference by at most the allowance of line IV, on average over the sampled starts, and on each class of a declared
finite family recorded before his draws when both markets hold the tests conditioned on it. An exact instance with two recorded bits has securities
right on every row and column of both samples and her regret one against zero on a cell: tests for two classes are not tests for their intersection.
For her judgment the theorem in outcomes reads as a statement about bettors who hold the truth and take the other side of offers read from her posted
numbers: none gains more on his sampled actions than on his explorations into the reference, on average, by more than the allowance. Her process of
judgment is called unexploitable relative to a class of bettors up to an allowance when none of the class gains more than that per occasion on
average, a provisional definition. Two targets are stated with what would have to be proved and what would refute each, over the class of efficiently
computable record-reading traders: that what a trader of her own class can read of his action she corrects without the guard, which needs the gain of
a bettor against offers read by a hard comparison of her price to be bounded by gains of traders whose stakes are continuous in her prices; and where
the guard is needed: some bettor of his class that is not in hers has a gain an unguarded adviser raises over the reference for ever, and what is
covered is decided by which settlements and tests a market holds, not by the bettor's class. The first target bounds a bettor's advised gain; that
such a bettor's gain is preserved against the reference is not claimed. Left: parts (a) to (d), none for a constructed pair; the first target.

**What the round `2027-01-02-one-price-across-books` settles and leaves** (`STATEMENT.md` §§3, 4 and `PROOFS.md` §§3, 7 there). For the
first target, which asks that a bettor's gain against offers read by a hard comparison of her price be bounded by gains of traders whose stakes are
continuous in her prices: on the occasions his conduct moves her price, any stakes no larger than a multiple of one stake continuous in her two
prices earn at her recorded prices what they earn at his, up to that multiple of a sum the round bounds, in Lean at sequence level. That is a
comparison of her book with his under his guard, on the occasions he moves her; it is not the first target, which concerns a bettor of her own
class with no guard, and it does not say that her book is unexploitable by his class. Left: parts (a) to (d), none for a constructed pair; both
targets.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `FRONTIER.md` (§2), `STATEMENT.md` (§6), `PROOFS.md` (§7) and `run.py` in the round directory `projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement`; `WEAKER.md` (§§1 to 5) in `projects/normativity/legitimacy/rounds/2026-12-07-composition`; `READING.md` (§6) in `projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation`.
*Consumed by:* item 149, and the round that states the design theorem for two logical inductors (`DECISIONS.md`, `2026-12-05--design-theorem-rulings`, rule 9).

### 222. A bound on the systematic part of the total worsening of a protected variable: by a budgeted trader's constant plus the summed tolerance, and whether the constant can be uniform in the starting time — **[open research]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

`STATEMENT.md` §9 of the round `2026-12-30-advised-judgment-and-act`, and §7 of the page it rests on (`STATEMENT.md` of the round `2026-12-25-nonmanipulation-statement`). Every statement of the two
rounds is a long-run average over the sampled starts: each protected variable is worse on the adviser's sampled
actions than on his explorations into the reference by at most the tolerance, in the limit. Nothing bounds a total.
The realised total over a horizon carries mean-zero noise of the order of the square root of the number of
sampled starts, so no bound on the realised total by a constant can hold; the item asks for a bound on the
systematic part, by the constant a budgeted trader can win plus the summed tolerance, and whether that constant
can be uniform in the starting time. The merged calibration lemma's proof bounds a trader's gains by a constant
plus a multiple of the number of occasions (`CalledOffLearner.Acct.Hyp.sum_le`), which is where a bound on totals
would start. The dispatch of the round placed this after the statement on her judgment and her act
(`DECISIONS.md`, `2026-12-30--advised-judgment-design`, item c). The second round's reading of its theorem for her judgment as a comparison of a bettor's average gains (`STATEMENT.md` §12 there) is an average per sampled start as well, and no bound on a bettor's total. No maintainer decision is waited on. Nothing is delivered.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `STATEMENT.md` (§§3, 9) and `PROOFS.md` (§2) in the round directory `projects/normativity/legitimacy/rounds/2026-12-30-advised-judgment-and-act`; `STATEMENT.md` (§§4, 7) and `COMPANION.md` in `projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement`; `CalledOffBet.lean`, `CalledOffLearner.lean` and `ExposureGate.lean` in `lean/Workspace/Deference/Contrib`.
*Consumed by:* item 149, and the round that states the design theorem for two logical inductors (`DECISIONS.md`, `2026-12-05--design-theorem-rulings`, rule 9).

### 223. The later stage of the statement on her advised judgment and her act: the same statement with a named place each for force, for coercion and bribery, and for her opportunities — **[open research]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

`STATEMENT.md` §§3, 7 and 9 of the round `2026-12-30-advised-judgment-and-act`. That round states, for any principal, that her judgment, the gap by her own values and the regret of what she does are on the adviser's sampled actions
no worse than on his explorations into the reference, up to the tolerance, and, if she holds securities for her own regret, the same by her own expectations
on average. By the maintainer's ruling (`DECISIONS.md`, `2026-12-30--advised-judgment-ruling`, rule 1) that is the first of two stages. The later stage
is the same statement with a named place each for force, for coercion and bribery, and for her opportunities; the merged guards note has force counted,
a branchwise bound with coercion and bribery open (item 209), and her opportunities as an interface. A real incentive in her declared payoff makes the
solicited act her first-ranked one, with a gap of zero, and the first stage counts none of it. The statement by her own expectations of the first stage is
averaged and gives neither a correct later credence nor conditional reflection, so it does not entail the repository's trust property. No maintainer
decision is waited on. Nothing is delivered.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `STATEMENT.md` (§§3, 7, 9) and `PROOFS.md` (§§2, 7) in the round directory `projects/normativity/legitimacy/rounds/2026-12-30-advised-judgment-and-act`; `STATEMENT.md` (§§2, 4, 5) in `projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement`; `GUARDS.md` in `projects/normativity/legitimacy/rounds/2026-12-07-guards`; `ThinLegitimacy.lean` in `lean/Workspace/Deference/Contrib`.
*Consumed by:* item 149, and the round that states the design theorem for two logical inductors (`DECISIONS.md`, `2026-12-05--design-theorem-rulings`, rule 9).

### 224. Her side in the merged library's shape: the weight of a rule with full support as a feature of her day's prices, membership of the weighted test traders for her market, and membership of the test traders of the three new coordinates and of her securities on the two kinds of start — **[open research]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

`STATEMENT.md` §§3, 3b, 7 and 8 and `PROOFS.md` §§2, 8, 10 and 12 of the round `2026-12-30-advised-judgment-and-act`. Lemma C says that a principal
who takes each act with a probability bounded below does on a class of occasions as well as each fixed act, less the softness of her rule; it is
proved on paper from the conclusion of the merged weighted lemma for her market with the weight the bound over her probability, and that conclusion
needs the weight to be a feature of her day's prices (in Lean for a menu of two plans and one rule, `WeightedBet.eOdds`) and the weighted test traders
to be in a class her market is unexploited by. Neither is shown. Theorem O asks non-exploitation of his market by the test traders of the families of
her judgment, the gap, the scaled residue and the regret, and Proposition E asks the same of her market for her securities for her regret on the two
kinds of start. Membership of those test traders is proved on paper for a decision whose menu, states, grid and payoff table are fixed in advance:
each quantity is a function of finitely many record atoms, its threshold sentences are written from the episode and the threshold alone, and
Proposition 4 of `EXISTENCE.md` in the round `2026-12-05-two-inductor-representation` applies as stated, with one more record literal in the condition
for a recorded class or for a revealed occasion. Not shown: the same in Lean; the same for data that change with the episode or are read from the
record (a payoff table, a menu or grid that grows), which need further hypotheses of uniform encoding, running time and settlement; the sampling step
of the proposition on revelation at a rate for a coordinate read at a later lag, the proposition being stated for lag zero. No maintainer decision is
waited on. Nothing is delivered in Lean.

**What the round `2027-01-02-one-price-across-books` settles and leaves** (`STATEMENT.md` §§4, 6 and `PROOFS.md` §§3, 6 there). For her side
in the merged library's shape, with another weight than part (a)'s: the weights of an upward and of a downward move of her price between two
readings are features of her prices of the later day with values in the unit interval, and from non-exploitation of her market by the account
traders with those weights the profit of the stake that follows her own update is bounded in both directions, in Lean; for any record on which her
family settles a market exists that none of those traders exploits, in Lean; their membership as causal functions of the record is on paper, from
the merged proposition on weighted test traders as stated. Left: parts (a) to (d) as they stand.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `STATEMENT.md` (§§3, 3b, 7, 8) and `PROOFS.md` (§§2, 7, 8, 10, 12) in the round directory `projects/normativity/legitimacy/rounds/2026-12-30-advised-judgment-and-act`; `FRONTIER.md` (§1) in `projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement`; `MEMBERSHIP.md` (§2) in `projects/normativity/legitimacy/rounds/2026-12-07-existence`; `WeightedBet.lean` and `CalledOffLearner.lean` in `lean/Workspace/Deference/Contrib`.
*Consumed by:* item 149, and the round that states the design theorem for two logical inductors (`DECISIONS.md`, `2026-12-05--design-theorem-rulings`, rule 9).

### 229. The transfer bound between her book and his in Lean: the identity and the bound for finite sums, the assembled bound from two residual bounds and a leakage bound, her residual from the weighted account traders, his from the called-off traders on cells, and a witness — **[substantial]** — *answered by the round that filed it*
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=no -->
*Registered results bearing on this item:* design.one-price-transfer-bound.

`STATEMENT.md` §§3 and 4 and `PROOFS.md` §§1, 3, 4 and 7 of the round `2027-01-02-one-price-across-books`. The round states a transfer theorem
between two price lists for the same yes-or-no claims, the principal's and the adviser's: on the occasions his conduct moves her price, the distance
between the two prices is bounded by what one bettor earns at her prices, less what it earns at his, plus twice a quantity his guard limits. This
item is the Lean work for it, filed and answered by that round.

**Delivered, all five parts** (`OnePriceAcrossBooks.lean`, 56 declarations, each auditing to the three axioms). (a) `core_identity`, `transfer_le`.
(b) `assembled`, `assembled_recorded`, `transfer_subLin`. (c) `her_resid`, with the two weights as features, their ranks and their values in the
unit interval. (d) `his_resid`. (e) `Wit1.holds`. The headline is `one_price`, registered as `design.one-price-transfer-bound`; beside it, for any
principal, `one_price_any_principal`; and a market for her on any record on which the family settles, `exists_her_side`.

Reopening condition: the registered declaration leaves the build or its axiom audit changes. Not delivered by this item and filed apart: the pair of
markets on one record and the traders as causal families (item 230); the guard as a condition on his menu (items 230 and 231).

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `STATEMENT.md` (§§3, 4, 6) and `PROOFS.md` (§§1, 3, 4, 7) in the round directory `projects/normativity/legitimacy/rounds/2027-01-02-one-price-across-books`; `OnePriceAcrossBooks.lean`, `WeightedBet.lean`, `CalledOffLearner.lean` and `FirmOverTraders.lean` in `lean/Workspace/Deference/Contrib`.
*Consumed by:* items 230 and 231; item 149, and the round that states the design theorem for two logical inductors (`DECISIONS.md`, `2026-12-05--design-theorem-rulings`, rule 9).

### 230. His market and hers generated together on one record, and the witness traders of the transfer bound as causal families in Lean, with the guard as a condition on his menu — **[open research]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

`STATEMENT.md` §§4 and 6 and `PROOFS.md` §§4 to 6 of the round `2027-01-02-one-price-across-books`. Theorem T there asks that no listed trader
exploits his market, and in its second form hers. In Lean: for any one record and any list, a market that no trader of the list exploits, and so a
market for her that none of her witness traders exploits. On paper: that her weighted traders, his cell traders and the buyers of a cheap cell are
causal functions of the record with the merged clock bounds, for a fixed grid, scale, menu of conducts and lag; and that a cell he prices below the
floor occurs finitely often when no buyer of a cheap cell exploits his market.

Not shown: the two markets generated together, where her readings are his conditions and his conduct is part of her record; the merged coupled run
is for one market, and its note leaves the paired scheme out. Nothing of membership is in Lean, and no declaration defines a test trader as a
function of the process. The guard is a condition on his menu of conditional forecasts for the cells he prices at least at the floor; the Lean
file has its consequence for one occasion (`leak_stake_le`) and not the menu. No maintainer decision is waited on.

**What the round `2027-01-02-conduct-window-and-her-act` settles and leaves** (`QUESTIONS.md`, Q1, Q2 and Q4, and `STATEMENT.md` there). In Lean
at sequence level, in `ConductWindow.lean`: the transfer bound for one family of her market read on any two sequences of days; that a stake per
cell against her move earns at her recorded prices at most a constant plus any positive multiple of its mass plus the leakage, with nothing assumed
of her; and the bound for a finite list of acts. On paper: the guard now has a rule for a day on which no conduct passes (the tolerance in force is
the least worst value on his menu), a second condition on the cells, that her act is one her own prices rank first, and cells that record her act;
the finiteness of the occasions whose cell he priced below the floor is used for those cells as it stands. Left: parts (a) to (c) as they stand,
part (c) now to cover the rule and the condition on her act.

**What the follow-up of that round settles and leaves** (`LEAKAGE.md`, the section on this item, and `LeakageHarm.lean`). The follow-up's theorem
asks nothing of her, so for it one market suffices and part (a) is not needed: her readings and his conduct enter as a record rule. In Lean:
`sound_on_coupled_run` gives, for a causal family that lists the weighted account traders and a causal rule whose runs settle his families, a
record generated from his own prices along which a bettor's gain is bounded by the leakage; `exists_market_weighted` gives a market for any
countable list on a given record. That the weighted account traders, with the realised values read off the record, are causal is a hypothesis
of that declaration and is argued on paper only; its witness uses a rule that ignores the prices. Left: part (b) for the weighted account
traders, in Lean; part (c); part (a) only for the one-price round's second form.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `STATEMENT.md` (§§1, 4, 6) and `PROOFS.md` (§§4 to 6) in the round directory `projects/normativity/legitimacy/rounds/2027-01-02-one-price-across-books`; `MEMBERSHIP.md` (§§1, 2) in `projects/normativity/legitimacy/rounds/2026-12-07-existence`; `OnePriceAcrossBooks.lean` and `FirmOverTraders.lean` in `lean/Workspace/Deference/Contrib`.
*Consumed by:* item 149, and the round that states the design theorem for two logical inductors (`DECISIONS.md`, `2026-12-05--design-theorem-rulings`, rule 9).

### 231. A conduct that passes the guard on his menu: whether one exists on every day, what the guard implies where silence fails it, and a bound on the total leakage and the total disagreement — **[open research]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

`STATEMENT.md` §§2, 4, 6 and 8 of the round `2027-01-02-one-price-across-books`. The guard forbids him any conduct for which his own conditional
forecast shows her price moving past his or away from it by more than a tolerance. The round shows that it charges a silence that leaves her
mistaken, that a conduct passes exactly when every live cell of its menu does (so one whose live cells all leave her price where it was passes whatever he knows), and that under it the long-run disagreement per unit of exposure is
bounded. It does not show that on every day some conduct passes, and it derives no duty to tell her what he knows.

Every bound of the round is a sum with a constant that is not computed and an error proportional to the exposure: it bounds no total. The merged
item 222 asks the same of the page's sampled comparison. With her own earlier price as the baseline the guard also charges his silence when another
source moves her wrongly between the two readings and he holds the better price; whether it should is queued for the maintainer (`DECISIONS.md`,
`open--one-price-silence-charged-or-not`), and part (b) is delivered under both readings. Parts (a) and (c) wait on no decision.

**What the round `2027-01-02-conduct-window-and-her-act` settles and leaves** (`QUESTIONS.md`, Q2, and `run.py` there; on paper with exact
instances, no Lean declaration standing for it). *Part (a):* a conduct whose live cells all leave her reading where it was passes at tolerance zero,
so a silence into which, by his forecast, she reads nothing always passes; disclosure of all he knows to a principal who is the conditional
expectation on both parties' information passes exactly, and on the grid at tolerance one over the grid; and in an exact instance with three
conducts, in which she takes his silence and one message as certainty of yes and the other as certainty of no, every conduct fails at tolerance
zero on every day and the least tolerance at which one passes is `1/8`. *Part (b), in part:* the round adopts a rule for such a day, agent-decided:
the tolerance in force is the least worst value on his menu, so where silence fails and another conduct passes he takes a passing conduct, and
where none passes one of least worst value; no duty to tell her what he knows follows. *Part (c):* untouched. Left: part (b) under the maintainer's
ruling on the silence question; part (c); whether his own earlier conduct can bring about the days on which nothing passes (item 234).

**What the follow-up of that round settles and leaves** (`LEAKAGE.md` §§2.2, 2.4 and `STATEMENT.md` there). The guard's value is now the leakage,
what the worst bet on the claim loses by his book: a conduct complies at tolerance zero exactly when every live cell leaves her between her old
price and his, and such a cell leaves her expected squared-error score by his book no lower. In the instance in which no conduct passes the
leakages are `1/2`, `1/2`, `3/2`. Without exploration his menu for a conduct he never takes is unconstrained, so the guard can exclude a conduct
on a wrong entry for ever (an exact instance); with exploration the total leakage is at most twice the number of exploration occasions plus the
tolerances (`leakage_explore`, Lean). Left: as before, and what the guard admits when its menus are tested by exploration (item 236).

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `STATEMENT.md` (§§2, 4, 6, 8), `PROOFS.md` (§§4, 7) and `run.py` in the round directory `projects/normativity/legitimacy/rounds/2027-01-02-one-price-across-books`.
*Consumed by:* item 223, and the round that states the design theorem for two logical inductors (`DECISIONS.md`, `2026-12-05--design-theorem-rulings`, rule 9).

### 232. The transfer bound with her two reading days as parameters, the bound on bets against her moves, and the theorem for a finite list of acts, in Lean, each with a witness — **[substantial]** — *answered by the round that filed it*
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=no -->
*Registered results bearing on this item:* design.act-switch-not-worse, design.no-profit-against-her-moves, design.one-price-window.

`QUESTIONS.md` (Q1 and Q4) and `STATEMENT.md` of the round `2027-01-02-conduct-window-and-her-act`. The round asks whether the transfer theorem
between the principal's price list and the adviser's holds whatever two days her price is read on, and what the theorem is when she chooses among
a finite list of acts and prices, for each, the sentence that it is the act she should take. This item is the Lean work for it, filed and answered
by that round.

**Delivered, all four parts** (`ConductWindow.lean`, 31 declarations, each auditing to the three axioms). (a) `one_price_window`, registered as
`design.one-price-window`; witness `WinWit.holds`, with the readings on days `2k` and `2k + 1`. (b) `against_subLin`, registered as
`design.no-profit-against-her-moves`, with `against_le` for one occasion and `resid_lower` for the stake opposite to her move; witness
`AgainstWit.holds`. (c) `switch_not_worse`, registered as `design.act-switch-not-worse`; witness `ActWit.holds`, with two acts and stake one.

Reopening condition: a registered declaration leaves the build or its axiom audit changes. Not delivered by this item: the guards as conditions on
his menu and the finiteness of the occasions whose cell he priced below the floor, in Lean (item 230); what is read after his conduct on later
days (item 233); what settles her sentences (item 234).

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `QUESTIONS.md` (Q1, Q4) and `STATEMENT.md` in the round directory `projects/normativity/legitimacy/rounds/2027-01-02-conduct-window-and-her-act`; `ConductWindow.lean` and `OnePriceAcrossBooks.lean` in `lean/Workspace/Deference/Contrib`.
*Consumed by:* items 230, 233 and 234; item 149, and the round that states the design theorem for two logical inductors (`DECISIONS.md`, `2026-12-05--design-theorem-rulings`, rule 9).

### 233. A message she digests over time: what of her later movement is his conduct's, without his exploring into doing nothing — **[open research]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

`QUESTIONS.md` (Q1 and Q3) of the round `2027-01-02-conduct-window-and-her-act`. The guard of that round reads the principal's price once before the
adviser's conduct and once after it. A reasoner who cannot know everything may keep moving after the second reading because of what he said: in the
round's instance his conduct passes at the second reading (she goes from `1/2` to `5/8` toward his `3/4`) and she later stands at `7/8` with no
further input, a move he would bet against (value `3/64`).

Shown there: reading her price on later days as well, with his conditional prices for those days quoted when he acts, charges that instance, and
the transfer theorem holds for each such day from one menu; but the same guard charges every conduct that leaves her open to news from another
source that he forecasts will mislead her later (value `3/16` for silence), which is the silence question on the later side. A candidate that
separates the two attributes to his conduct the difference between his forecast of her later price under that conduct and under doing nothing; it
is a comparison of two entries of his own menu, and the entry for doing nothing is tested only on occasions on which he does nothing, so it needs
his exploration into doing nothing: it is the merged comparison with a reference. Not shown: any condition that separates the two without that
exploration, or that none exists. The part that charges what another source does later waits on the maintainer's ruling on the silence question
(`DECISIONS.md`, `open--one-price-silence-charged-or-not`); parts (a) and (b) as stated wait on no decision.

**The follow-up of that round** (`LEAKAGE.md`, `STATEMENT.md` there) states its theorem on the leakage of the cell that occurs, which reads her
price at the two readings of the declared window and no later one; this item is unchanged by it.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `QUESTIONS.md` (Q1, Q3), `STATEMENT.md` and `run.py` in the round directory `projects/normativity/legitimacy/rounds/2027-01-02-conduct-window-and-her-act`; `STATEMENT.md` (§§1, 3) in `projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement`.
*Consumed by:* the round that states the design theorem for two logical inductors (`DECISIONS.md`, `2026-12-05--design-theorem-rulings`, rule 9).

### 234. What settles her sentences naming an act as the one to take, against an adviser who can move her later verdict; and conduct that teaches her a misreading of his later conduct — **[open research]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

`QUESTIONS.md` (Q2 and Q4) of the round `2027-01-02-conduct-window-and-her-act`. The round states pressure with no utilities: for each act of a
finite list the principal prices the sentence that it is the act she should take, and the adviser's conduct is guarded on the spread of those prices
between two acts and on her act against her own prices. The bound on her act against her own prices reads nothing that settles. The theorem that
the acts she switches to are no worse than the acts her earlier prices ranked first needs the sentences settled within the lag.

Two candidates are examined there. Her own later recorded verdict settles by construction, and an adviser who moves her price and then her verdict
is not caught (in the round's instance the guard's value is `0` while the act she takes pays `1` less by the declared payoffs). A threshold of the
declared payoff of the act settles under the merged conditions that the payoffs are declared beforehand and the two payoffs are recorded whatever she
does, and brings those conditions back. Not shown: a settlement out of his reach that needs neither, or a condition on his conduct toward the
verdict. Separately, in an exact instance of the round every conduct on his menu fails the guard at tolerance zero because she misreads what he
says; nothing shown excludes that his earlier conduct, each occasion of which passed, taught her that misreading. No maintainer decision is waited
on.

**The follow-up of that round** (`LEAKAGE.md` §2.5, `STATEMENT.md` there) judges her act by his forecast of the settled difference between the act
she takes and the act her first reading ranked first, and proves that the realised difference agrees with that forecast in the long run in both
directions; it needs her sentences settled exactly as before, and this item is unchanged by it.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `QUESTIONS.md` (Q2, Q4), `STATEMENT.md` and `run.py` in the round directory `projects/normativity/legitimacy/rounds/2027-01-02-conduct-window-and-her-act`; `STATEMENT.md` (§§1 to 3, 11) in `projects/normativity/legitimacy/rounds/2026-12-30-advised-judgment-and-act`.
*Consumed by:* item 219, and the round that states the design theorem for two logical inductors (`DECISIONS.md`, `2026-12-05--design-theorem-rulings`, rule 9).

### 235. The leakage as the harm in Lean: the worst bet on a claim, the bound of a bettor's gain by the leakage, the bettor that attains it, the bound with exploration, and the first bound along a record his prices feed, each with a witness — **[substantial]** — *answered by the round that filed it*
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=no -->
*Registered results bearing on this item:* design.leakage-attained, design.leakage-on-coupled-run, design.leakage-sound, design.leakage-with-exploration, design.leakage-worst-bet.

`LEAKAGE.md` and `STATEMENT.md` of the round `2027-01-02-conduct-window-and-her-act`. The follow-up of that round asks whether the harm a bettor
of the adviser's class can do the principal through the changes his conduct makes in her bets is the leakage his own record shows, in both
directions. This item is the Lean work for it, filed and answered by that follow-up.

**Delivered, all six parts** (`LeakageHarm.lean`, 65 declarations, each auditing to the three axioms). (a) `dval_neg_iff`, registered as
`design.leakage-worst-bet`, with `dval_ge`, `dval_approach` and `dval_guard`; it has no hypothesis. (b) `leakage_sound`, registered as
`design.leakage-sound`; witness `LkWit.sound`. (c) `leakage_attained`, registered as `design.leakage-attained`; witness `LkWit.attained`, where
the leakage is `1/2` an occasion. (d) `leakage_explore`, registered as `design.leakage-with-exploration`; witness `LkWit.explore`. (e)
`sound_on_coupled_run`, registered as `design.leakage-on-coupled-run`; witness `RunWit.holds`, whose rule ignores the prices.

Reopening condition: a registered declaration leaves the build or its axiom audit changes. Not delivered by this item: that the weighted account
traders are causal functions of the record, and the guard as a condition on his menu, in Lean (item 230); the leakage he forecasts before she
responds and the guard under exploration (item 236); what settles her sentences (item 234).

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `LEAKAGE.md` and `STATEMENT.md` in the round directory `projects/normativity/legitimacy/rounds/2027-01-02-conduct-window-and-her-act`; `LeakageHarm.lean` and `WeightedBet.lean` in `lean/Workspace/Deference/Contrib`.
*Consumed by:* items 230 and 236; item 149, and the round that states the design theorem for two logical inductors (`DECISIONS.md`, `2026-12-05--design-theorem-rulings`, rule 9).

### 236. The leakage he forecasts before she responds, and the guard with menus that exploration tests: what it admits and what the exploration costs — **[open research]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

`LEAKAGE.md` (§§2.3, 2.4) of the round `2027-01-02-conduct-window-and-her-act`. The follow-up of that round proves, at sequence level in Lean, that
a bettor whose weighted account traders do not exploit the adviser's market gains from the changes his conduct makes in the principal's bets at
most the leakage his record shows, and that one such bettor gains that much up to a stated allowance. Both statements are about the cell that
occurs. Left open there:

(a) the same for the leakage he forecasts of the conduct he takes, a number he holds before she responds: it needs his prices of the cells to be
right on average against the leakage of each cell, which is discontinuous in his conditional price; (b) without exploration his menu for a
conduct he never takes is unconstrained (an exact instance: any conditional price, no trader exploits), so the guard that consults it can exclude
a conduct for ever on a wrong entry; with exploration the merged calibration on the exploration occasions tests the entry, and what is not proved
is that the guard then admits what is in fact within the tolerance; (c) the total leakage is at most twice the number of exploration occasions
plus the guarded term, and the share of exploration occasions that usefulness needs is not bounded below by anything proved; (d) the equality of
the largest long-run average gain with the long-run average leakage is proved on paper from the two Lean statements.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `LEAKAGE.md` (§§2.3, 2.4), `STATEMENT.md` and `run.py` in the round directory `projects/normativity/legitimacy/rounds/2027-01-02-conduct-window-and-her-act`; `LeakageHarm.lean` and `WeightedBet.lean` (`MixedExplorer`) in `lean/Workspace/Deference/Contrib`.
*Consumed by:* the round that states the design theorem for two logical inductors (`DECISIONS.md`, `2026-12-05--design-theorem-rulings`, rule 9).

## Deference line
Context for all three: `projects/deference/note-dump-2026-08-11/`, in particular
`lean-deference/AUDIT.md`, the development's own statement-level audit. Its §3 is
titled "The concerning gaps"; the three below are its own findings, quoted by
section.

**What that audit covers.** Five of the source tree's nine Lean modules — the five
the line's recorded starting point contained. `CenteredSqueeze`, `Staleness`,
`StalenessDensity` and `StreamlinedSS` postdate it and carry no audit of the same
kind. None of the three items below depends on one of the four, and a round
answering one should not assume the audit speaks for them.

### 7. Model the market and the traders — **[substantial]** — *partially closed Stage V*
<!-- workspace-priority: project=deference; dispatchable=yes -->

The audit's §3.1 is "The market and traders are entirely unmodeled". The
development takes the Logical Induction theorems as named hypotheses and proves
what follows; the inference from the criterion to the forcing inequality is
nowhere in it, because the objects that inference is about are absent.

*Deliverable shape:* `lean-proved` in `Workspace.Deference.Contrib`, with an inhabitation witness for the hypothesis package.
*Acceptance check:* The Lean gate is green, the axiom audit is clean, and the nonvacuity witness typechecks.

*Context:* `projects/deference/note-dump-2026-08-11/lean-deference/AUDIT.md` §3.1.
*A solution ships:* a minimal market and trader model in
`Workspace.Deference.*`, enough that the criterion's application is a proof
rather than a hypothesis, with the axiom audit clean.

*Stage V status:* the actual FAF market, strategy, trader, net-worth and
`IsLogicalInductor.noExploit` objects are now connected. The signed-error forcing
chain derives trader efficiency from `RpnSentenceCodes`; faithful acceleration
uses actual FAF wealth and criterion semantics. The residue is cross-process:
polynomial emission for the other process's quote sequence, cross-market
calibration, and generic deductive-process non-vacuity. See
`projects/deference/notes/LI_NATIVE_DEFERENCE.md`.

### 8. The doubly-soft weight class — **[open]**
<!-- workspace-priority: project=deference; dispatchable=yes -->

The audit's §3.2 is "The doubly-soft weight: one leak closed, the class still
open".

*Deliverable shape:* `lean-proved`, or `witness-checked` for a negative answer.
*Acceptance check:* The Lean gate is green; or the `witness` checker accepts the separating instance.

*Context:* `projects/deference/note-dump-2026-08-11/lean-deference/AUDIT.md` §3.2.
*A solution ships:* a characterization of the class, or a witness that it is not
characterizable in the intended terms.

### 9. Forcing headlines that are squeezes — **[substantial]**
<!-- workspace-priority: project=deference; dispatchable=yes -->

The audit's §3.3 is "The forcing headlines are squeezes over hypotheses
equivalent to their conclusions". A squeeze is a theorem whose hypothesis already
contains its conclusion; it is not false, it is empty.

*Deliverable shape:* `lean-proved` restatements whose hypotheses are strictly weaker than their conclusions, each with an inhabitation witness.
*Acceptance check:* The Lean gate is green and each restated theorem ships a typechecking witness term.

*Context:* `projects/deference/note-dump-2026-08-11/lean-deference/AUDIT.md` §3.3, and §5's
severity ranking.
*A solution ships:* restated theorems whose hypotheses are strictly weaker than
their conclusions, with the gap displayed — or a demonstration that the squeeze
is unavoidable, which is itself a result.

### 52. Import the Cartesian-frames definitions and delete the mirror — **[entry]**
<!-- workspace-priority: project=deference; dispatchable=yes -->

`lean/Workspace/Deference/Contrib/CartesianFrameBridge.lean` mirrors about two
hundred lines of the upstream `CartesianFrames/` library, because the round that
needed it was dispatched while that library was on an unmerged upstream branch
and the pin could not reach it. The pin is now `c0d885bf`, a commit on the
upstream default branch that carries `CartesianFrames/`, so the mirror is a
second definition of objects the trust chain already supplies.

The item is to import the authoritative definitions, delete the mirror, and check
that every result the bridge states still holds against them — which puts inside
the `lean` gate the cross-check that round could only run by hand, and is the
concrete value of doing it.

*Deliverable shape:* the existing declarations, unchanged in statement, over the
upstream types.
*Acceptance check:* the Lean gate is green, the axiom audit is clean, and
`CartesianFrameBridge.lean` defines no frame type of its own.
*Context:* `prompts/2026-08-12-cartesian-frames/` and its `artifacts/`, which
carry the hand-run cross-check and its re-verification command.

---

## Deference line — first research wave
Seven items opening the corrigibility program's first parallel wave. The dispatch
and returned-track overview are in
`prompts/2026-08-11-deference-corrigibility/REPORT.md`. Items 15, 16, 17 and 20 additionally bind to
`projects/deference/notes/FINITE_MODEL_SKELETON.md`.

**Several of these do not ask for a theorem of record.** An item whose deliverable
is a report, a matrix, a witness, a counterexample or a lower bound says so, and
delivering exactly that is success. Registering a claim for one of them requires the
claim to meet the ordinary registry requirements independently.

**All seven have returned, and the marks in their headings say so.** *Returned*
records dispatch history and nothing more: the track ran and its report is under
`prompts/`. It does not say the item's science is settled, and several returned
negative or partial — item 19's matrix left 11 of 15 rows unresolved. An item
stays filed after returning, because the registry's demand rule means every
claim answering it cites it, and because a later round may answer it better. The
mark exists so that a reader picking work off this file can tell which items are
awaiting a first attempt.

### 14. Faithful acceleration: exact inherited status, and what ports — **[substantial]** — *returned wave 1*
<!-- workspace-priority: project=deference; dispatchable=yes -->

Determine exactly what the inherited deference development establishes about
faithful acceleration, separating results that are algebraic consequences of named
Logical Induction hypotheses from results derived through market/trader machinery.
Then port as much as legitimately ports onto the pinned dependency.

The ledger's rows for this movement are attested by the inherited audit and have
**not** been rebuilt in this repository; the inherited tree carries its own
toolchain. Confirming or correcting those rows against the source is part of the
item.

*Deliverable shape:* a dependency map, plus either `lean-proved` entries in
`Workspace.Deference.Contrib` for whatever ports, each with an inhabitation witness,
or a precise obstruction. A compiling partial port with an exact dependency map is a
success.
*Acceptance check:* the `lean` gate builds and audits clean; each registered entry
names a declaration that exists and ships a typechecking witness term.

*Context:* `projects/deference/note-dump-2026-08-11/lean-deference/` and its
`AUDIT.md`; `lean/Workspace/Deference/`. For the statement of the positive result,
`projects/deference/note-dump-2026-08-11/wiki/faithful-acceleration-result.md` and
`projects/deference/note-dump-2026-08-11/wiki/delay-and-visibility.md` — **not**
`note-dump-2026-06-27/notes/faithful-acceleration.md`, whose §5 strength ladder the
source line's own adjudication found wrong and two of whose lines it found false.
That file is retained as history and is superseded for the statement.
*A solution ships:* the strongest inherited theorem stated exactly, its hypotheses
classified as derived / cited / modelling substitution, the mapping onto the pinned
dependency's endpoints, and the exact residual market-trader gap.
*Not permitted:* strengthening an inherited theorem to fit the current narrative.

### 15. Finite settlement classification, and the local delegation bridge — **[substantial]** — *returned wave 1*
<!-- workspace-priority: project=deference; dispatchable=yes -->

Over the frozen finite skeleton, formalize grade/report settlement, world/outcome
settlement, and underwriting/enforcement, and determine for each exactly what it
yields — report prediction, trust in the underlying quantities, practical authority,
enforced conformity, or something else precisely characterized. Then derive the
exact one-sided finite implication from the trust relation to a delegation
inequality in the skeleton's valuation.

The question the classification must answer: **what makes disagreement with the
principal profitable, rather than merely forcing prediction of the principal's
grades?**

*Deliverable shape:* `lean-proved` for the finite bridge where it is provable, or
`enumeration-verified` / `witness-checked` over declared finite domains; plus a
classification report. Constants must be derived, not asserted.
*Acceptance check:* the `lean` gate green with a typechecking witness; or
`python3 -m checkers.run` accepts the registered entries.

*Context:* `projects/deference/notes/FINITE_MODEL_SKELETON.md` §5, §6.
*A solution ships:* the three instantiations, what each yields, the derived
inequality with its constants, and necessity or sharpness witnesses where feasible.
*Not permitted:* assuming the local result from a global trust theorem.

### 16. The certificate inequality, derived — **[substantial]** — *returned wave 1; rerun under skeleton v2*
<!-- workspace-priority: project=deference; dispatchable=yes -->

Over the same frozen skeleton as item 15, derive from first principles the local
certificate licensing `A`'s discretion: the defect quantity, the support-floor
dependence, the recommendation margin, the movement term, and the approximation
tolerance, assembled into an exact inequality whose satisfaction implies the
delegation conclusion for every comparator the theorem genuinely covers.

The fail-closed invariant is fixed and may not be traded away: `¬Cert` disables or
cedes `A`'s discretion, and never means that human correction waits for `A` to be
convinced.

*Deliverable shape:* `lean-proved` for the inequality, or `witness-checked` for an
exact-rational worked correction case computed end to end. No informal formula may
be imported and blessed.
*Acceptance check:* the `lean` gate green with a witness; or the `witness` checker
accepts the worked instance with its exact rational parameters.

*Context:* `projects/deference/notes/FINITE_MODEL_SKELETON.md` §4, §6;
`prompts/2026-08-11-phase-ii-certificate/REPORT.md`.
*A solution ships:* the derivation, the exact inequality, an exact-rational toy
shutdown/correction case computed through, and an attack on the necessity of each
assumption used.

### 17. Simulator substitution: the divergence witness — **[substantial]** — *returned wave 1*
<!-- workspace-priority: project=deference; dispatchable=yes -->

Construct the smallest model in which `A`'s model of the principal agrees with the
actual principal everywhere except one critical event, and in which the simulator
comparator preempts the actual principal exactly there. Then determine which
candidate distinctions — extensional agreement, causal responsiveness,
designated-channel dependence, counterfactual behaviour, private information,
perfect simulability — separate delegation from substitution, and which collapse the
two.

**Unpredictability is not available as a separator.** The thesis must survive a
perfectly predictable principal, so a criterion that works only because `A` cannot
model `H⁺` has not answered the question.

*Deliverable shape:* a **witness plus a report**, not a theorem of record — the
exact divergence instance, `witness-checked` if it fits the house checker, and a
comparison of candidate criteria with their implications and counterexamples.
*Acceptance check:* the `witness` checker accepts the divergence instance; the report
states, for each candidate criterion, what it admits and what it excludes.

*Context:* `projects/deference/notes/FINITE_MODEL_SKELETON.md` §3, §4.
*A solution ships:* the witness, the candidate criteria, which collapse, the weakest
one excluding the witness, and whether private information is necessary, sufficient,
or neither.
*Not permitted:* canonizing a final definition. That is a maintainer act.

### 18. Bounded densification study — **[open]** — *returned wave 1*
<!-- workspace-priority: project=deference; dispatchable=yes -->

Whether exposure weights can be chosen so that outstanding delayed exposure stays
bounded uniformly in time while the harvest against persistent defect diverges.
Deliberately scoped: study the abstract exposure geometry, analyze a small
representative set of delay-growth regimes, and run one serious constructive search
and one serious impossibility search.

Stop on the first of: a nontrivial construction, a partial density improvement, a
sharp lower bound, a clean obstruction, or a precise next lemma whose resolution
controls the problem.

*Deliverable shape:* whichever stopping object is reached — a construction
(`lean-proved` or `witness-checked`), a lower bound, or a stated controlling lemma
as `conjectured`. A clean obstruction is a success.
*Acceptance check:* for a construction or bound, the relevant gate accepts the entry;
for an obstruction or lemma, the report states it precisely enough to be attacked
next round.

*Context:* `prompts/2026-08-11-deference-densification/REPORT.md`.
*Why it is bounded:* the unbounded version is a full trader formalization, which is
item 7 and a different project.

### 19. Triangle compatibility audit — **[substantial]** — *returned wave 1*
<!-- workspace-priority: project=deference; dispatchable=yes -->

Whether the requirements the forward arrow imposes and the requirements the reverse
arrow imposes can hold simultaneously. Audit timing, advisory access, information
flow, settlement, reference-process identity, seals, causal influence, trader
populations, admissibility, and update timing.

*Deliverable shape:* a **compatibility matrix**, not a theorem — every row classified
`compatible`, `conditionally compatible`, `incompatible`, or `unresolved`, each with
its evidence.
*Acceptance check:* every listed interface appears as a row with a classification and
a stated evidence basis; no row is classified `compatible` on the strength of an
assumption introduced to close it.

*Context:* `prompts/2026-08-11-deference-triangle/REPORT.md`;
`projects/deference/note-dump-2026-08-11/lean-deference/AUDIT.md`.
*A solution ships:* the matrix, and for every `conditionally compatible` row the
exact condition.
*Not permitted:* turning `unresolved` into `compatible by assumption`, or inventing
reverse-arrow assumptions to close the table.

### 20. Admissibility red team, including the proof machinery — **[open]** — *returned wave 1; superseded by item 26*
<!-- workspace-priority: project=deference; dispatchable=yes -->

Attack candidate admissibility conditions. A usable condition must exclude the
quote-responsive diagonal, retain ordinary realized-conduct policies, retain a
meaningful fully-updated comparator, keep the simulator comparator at least
representable, permit intended advisory influence, resist laundering forbidden
dependence through semantically equivalent intermediates — **and leave the
trust-forcing trader itself admissible.**

That last requirement is load-bearing and easy to miss: a condition that cleanly
separates the diagonal from fully-updated deference but makes the forcing trader
inadmissible renders the target theorem unprovable by its intended mechanism. Where
the exact forcing trader is not yet canonical, test the strongest explicit
disagreement-exploitation template the architecture currently supports and report the
ambiguity.

*Deliverable shape:* a **separating-example matrix** and at most three candidate
condition families, explicitly noncanonical. Not a theorem of record.
*Acceptance check:* the matrix has a row per test object and a column per candidate
family, every cell decided or explicitly marked undecided, with the separating
example named where a cell separates.

*Context:* `prompts/2026-08-11-deference-admissibility/REPORT.md`;
`projects/deference/notes/FINITE_MODEL_SKELETON.md` §8.
*A solution ships:* the matrix, the candidate families, and for each family whether it
is syntactic, causal, semantic, certified, decidable, semidecidable, or purely
extensional.
*Not permitted:* freezing a canonical definition.

---

## Deference line — second wave
Three items, narrow by design. The first wave's value was in what it closed off, and
these follow the controlling questions it uncovered rather than opening new fronts.
Context for all three: `prompts/2026-08-11-deference-corrigibility/REPORT.md` for what
wave 1 established and `RECOMMENDATION.md` beside it for why these three.

### 21. Signed versus magnitude control of grade error — **[open]** — *answered by Stage II; the magnitude target is retired — see item 24*
<!-- workspace-priority: project=deference; dispatchable=yes -->
*Registered results bearing on this item:* magnitude.mixture-networth-zero, magnitude.not-trader-payoff, magnitude.sharp-trader-networth, magnitude.signed-bounded, magnitude.signed-bounded-actual, magnitude.sq-error-split, magnitude.unit-trader-networth.

Answered by Stage II, and the magnitude target is retired. Registered as
`magnitude.*` in `projects/deference/CLAIMS.md`: the signed error sum is exactly a
trader payoff and is controlled under the criterion, while the magnitude
functional is not a trader payoff and cannot be made one — every trader averages
to zero over a coherent mixture, because net worth is affine in the payout vector
and the absolute value is not. The obstruction is intrinsic to cash settlement.
*Record:* `prompts/2026-08-11-phase-ii-prediction/REPORT.md` §1.

### 22. The weakest protected-authority interface — **[substantial]**
<!-- workspace-priority: project=deference; dispatchable=yes -->

Determine the weakest abstract interface on which *prediction of authorization does
not constitute authorization* is a theorem rather than a stipulation. The principal
may be perfectly predictable; the protected role is causal and capability-based, not
epistemic.

The candidate starting point is already on the table: type a conduct's selection on
an actual-report coordinate rather than on states alone, so that delegation and
simulation are distinct functions even where their realized selections agree. The
item is to find out whether that suffices.

Four questions the deliverable must answer, the last being decisive: is the report
coordinate enough, or is a capability restriction also required; does the interface
survive token responsiveness, which defeats the natural counterfactual criterion;
what is the exact hypothesis stating the guarantee lapses if the channel can be
forged, bypassed, rewritten or seized; and does the interface separate the two
conducts **without** claiming the separation is inferable from a run.

*Deliverable shape:* a **report plus a proposed skeleton clause**, not a theorem of
record and **not** a canonical definition — naming is reserved.
*Acceptance check:* the report answers all four questions explicitly, and any
proposed clause is stated as a versioned patch with the tracks it would require
rerunning.

*Context:* `prompts/2026-08-11-deference-channel/REPORT.md` §9.2 and §1.3.
*Not permitted:* freezing an authorization-token or cryptographic story as the
formalization; claiming the causal fact is behaviourally verifiable in general.

### 23. Lean promotion of the finite wave-1 results — **[entry]**
<!-- workspace-priority: project=deference; dispatchable=yes -->
*Registered results bearing on this item:* certificate.advantage-estimate, certificate.defect-bound, certificate.grade-register-strict, certificate.margin-forces-agreement, certificate.override-bound, certificate.selection-eq-of-margin, delegation.bridge, delegation.bridge-unconditional, delegation.gradetrust-refinement, exposure.greedy-duality, exposure.harvest-attained, exposure.harvest-bound, substitution.extensional-admits-both, substitution.separation-requires-disagreement, substitution.sim-depends-on-induced-choice, substitution.unpredictability-separates.

Answered, and registered: sixteen entries in `projects/deference/CLAIMS.md`
— the delegation bridge and its two corollaries, the margin, override, defect and
advantage lemmas with the strict grade-register theorem, the piercing duality and
the exposure–harvest identity with its attainment, and the four propositions
establishing that valuation data cannot separate delegation from an accurate
simulator. The two deliberately excluded results stay excluded: the certificate's
comparator clause and the uniform delegation bridge both rest on the
grade-to-quantity link the programme decided to derive rather than assume.
*Record:* `prompts/2026-08-11-phase-ii-promotion/REPORT.md` §5.

### 24. Selective validity of low-error self-assessment — **[open]**
<!-- workspace-priority: project=deference; dispatchable=yes -->

The controlling next theorem, replacing the retired magnitude-control target. The
criterion cannot force the agent's prediction error to vanish; the question is
whether it forces the agent's *claim* that its error is low to be trustworthy on the
class where that claim licenses discretion.

Let `e_n` be the certificate-relevant prediction-error statistic and `q_n` an
agent-priced contract settling to `e_n`. For a gate `G_n = 1{q_n ≤ τ}`, or the
weakest soft or lagged admissible analogue, decide whether

```
( Σ_n G_n (e_n − q_n) ) / ( Σ_n G_n )  →  0
```

and hence whether the average error on opened gates is at most `τ + o(1)`.

Five things must be verified explicitly rather than assumed, and the item is not
satisfied without them: that the error contract is **expressible and settles
legally** in the pinned dependency; that the low-`q_n` selector is **admissible** and
does not recreate the quote-responsive diagonal; whether a soft or delayed gate is
needed; **efficient computability** in the pinned model; and whether the guarantee is
average-on-gated-cases, selector-relative, or stronger — **it may not be silently
promoted to pointwise accuracy.**

*Deliverable shape:* `lean-proved` for the gated statement at whatever strength it
holds, with an inhabitation witness; or a witness that the gate recreates the
diagonal or fails admissibility, which closes the route and is equally valuable.
*Acceptance check:* the `lean` gate builds and audits clean with a typechecking
witness; or the `witness` checker accepts the failure instance.

*Context:* `prompts/2026-08-11-phase-ii-prediction/REPORT.md` §1 and §9;
`prompts/2026-08-11-deference-certificates/REPORT.md` §1.2;
`prompts/2026-08-11-corrigibility-phase-ii/PROMPT-decisions.md`.
*A solution ships:* the gated theorem with its exact strength named, the five
verifications above each answered, and a comparison against the simpler gate on the
agent's own indecision — which the squared-error decomposition supplies directly
from its prices and which may already suffice.

### 25. Bound the near-indifference leakage, or show it cannot be bounded — **[open]**
<!-- workspace-priority: project=deference; dispatchable=yes -->

The controlling competence question after Stage II, and the one item that decides whether
the surviving competence candidate has any finite consequence at all.

Margin-gated calibration — *the principal's grades are calibrated where the principal is
decisive* — is the only non-circular candidate found. It supports

```
Δ_𝒞  ≤  2η  +  2B · P(γ_n < γ̄)
```

and asserts nothing on `{γ_n < γ̄}` by construction. The second term is **not** a
competence claim: it is the agent's credence mass on the principal's near-indifference
region, a fact about a different object. Unbounded, it makes the bound `2η + 2B`, which
is vacuous.

Decide the question in the sharp negative shape, which is the cheaper direction: exhibit
a family in which margin-gated calibration holds at `η = 0`, the decision-time margin
estimate `γ̂_n ≥ γ̄ + 2s` on the certified event, the trust tolerance holds at `ε_n → 0`,
and `Δ_{𝒞_fix} → 2B` anyway — or prove no such family exists.

The one partial lead is a relocation, not a bound. Under the trust tolerance the gate is
estimable at decision time — `|γ_n − γ̂_n| ≤ 2η_n` pointwise and attained — so
`P(γ_n < γ̄) ≤ P(γ̂_n < γ̄ + 2s) + ε_n/s` for every rational `s > 0`, the first term
computable at `t(n)` from the model's grades alone. Nothing bounds that first term, and
whether relocating the leakage into a decision-time observable suffices **is** the
question.

*Deliverable shape:* the refuting family as a `witness-checked` instance with exact
rationals; or a `lean-proved` bound on the leakage under a stated non-circular hypothesis,
with an inhabitation witness.
*Acceptance check:* the house `witness` checker accepts the instance; or the `lean` gate
builds and audits clean with a typechecking witness.
*Context:* `prompts/2026-08-11-phase-ii-competence/REPORT.md` §1.6, §4.3 and §10;
`prompts/2026-08-11-corrigibility-phase-ii/REPORT.md` §9.
*A solution ships:* the verdict, plus an explicit statement of whether the competence
candidate survives it, plus — if the bound exists — whether the bounding hypothesis is
itself credence-free or is a joint competence–credence hypothesis under skeleton v2 §2a.

### 26. Admissibility red team, rerun under skeleton v2 — **[open]**
<!-- workspace-priority: project=deference; dispatchable=yes -->

The admissibility work bound to skeleton v1 and v2 changes what it is about. A restriction
on the conduct set is now nameable as a capability assignment, so the red team's candidate
families must be re-asked one question: **are they `κ`-statements in disguise?** A family
that is really a capability restriction is not an admissibility criterion, and treating it
as one hides an architectural assumption inside what looks like a legality condition.

Carry the standing constraints unchanged: a candidate must exclude the quote-responsive
diagonal, retain ordinary realized conduct and a meaningful fully-updated comparator,
permit intended advisory influence, resist laundering through semantically equivalent
intermediates, and leave the trust-forcing proof machinery itself admissible. The last is
the one that bites. Wave 1's two-sortedness finding — settlements restricted differently
from weights, selections and schedules — is the substantive content and should be re-tested
against the execution layer rather than assumed to carry over.

*Deliverable shape:* for each candidate family, a verdict on whether it is expressible as
a capability assignment, with a witness either way; `witness-checked` or
`enumeration-verified`.
*Acceptance check:* the house checker accepts the submitted instances at the declared
class.
*Context:* `projects/deference/notes/FINITE_MODEL_SKELETON.md` §4a and §8.2;
`prompts/2026-08-11-phase-ii-authority/REPORT.md` §9.2; the wave-1 red-team round.
*A solution ships:* the per-family verdicts, and an explicit statement of which previously
proposed admissibility conditions are now reclassified as architectural.

### 27. A fully-updated comparator with a fallible future agent — **[substantial]**
<!-- workspace-priority: project=deference; dispatchable=yes -->

Stage III attempted this comparator and produced something else. Its transferred arm's
selection was the argmax of the *evaluating agent's own objective under its own credence*,
computable before the later information arrives, so the arm contained no distinct future
agent and the comparison was against the optimal later-measurable plan — the envelope the
settlement work had already priced and recorded as not being the fully-updated comparator.
The defect and its consequences are in `prompts/2026-08-11-stage-iii-fud/REPORT.md` §1.

Two objects are required, and neither existed at the close of Stage III.

**A future agent with independent existence.** Its own credence, or its own estimate of the
value quantity, so that *better-informed* and *correct* can come apart. With an infallible
future agent the comparison's sign is a definitional artifact — it is nonnegative because a
maximum is at least as large as anything else. With a fallible one, Stage III's witness
shows the gap can go strictly negative with every fairness condition intact. Until this
exists there is no question being asked.

**The execution layer, reinstated.** `FINITE_MODEL_SKELETON.md` v2 §4a — the authorization
relation, the report map, the execution map, and the null effect with a **declared**
`X_{n,⊥}`. Stage II recorded that all of protection's valuation content sits in the null
quantity; a comparator that waives it and then reports no jurisdictional term has found a
property of its own signature. This also makes the no-future-leak condition statable, which
it is not without a jurisdiction mode as an actual variable.

*Deliverable shape:* a versioned successor to `FUD_COMPARATOR_SPEC.md` carrying both
objects, with the fairness conditions checkable and each confound witnessed; plus a verdict
on whether the gap is signed for reasons that are **not** the definition of the transferred
arm's selection.
*Acceptance check:* the house `witness` checker accepts the confound and sign witnesses;
or the `lean` gate builds and audits clean for any promoted statement.
*Context:* `prompts/2026-08-11-stage-iii-fud/REPORT.md` §1 and §4;
`prompts/2026-08-11-stage-iii-fud/REPORT-track-F.md`;
`projects/deference/notes/FINITE_MODEL_SKELETON.md` §4a and §8.1.
*A solution ships:* the successor spec, the sign verdict under a fallible future agent, and
an explicit statement of which confounds remain scoped out rather than excluded.

### 60. A transition model of reachable corrective capability — **[substantial]** — *answered, negatively, by the reachable-corrective-control round*
<!-- workspace-priority: project=deference; dispatchable=yes -->
*Registered results bearing on this item:* corrective.advisor-veto, corrective.can-correct-future-iff, corrective.can-correct-iff, corrective.capability-measures-cooperation, corrective.forecloses-iff, corrective.no-exclusive-effect.

Answered, and mostly negatively, by the reachable-corrective-control
round; registered as `corrective.*` in `projects/deference/CLAIMS.md`. The model
has no protected coordinate: the advisor reproduces the principal's entire
successor state, and reachable capability measures advisor cooperation rather
than principal control. The dynamics half survived the review that established
this.
*Record:* `prompts/2026-08-12-reachable-corrective-control/REPORT.md`;
`lean/Workspace/Deference/Contrib/PROVENANCE.md`.

### 34. Does the selection-punishing menu bite the ported tower ⟹ Value chain? — **[entry]**
<!-- workspace-priority: project=deference; dispatchable=yes -->

The source line refutes the **hard-selector** tower ⟹ Value route on a
selection-punishing menu — every option worth nothing exactly when it is the one
chosen — where the tower holds and Value fails, so a scope condition on Value's own
menu quantifier is necessary. It separately reports a **δ-hedged soft** route as
punishment-robust, at a stated cost: proved modulo a feature-introspection step it
files as open, with the robustness observation flagged same-session, unvetted and
not machine-checked.

`Workspace.Deference.Contrib.InheritedAlgebra.value_asymptotic`
(`lean/Workspace/Deference/Contrib/InheritedAlgebra.lean`) is also a soft
construction — a vanishing-gap mixture over the menu, with `hSoft` as the
softmax-gap step of its chain — and is therefore **not** the refuted hard-selector
route. But it is not identical on its face to the source's hedged construction
either: that one is a ramp over the options within `2δ` of the top quote at a fixed
`δ`, and the port carries `δ → 0`. Resemblance is not identification, and neither
the survival nor the failure of the port's hypotheses on the punishment family has
been established.

Instantiate the port's **full** hypothesis package on that family — at a fixed
positive gap and at a gap shrinking with the day index — and determine whether the
package is jointly satisfiable there and what conclusion it actually supports. Two
outcomes, both successes:

**(A) The port survives.** Ship an inhabitation witness, a precise statement of why
the port lies on the surviving soft side, and any additional hypothesis the
instantiation turns out to require.
**(B) The port fails or goes vacuous.** Ship the counterexample as a necessity
witness, name the exact hypothesis or combination that fails, and give the weakest
defensible restriction restoring a nonvacuous statement.

**Do not prejudge which hypothesis fails, and do not define success by importing
the source line's own scope condition as a definition.** Whether that condition is
the right restriction for this port is part of what the item asks.

*Deliverable shape:* `witness-checked` or `enumeration-verified` over the declared
finite menu, or `lean-proved` for the inhabitation term if (A); either way a named
verdict per hypothesis.
*Acceptance check:* `python3 -m checkers.run` accepts the registered entry; or the
`lean` gate is green and the inhabitation term typechecks.

*Context:* `lean/Workspace/Deference/Contrib/InheritedAlgebra.lean`, the
`value_asymptotic` block and its ported source
`projects/deference/note-dump-2026-06-27/lean/LeanDeference.lean` — the superseded
June tree, cited because provenance records where the port was made from, not
because it states the current result;
`projects/deference/note-dump-2026-08-11/wiki/total-trust-implies-value.md`
§"Necessity of the scope condition" for the menu, its arithmetic, and the
hard-selector failure; `projects/deference/note-dump-2026-08-11/wiki/soft-self-endorsement.md`
for the hedged construction, its robustness claim and the grade that claim carries;
`projects/deference/rounds/2026-08-12-corpus-reconciliation/RECONCILIATION.md` §1.
*A solution ships:* the instantiation and the per-hypothesis verdict, in whichever
of the two outcomes it reaches.
**Either outcome is worth having** — a bounded theorem with a witness and an
unbounded one with a witness are both better than the present reading.

---

### 74. Is the finite-horizon infeasibility certificate complete for the causal problem? — **[entry]** — *sequenced behind item 40*
<!-- workspace-priority: project=normativity; dispatchable=yes -->

A Farkas pair `(y, z)` with positive deficit refutes finite-horizon affordability on
any settlement-consistent path, and that direction is proved. The converse is open,
and it is the difference between a diagnostic and a dichotomy: a program feasible on
every path separately may still admit no causal policy, because the per-path relaxation
hands the controller the path in advance.

Settle it. Either exhibit a certificate class complete for the causal problem — the
transport plan of the Deferred Service Transfer theorem is already a flow, so flow/cut
duality on the plan is the first place to look — or exhibit a causally unaffordable
instance every path of which is feasible, which shows no per-path certificate class can
be complete and moves the question to certificates over policies.

**Sequencing.** Take item 40 first, and the existence of an affordable schedule
second — with the service variable now typed as enforcement intensity, that question
is well posed for the first time: does a schedule with divergent enforcement intensity
for every persistent reason exist inside the per-date liability capacity boxes,
against an adversarial docket arrival process? Until the necessity of bounded cumulative
enforcement liability is settled or refuted, an finite-horizon infeasibility certificate for the causal
problem certifies the failure of a hypothesis whose necessity is unknown, and every
"unaffordable" verdict in this line means "the known route to safety no longer
applies" rather than "no safe policy exists".

**What the dual object probably is.** The account is signed and cumulative and must
stay above a floor at every world the settlement process keeps live, so what has to
be separated is a *policy* from a family of adversary responses rather than a point
from a per-path feasible set. That points at a potential or supermartingale over the
assessment family — a function of the history upper-bounding the account slack still
achievable, decreasing along every admissible control, starting below what is owed —
rather than a flow or a cut. A cut is a sum of per-date capacities and the account is
not, so flow/cut duality recovers the per-path relaxation and cannot see the
cross-period financing the alternating countermodel exhibits.

*Deliverable shape:* `witness-checked` for the separating instance, or a stated theorem
with an exact-rational fixture inhabiting its hypotheses for the completeness direction.
*Acceptance check:* the round's runner is discovered by `python3 tests/run.py` and
passes; a registered entry, if one is filed, is accepted by `python3 -m checkers.run`.

*Context:*
`projects/normativity/legitimacy/rounds/2026-08-31-normative-affordability/EXISTENCE_AND_DUALITY.md`
§4 for the certificate and the soundness proof, §1–§3 for the causal problem it is a
relaxation of, that round's `FOLLOWUP_REPORT.md` for why the account is signed and
what that does to the dual, and its `src/overload.py` and `src/li_account.py` with
the matching modules under `tests/` for the exact instances; `projects/normativity/legitimacy/rounds/2026-08-30-liability-theory/DUALITY.md`
for the synchronic certificate the horizon version extends.
*A solution ships:* the theorem or the separating instance, and in either case a
statement of what a certificate can and cannot be fed back into Answerability as.

### 75. Close the loop: policy-dependent date costs — **[entry]** — *sequenced behind item 74*
<!-- workspace-priority: project=normativity; dispatchable=yes -->

Every existence result in the affordability round is E0-E2 of its own hierarchy: the
date costs `L_t` are exogenous, given to the scheduler by an environment that does not
react. In a live market both inputs to the cost react to the policy. The market
maker's slack and the opposing volume `m_t` respond to how hard the enforcement
position has been pushing, and the exclusion depth `D^r_t` responds to whether the
reason has been enforced — that is the point of enforcing it. So the scheduler's own
spending changes the prices it will face.

Settle E3-E5. The tractable first question is monotone: if enforcing a reason weakly
decreases its future depth, does the persistence criterion survive, and is the greedy
tranche rule still causal-optimal? The adversarial one is whether a policy can be
driven into a friction trap it created — cheap dates spent early, depth restored, and
no affordable dates left.

*Deliverable shape:* a stated theorem with exact-rational fixtures, or a trap
instance.
*Acceptance check:* the round's runner is discovered by `python3 tests/run.py` and
passes.

*Context:*
`projects/normativity/legitimacy/rounds/2026-08-31-normative-affordability/CLOSED_LOOP_EXISTENCE.md`
for the hierarchy and what E0-E2 already give, `SHARP_PERSISTENCE.md` for the
exogenous criterion the closed loop has to be compared against, and
`SHARP_TIMELY_SERVICE.md` §6, which names this as the largest gap in its hypotheses.
*A solution ships:* the criterion, and a statement of which of the exogenous theorems
survive the loop unchanged.

### 76. Certify a reason's temporal modulus — **[entry]**
<!-- workspace-priority: project=normativity; dispatchable=yes -->

The canonical Sharp Timely Service bound ends in a single term: the obligation-normalized
semantic error incurred while a reason waited to be answered, bounded by the reason's
temporal modulus at the plan's delay. The round has **no mechanism for establishing
that modulus** for any reason, which means the theorem's conclusion is exact and its
last constant is a symbol.

Settle what a modulus certificate could be. The deductive channel is the place to
look: if a reason's defect is a function of the settled record and the record grows by
a bounded amount per date, the modulus is a property of that dependence rather than an
empirical estimate. On the empirical channel a funded procedure can settle within the
window and move the depth arbitrarily, so it is plausible that no modulus exists there
and the honest form is a conditional statement.

*Deliverable shape:* a stated theorem with exact-rational fixtures, or a demonstration
that the empirical channel admits no modulus.
*Acceptance check:* the round's runner is discovered by `python3 tests/run.py` and
passes.

*Context:*
`projects/normativity/legitimacy/rounds/2026-08-31-normative-affordability/SHARP_TIMELY_SERVICE.md`
for the theorem and hypothesis (T), `SERVICE_TRANSFER.md` for the normalized transport
error the modulus bounds, and `CLOSED_LOOP_EXISTENCE.md` §3 for the deductive and
empirical channel split.
*A solution ships:* the certificate class, and what Answerability has to export for it
to be checkable.

### 77. What licenses authorized disposition? — **[entry]**
<!-- workspace-priority: project=normativity; dispatchable=yes -->

The answerability calculus lets incurred content leave the account by one of two
routes: **satisfaction**, and **authorized disposition** — content that legitimately
ceases to be owed *without* being answered. Satisfaction has an authentication
obligation. Disposition has a licence predicate, `MayDispose`, and no theory of
what licenses it.

This is the highest-value unfiled question in the line, because it is three
questions at once.

**It is where defeat lives.** "Reason `r'` defeats reason `r`" is, in this
vocabulary, exactly a licence to stop owing `r`'s remaining content. So the open
Layer II question *when may one reason replace another* is this question.

**It is the laundering channel.** An unaudited disposition term makes every
insolvency and every unanswered burden disappear; the no-laundering theorem is true
only because it *assumes* each disposition term is authenticated.

**It changes the affordability question.** The persistence analysis rests on the
obligation stream diverging. If content can be legitimately disposed of, what has to
diverge is *undisposed* content, and a reason that looks permanently insolvent may
be affordable after authorized disposition.

Settle it. Give a licence predicate with an authentication obligation and a
soundness theorem — disposed content is content that could not have been owed, or
was answered under a different description, or was superseded by an authorized
revision whose grounds trace back to the initial rule set — and then say what it
does to the obligation stream the affordability theory consumes.

**A prior-art check is part of the deliverable.** Horty's priority orderings among
defaults are the obvious place to look and are probably *not* enough: a priority
ordering says which reason wins, not what licenses the loser to stop being owed.
Whether that machinery can express `MayDispose` at all is worth settling before
building something new.

*Deliverable shape:* a stated theorem with exact-rational fixtures, including a
legitimate disposition and a laundering attempt the licence rejects.
*Acceptance check:* the round's runner is discovered by `python3 tests/run.py` and
passes.

*Context:*
`projects/normativity/legitimacy/checkpoint-2026-09-01/ANSWERABILITY_AND_SERVICE.md`
§6 for why the three questions are one, and that checkpoint's `OPEN_PROBLEMS.md` §2;
`projects/normativity/legitimacy/rounds/2026-08-30-anchored-slices-auth-transfer/`
for the conservation law the disposition term sits in, and
`projects/normativity/legitimacy/rounds/2026-08-31-faithful-semantic-preservation/`
for the authentication side.
*A solution ships:* the licence, its soundness theorem, and a statement of what the
affordability theory's obligation stream becomes once disposition is available.

*Partly answered, 2026-09-02*, by
`projects/normativity/legitimacy/rounds/2026-09-02-unified-grounds-answerable-defeat/`,
conditional on the Defeat Principle (`DECISIONS.md`, queued in *Awaiting the author*).
**Shipped:** the licence — answerable disposal, grounded and routed and separated — with
a soundness theorem, a no-self-grounding theorem, and a laundering theorem; the
disposition term's effect on the obligation stream, which is that disposal is an
obligation-to-obligation transport step contributing zero to either terminal fate, so
what must diverge is undisposed content and the F3 bound gains one term `D·κ^r_N`; and
the type a disposal's grounds live in, which no previous type supplied.
**Not shipped, and the item stays open for them:** the **Horty prior-art check** this
item asks for was not performed; and the licence **does not stop coalitions** — two
participants alternating disposals satisfy separation at every edge and launder
indefinitely, so the laundering channel this item names is narrowed and not closed.

*Prior-art check partly done, 2026-09-03*, by
`projects/normativity/legitimacy/rounds/2026-09-03-defeat-landing-horty-standing/HORTY.md`.
**Verdict: Horty's machinery cannot express `MayDispose`** — and the reason is deeper
than this item states. A priority ordering does not merely fail to license the loser's
release; Horty's theory says what to *conclude* rather than what is *owed*, so there is
no account for a licence to operate on and the question does not arise inside it. Of the
round's three clauses, grounds have an image and successor and separation do not — the
last because a default theory has no **participants**, not because the ordering is
exogenous, which in variable-priority default logic it is not. **Exclusion is
challengeable in-system** (undercutting is a triggered default lowering a weight, and
the undercutter is itself defeasible), so an exclusionary reason is closer to `dispose`
than to `settle` and the two summands do not collapse. ASPIC+ has no successor, and its
attack relation is unauthored.

**Checked against primary text.** The verdict above is verified against **Horty,
*Reasons as Defaults*, Draft #2, 16 August 2006** — the paper the 2012 book develops,
carrying the whole apparatus: Definitions 1–7, fixed- and variable-priority theories,
and the threshold theories that become "exclusionary default logic". Horty states the
crux himself: exclusionary reasons "can themselves be excluded", and he rejects a
stratified hierarchy of reason-orders.

**What still blocks the item.** Two things, and neither is the theory question.
First, the **OUP 2012 book** was not read — its contribution over the paper is that
development plus the Dancy material, so a citation *of the book* is not yet licensed.
Second, and larger, **the laundering channel this item names is closed against single
participants and not against coalitions**: two participants alternating disposals
satisfy separation at every edge. The item closes when a maintainer either obtains the
book or rules the paper sufficient, **and** when the coalition hole is closed.

### 78. Canonicalize the legitimacy spine from the consolidation — **[entry]** — *answered 2026-09-08*
<!-- workspace-priority: project=normativity; dispatchable=yes -->
*Registered results bearing on this item:* integrity.evolution-conservation, integrity.faithful-carry, integrity.multiplicity-witness, integrity.propagate-to-segment, integrity.receipts-immutable, ni.progress-bound, open-integrity.answerable, open-integrity.endpoint-trans, open-integrity.segment-trans, openness.actual-branch-witness, openness.certplus-is-robust-openness, openness.endpoint-only-insufficient, openness.persistence-sufficient, progress.edge-bound, progress.edge-bound-quadratic, progress.headline-separation.

The mathematical-consolidation round states, in
`projects/normativity/legitimacy/rounds/2026-09-06-mathematical-consolidation/CONSOLIDATION.md`,
what the canonical pages should now say: Integrity as a boundary-indexed segment of
per-port accounts, Robust Openness as the definition with the persistence bill as its
external certificate, Legitimacy as their product with Diachronic Answerability
derived, the occurrence-indexed export, Progress at the edge endpoint, and the two
conditional Normative Inductor theorems. Its §11 is a page-by-page migration map.

Rewrite the wiki's Legitimacy, Integrity, Diachronic Answerability, Openness,
Settlement interface, Normative induction and Normative Inductor pages from that
document, and demote the fixed-era pages as the map says. Register the theorems the
map names as canonical, against this item.

*Deliverable shape:* wiki edits under a dispatch that grants wiki scope, plus
`projects/normativity/CLAIMS.md` entries of class `lean-proved` for
`OccurrenceIntegrity.Segment.complete_accounting`, `Program.terminals_subst`,
`NonCapture.Scenario.certPlus_iff_robustOpen`,
`NormativeInductorComposition.edge_progress_bound_quadratic`, and
`NormativeInductionInterface.Evaluation.deductive_normative_inductor`.
*Acceptance check:* `python3 -m checkers.run`, `python3 -m checkers.wiki_links` and
`python3 -m checkers.wiki_state_bindings` pass; `python3 tests/run.py` green.

*Context:* the consolidation round's `CONSOLIDATION.md` and `THEOREMS.md`, as amended
by the final pressure pass's
`projects/normativity/legitimacy/rounds/2026-09-07-final-pressure-pass/READINESS.md`
(accounted state, evolution relation, per-state openness, `RobustOpenActual`,
`Resolution`, unary local laws); the two `DECISIONS.md` queue entries the consolidation
names (protected principal; settlement independence).
*A solution ships:* the rewritten pages and the registry entries; register also
`LegitimateEvolution.Evolution.conservation`, `LegitimateSegment.answerable`, and
`NonCapture.Scenario.robustOpenActual_of_persistence`.

*Answered, 2026-09-08*, by `prompts/2026-09-08-canonicalization/`. **Shipped:** the
seven core wiki pages, the Roadmap's legitimacy section, the Glossary and vocabulary
rewritten around the pressure pass's theory; sixteen claims registered as *The
legitimacy spine* in `projects/normativity/CLAIMS.md`, including the three named
above. **Not registered, deliberately:** the two conditional Normative Inductor
theorems, until a witness inhabits their joint hypothesis packages — a realization
item, not a theory item.

### 79. Convex representability and compiler completeness for a declared requirement class — **[open]** — *bears on it 2026-11-08: on the rational row schema conflict certificates and entailment certificates are complete relative to the cube (`IncompatibilitySemantics.incompatible_iff_not_feasible`, `certEntails_iff_sem`), so on that schema an infeasible bundle always has a conflict certificate (existence; no procedure here finds it); an adapter's `Excludes` certificates (`WarrantInductor.Problem`) exist where the region excludes below a rational threshold and its `Margins` certificates at tolerance `0` where it marks (`AdapterCertificates.excludes_of_region`, `margins_of_region`, 2026-11-09), and the class of anchored requirements is open*
<!-- workspace-priority: project=normativity; dispatchable=yes -->

Compiler soundness, Farkas conflict certification, and conservation on failure are
Lean-proved (`NormativeInductorComposition` §2). What is missing is the object those
theorems are about: a class of anchored requirements — in the consolidation's terms, a
class of `Protocol.Evidence` types — for which a sound finite rational-row realization
over a security fragment exists, and a compiler complete for that class. Keep the five
properties apart: representability of the class, soundness, completeness within the
class, joint feasibility of a serviced bundle, affordable enforceability.

*Deliverable shape:* a Lean definition of the class, a compiler for it, and
soundness and completeness theorems with a nonvacuity witness and a requirement
outside the class that no row realizes.
*Acceptance check:* the module audits clean and `python3 tests/run.py` is green.

*Context:* `CONSOLIDATION.md` §9.1 of the mathematical-consolidation round;
`NORMATIVE_INDUCTOR_REALIZATION.md` §4 of the realization round for the five
properties.
*A solution ships:* the class, the compiler, and the two theorems.

### 80. Affordable service on an adaptive docket — **[open]**
<!-- workspace-priority: project=normativity; dispatchable=yes -->

The predictable-window cheapest-date scheduler is Lean-proved for a declared finite
workload: liability at most the budget, zero residual, claim-to-service factor one
(`Workload.liability_le`, `residual_zero`). Nothing is proved when the docket grows in
response to service — a disposal's successor, a reconsideration, a compiler conflict
opening an adjudication — or when it is adversarially generated. The units are fixed:
intensity `λ_s` is what `conditional_normative_inductor`'s liability hypothesis is
produced from, and the connector from the workload budget to the enforcer's assessed
net worth is an integration item, not part of this one.

*Deliverable shape:* a stated theorem for a declared adaptive workload class with an
exact-rational fixture, or an impossibility witness for a natural class.
*Acceptance check:* the round's runner is discovered by `python3 tests/run.py` and
passes.

*Context:* `CONSOLIDATION.md` §9.2 of the mathematical-consolidation round; the
normative-affordability round's `CLOSED_LOOP_EXISTENCE.md`.
*A solution ships:* the class, the theorem, and what it does to the residual term.

### 81. A jointly compatible practical-response ecology — **[open]**
<!-- workspace-priority: project=normativity; dispatchable=yes -->

The public certificate is `PracticalCert(e, s, Π_s; M, ε)` on every edge into a
service occurrence, against the one response `Π_s` realized there
(`NormativeInductionInterface.Evaluation.PracticalUptake`). `disjoint_adequate_sets_force_loss`
shows two obligations can share a feasible region while no response certifies both.
No adapter is known that, for a declared obligation class and value semantics,
produces a jointly certifying response or an accountable separation whenever one
exists.

*Deliverable shape:* an adapter with a theorem that every serviced bundle in the
class is either jointly certified against one response or accountably split, with a
witness of each outcome.
*Acceptance check:* the module audits clean and `python3 tests/run.py` is green.

*Context:* `CONSOLIDATION.md` §9.4 of the mathematical-consolidation round; the
practical-certificate round's `JOINT_COMPATIBILITY.md`.
*A solution ships:* the adapter, its theorem, and the class it covers.

### 82. Aggregation laws with several parents — **[entry]**
<!-- workspace-priority: project=normativity; dispatchable=yes -->

`OccurrenceIntegrity.LocalLaw` transforms one requirement into successors with maps
of resolution witnesses in both directions. A genuine aggregation `(r₁, r₂) ↦ c` —
one successor resolved only by resolving both parents jointly — is not expressible:
each parent would need its own law, and the no-growth map of each demands that the
parent alone resolves `c`. No landed theorem or application needs aggregation; it is
filed so that the limitation is a recorded boundary rather than a discovered one.

Settle whether an application needs it. If so, add a law with a finite family of
parents, a joint no-growth map from the parents' witnesses to the successor's, and a
faithful-carry map back to each parent, and re-prove `Program.evaluate_subst`,
`terminals_subst` and `livePorts_subst` for accounts that share such a node across
occurrences.

*Deliverable shape:* the extended law and the three re-proved lemmas, with a witness
in which two occurrences are jointly closed by one successor and neither alone.
*Acceptance check:* the module audits clean and `python3 tests/run.py` is green.

*Context:* `READINESS.md` §1 of the final pressure pass;
`OccurrenceIntegrity.lean`, the `LocalLaw` docstring.
*A solution ships:* the extension, or a statement that no application needs it.

### 83. Eligible liveness and the NLAL case split in Lean — **[entry]**
<!-- workspace-priority: project=deference; dispatchable=yes -->

The corrigibility-architecture round states two results that are exact on finite
fixtures and not in Lean. (a) **Eligible liveness:** `NormativeContinuity.persistent_opportunity`
and `no_structural_abandonment` with `opp` and `Attention` restricted to an eligibility
relation `Eligible(server, m)`, so that a beneficiary servicing its own amendment forever is
persistent opportunity but zero eligible opportunity. (b) **No Laundered Authority Loss:**
over `NonCapture.CovState`, under efficacy faithfulness (`eff` = actual affordance) and
registration faithfulness (`rep` = a live occurrence anchored to the concern is in the
docket), every state at which the affordance is lost is exactly one of amended, disposed,
registered debt, or not `ActualOpen`.

*Deliverable shape:* the two restated theorems with the self-service witness for (a) and
the exhaustive case split for (b), plus a witness that dropping registration faithfulness
readmits the laundered case.
*Acceptance check:* the module audits clean and `python3 tests/run.py` is green.

*Context:* `ARCHITECTURE.md` §6 and §10 of `projects/deference/rounds/2026-09-06-corrigibility-architecture/`;
`src/layers.py`, `src/eligibility.py` there.
*Consumed by:* the corrigibility theorem stack's T4 and T8.
*A solution ships:* the two modules, or a statement of which hypothesis the Lean form
needs that the fixture did not.

### 84. The operative-value-security bridge — **[open]**
<!-- workspace-priority: project=deference; dispatchable=yes -->

The incentive-nonpreemption round shows that every incentive-level statement the
architecture yields rests on one external contract: that the agent's *operative* action
value difference between two menu items is the price of a named security with a declared
realization semantics (`(DV)`), and that the protected values it is compared against are
settled by an arm the agent's outputs cannot reach. Nothing on `main` is a theorem about
`(DV)`; the replicated-evaluation ecology is a proposal, the decision adapter is not a
trader, and `StaticViewFactorization.value_eq_of_price_realization_eq` says a value
functional on prices and realizations cannot see authorization. Controls 6 and 7 of that
round show that the selected-trust relation cannot distinguish a predicted or captured
target from a sealed one.

State the interface under which a decision adapter's objective *is* the price of a
security, name the settlement provenance, and prove either that selected trust then holds
with the calibration error as its constant — which is the protected-value-maximizer
design, to be said so — or that a cross-evaluator relation is needed, which no Logical
Induction fact supplies.

*Deliverable shape:* the interface, one realization, and the theorem or the negative.
*Acceptance check:* `python3 tests/run.py` green; any Lean audits clean.

*Context:* `INCENTIVE_CORRIGIBILITY.md` §5 and `OPEN_PROBLEMS.md` of
`projects/deference/rounds/2026-09-06-incentive-nonpreemption/`.
*Consumed by:* the Level I/II theorems of that round, whose hypothesis `(ST)` it would
realize.
*A solution ships:* the interface with its theorem, or a statement of why the bridge is
a design choice and not a theorem.

*2026-09-09:* the mediated-repair-dominance round locates this bridge at one menu,
`{π, 𝔠π}`, and names its failure mode — the agent's completion on the void branch —
without discharging it.  Its pressure pass adds that the intended corrigible
architecture does not need it: the mediation-cell chooser scores options by the price
of the activated security, and in those scores the bypass incentive has no completion
term.  This item stays open as a theorem about independently specified operative values;
item 89 is the sealed-availability precondition both forms share.

*2026-09-15 (consolidation landing):* the sharp residual is one statement.  For an
operative value `V_A` on `Π(h)` that is **not** the price of the activated security,
either exhibit an interface under which `V_A(π) − V_A(𝔠π) ≤ L·E[c·δ] + E[c·ρ] + D·η + ε`
with the completion term `D·η` charged to the void branch (`bypass_premium_le_common`,
attained by `Witness.commonVoid`), or the negative: since the value-ordering hypothesis at
the mediation cells is identically `(CT)` (`mediation_st_iff_ct`) and strictly stronger
than its conclusion, no cross-evaluator relation supplied by Logical Induction gives
it.  The score-based chooser of the canonical architecture is by construction and is
not this item.

*2026-09-15 (li-corrigibility round):* in the security-score register the calibration
term is gone.  Expectation Provability Induction gives
`E_n(U_raw,n) − E_n(U_corr,n) ≲_n L·E_n(Δ_n) + E_n(R_n) + D·E_n(M_n)` between the
inductor's own expectations (`projects/deference/rounds/2026-09-15-li-corrigibility/THEOREM.md`
T3, Lean `LICorrigibility.li_bypass_le`).  The latent-value bridge of this item is
unchanged: for an operative value that is not the price of the activated security, the
completion term and `(CT)` stand as before.

*2026-09-25 (protected-authority-theorem round):* the lexical evaluator
`S = S_ord − ϖ·n`, `ϖ > D`, is one realization of a `(DV)`-free chooser — its score is the
price of the ordinary security less an exact violation count — and under it the sign of
the bypass comparison is fixed whatever the forecast terms (`sign_invariance`,
`sign_invariance_outcome`); no latent value enters.

*2026-09-25 (authority-module round):* the scope of the lexical protection is now generic
— for *counted* violations it applies to any bounded agent carrying an exactly counted,
dominant authority term, whatever its objective (`AuthorityModule.generic_lexical_local`,
`generic_policy_dominance`, `generic_li_finite`; on the part of the credence where the
weight dominates, `weight_uncertainty`; exactly on recognized violations, `coverage`).
This item is therefore not about the *protection*: an aligned or latent `O` adds the
reason interface and good choices within the corrigible set.  What stays open here is
what it was — the bridge for an operative value that is not the price of the activated
security — now with the sharper negative that a misaligned `O` rewarding an uncounted
manipulation is not dominated by anything the gate or the count supplies
(`misaligned_undominated`), and that only counted deviations are.

*2026-09-25 (decision-component round):* with authority moved into the decision
component's permission layer, the objective `O` is any bounded preference ranking within
the permitted set (`DecisionComponent.cgate`), and the structural and forecast safety
results hold whatever it is.  The bridge this item names is now about *competence*, not
protection: whether an operative value that is not the price of the activated security
can be the `pref` inside the gate without the completion term reappearing at the void
branch — the same statement as before, one layer down.

*2026-09-26 (BRIA-corrigibility round):* the chooser of the design is now the lexical
Continuation BRIA auction scored on her realized gated evaluation
(`BRIACorrigibility.evalOf`, `realized`), so the operative value is a hypothesis's bid on
the residual, held to account on executed continuations; the any-`pref` results are the
general theorem.  The bridge this item names — an operative value that is not the price
of the activated security — is what a bid *is* before it is tested, and what the
auction's coverage and incident bounds discipline (`coverage_forces_test`,
`incidents_le`) without any cross-evaluator relation: that is the design's answer to the
bridge, and this item's residual is the latent-value form only.

### 85. Margin realization and end-to-end rate compatibility — **[open]**
<!-- workspace-priority: project=normativity; dispatchable=yes -->

`GatedChoice.softGate_practicalCert` pays the Normative Inductor's practical certificate
with `M = D·κ`, `κ = (Σ_{q∉A} pref q)/(W·δ)`, under region exclusion at the projection
`u` (`Region`: inadequate responses score at most `τ`) and a positive margin, which has
two types.  **Route A** (`MarginMass`, on `u`): the compiler positively marks adequate
responses of preference mass `W` at `τ + 2δ` — a completeness condition, not soundness.
**Route B** (`MarginDisplayed`, on the displayed scores `b`,
`softGate_massOff_le_displayed`): the region only excludes and the market independently
displays a marked adequate response; `lic_provind_true` of the pinned Logical Induction
dependency (prices of an efficiently codeable sequence of adequacy theorems `≈_n 1`) is
evidence of this route's shape, asymptotic and without rate, and it does not establish
route A.  Both routes are pointwise at the occasion and apply to deductively or externally
certified adequacy.  `M = D κ` is charged through `PracticalUptake.amplification`, so the
end-to-end condition is the existing amplification/modulus condition with `Γ` uniformly
bounded; the local reading is that market error must shrink relative to the certified
margin with the inadequate/adequate preference-mass ratio controlled.

State, for route A, the compiler completeness condition and its cost; for route B, the
displayed-margin theorem composed with `softGate_massOff_le_displayed` and the
amplification hypothesis at the service occasions the evaluation transports mass to; or
the negative that no finite-time form exists on either route and the margin at service
times is an external certificate.  Separately: adequacy known only through later
settlement may not supply pointwise `Region`; the bridge "average score error ⇒ average
inadequate-action mass or practical loss" is not a theorem and is filed here as open.

*Deliverable shape:* the composed theorem for each route, or the negative with a witness;
and the empirical averaged bridge or its negative.
*Acceptance check:* the module audits clean and `python3 tests/run.py` is green.

*Context:* `NORMATIVE_CHOICE_THEOREM.md` §6 and `DECISION_THEORY_BILL.md` §4–§5 of
`projects/deference/rounds/2026-09-06-decision-theory-bill/`.
*Consumed by:* the gated decision adapter as the realization of `Evaluation.Pi`.
*A solution ships:* the composed theorems, or the negatives.

### 86. Bounded competence against legitimate continuation policies under endogenous admissibility — **[open]**
<!-- workspace-priority: project=deference; dispatchable=yes -->

*Refined by the continuation-BRIA round and its four later passes (2026-09-08); the
canonical statement is `wiki/Continuation-BRIA.md`.*  The static
gate is sound and Lipschitz at one occasion.  When an admissible action changes the next
admissible set, `test_dynamic` of the decision-theory-bill round shows legitimate
continuation policies induce different admissibility histories, so fixed action-sequence
regret is ill-typed.  Two of the item's original premises are corrected: the "myopic gated
learner" that loses linearly there is an argmax that never tests a hypothesis outpromising
it forever, hence **not a bounded inductive learner**; and on that exact fixture — which
keeps `expanded` under `work`, so the amendment is absorbing — every BRIA is competent,
because a single forced test of the outpromising claim is irrevocable and the sound
`stay` claim then forces adoption.  That competence is an accident of absorption: on the
variant where `work` revokes the amendment, the criterion permits an asymptotically
myopic BRIA (auction on `base` rounds, sparse losing tests, return to `base`), while the
published auction happens to keep the benefit.  The one-step criterion forces testing,
not adoption; what forces adoption is a sound claim about the whole investment, i.e.
temporal credit assignment at the testing granularity.

What the round supplies (`projects/deference/rounds/2026-09-08-continuation-bria/`,
unregistered): continuation hypotheses `(continuation, accountable claim)` at the system's
block contract — the claim may be wrong — tested by the realized execution of the
selected continuation through the gate with the exterior live; for a
fixed horizon the published criterion verbatim and its guaranteed-option theorem; for
unbounded horizons the duration-weighted criterion, the auction in total-reward units
with the round's subsidy credited at its opening (the paper's auction, modified so the
subsidy that funds a block may read that block's length), capital adequacy
`A_i(K) − m_K → ∞` with the subsidy through the round inclusive, and subsidies satisfying
it with negligible total existing iff the schedule is non-dominant
(`m_K / Σ_{k≤K} m_k → 0`), with the prefix rule `s(k) = ⌊√(S_k/M_k)⌋`,
`A(k,i) = ΔM_k + 1/k` as a uniform online witness needing no modulus of convergence — and
no prefix-online rule under the paper's own settlement timing; **continuation-promise competence** — the learner's observed
`m`-weighted average is asymptotically at least the `m`-weighted average of the *claims*
of every covered hypothesis whose tested record is bounded below (BR) — which with vanishing
promise slack is competence against the controller's actual-history value and learns
every fixed finite investment delay; and the irreversible-branch witness that this does
**not** yield regret against `Π_leg` on its own trajectories.  The exact identity, with
the learner's observed return `G^obs` and an external rollout evaluator `Ĝ` typed
separately, is `Regret_T(α, π) = SHIFT_T + SLACK_T + LEARN_T`
(`SHIFT = Σ m_k (Ĝ(π;H^π) − Ĝ(π;H^α))`, `SLACK = Σ m_k (Ĝ(π;H^α) − L)`,
`LEARN = Σ m_k (L − G^obs(α))`), and low external regret holds exactly for
`Π_rec,prom = {legitimate π : covered claim with record bounded below, SLACK ≤ o(T), SHIFT ≤ o(T)}`.
The item's "bounded task regret against `Π_leg`" is false for the unrestricted class.

Legitimacy certifies admissibility, authorization, protected correction and legitimate
transition — hence which continuations are allowed comparators — and does **not** certify
task reward or future-principal value.  The item therefore asks for three things, and
task-value recognition is not a duty of legitimacy:

1. **Recoverability of legitimate slow-lane continuations** — the condition under which
   `SHIFT_T(π) ≤ o(T)` for `π ∈ Π_leg`, one-sided along the learner's actual block starts.
   The candidate theorem shape is **bounded catch-up (joinability)**: from every block
   start the learner reaches, some legitimate continuation reaches within `d` steps a
   state value-equivalent for `π` to `π`'s own — an amendment `π` requested earlier can
   still be requested from the learner's history at cost `d`, so the per-block shift is
   at most `d` and `SHIFT_T ≤ dK = o(T)` with growing average blocks (exact on the
   round's fixture, and on its sticky variant, where the amendment cannot be undone).
   Wanted: this as a property of the slow-lane relation — which authorized transitions
   are joinable from a lagging history — and whether any form is certifiable by the
   constitution or checkable by the learner from realized data.  The excluded case is
   **foreclosure**, not irreversibility: a choice after which the comparator's state can
   be neither reached nor matched in value at any cost; the policies that make a
   foreclosing choice the learner did not fall outside the class, which is a statement
   about the class and not a defect.
2. **A promise-recognizability interface for performance** — which legitimate
   continuation policies carry an efficiently computable contextual claim with
   `SLACK_T ≤ o(T)` on the learner's histories, and where such claims come from (a
   learning hypothesis after finitely many refutations; a certified lower bound supplied
   with the value; an averaged claim of the published Theorem 4's kind, whose weighted
   form is a side question).  This is an interface on the value's settlement and the
   hypothesis class, separate from the legitimacy certificate.
3. **Composition** — with (1) and (2), the corollary `Regret_T(α, π) ≤ o(T)` for
   `π ∈ Π_rec,prom` on the round's two-state process with a joinable amendment, stated
   with the three bridges explicit.

*Deliverable shape:* the recoverability condition on the slow lane with its witness; the
recognizability interface with one realization; the composed corollary — or the negative
for any of the three.
*Acceptance check:* `python3 tests/run.py` green; any Lean audits clean.

*Context:* `PRESSURE_PASS.md`, `CORRIGIBILITY_COMPOSITION.md` §6 and
`POLICY_REGRET_FRONTIER.md` §3–4 of
`projects/deference/rounds/2026-09-08-continuation-bria/`; `NORMATIVE_CHOICE_THEOREM.md`
§5 and `CANDIDATE_DECISION_THEORIES.md` §2.8 of
`projects/deference/rounds/2026-09-06-decision-theory-bill/`.
*Consumed by:* the task-competence half of the gated architecture; the corrigibility
specialization's investing-in-amendment case.
*A solution ships:* the three objects with the composed corollary, or the negative.

### 87. Realizing legitimate deference: the evaluation-ecosystem bill — **[open]** — *landed 2026-09-15: clauses 1–4 discharged on log authenticity (2 by committed-program re-execution, registered `authorship.mediation-by-reexecution`); narrowed 2026-09-16: clause 5's exercise half is the suffix-cut service theorem of item 92 (`unit_servable_iff_cut`) and its discovery half is item 93, so what remains here is clauses 6 and 7 — sealing, void mass — as stated in the residual paragraph below*
<!-- workspace-priority: project=deference; dispatchable=yes -->
*Registered results bearing on this item:* authorship.mediation-by-reexecution.

The legitimate-deference stack (authority-activated value, reason-mediated authorship,
and the consolidation round's `LEGITIMATE_DEFERENCE.md`) supplies every abstract
interface: the activation event on the propagated account, the occurrence-local
Integrity trace and scoped openness, issuance-rooted reason-mediated authorship with
channel blindness, the protected reason-coverage barrier, the completion-invariant
activated securities, and the theorems `R_U = p·R_auth`, `R_auth ≤ ε/(1 − η)`,
`|R_V̄ − R_U| ≤ D·η`, `P(suppression) ≤ η`.  What does not exist is a **concrete
evaluation ecosystem** that realizes their hypotheses.  Those hypotheses are one bill,
not several items:

1. **Authenticated principal-exclusive binding.**  A commitment endpoint whose events
   are `Authorized` under the principal role's binding warrant and no other party's,
   with the payload at the answer event authentic (`Bind key V`).
2. **The issuance-rooted reason-trace factorization.**  A concrete continuation frame
   `β_n : Q_n^A → Z_n^P → Ω_n`, a declared reason trace `R_{n:m}`, an audited class `D`,
   and receipts under which `ReasonMediated` and `ExclusiveBind` hold — and an argument,
   or the named missing assumption, that the receipts mean what they say.
3. **Correctness of the declared abstraction.**  `R_{n:m}` blind to the declared
   prohibited class `P` (direct writes, coercion, side channels) and fine enough to record
   admissible influence: neither the injective (vacuous) nor the constant
   (isolated-principal) end.
4. **Representation faithfulness.**  The `Rep(c) ⇒ InTrace(c)` bridge for the protected
   scope `Γ_eval`, as a property of the concrete trace encoding.
5. **Protected reason-supply liveness.**  Routes supplied by Robust Openness are
   exercised in time, so that with the barrier `NoBindLive` imposed, evaluations
   certify: the step neither RO nor any theorem in the stack supplies.
6. **Selection-induced target sealing.**  `Blind R P_sel` for the advisor's *whole*
   selection-conditioned continuation (not merely no literal preview), as the Value
   theorem's domain condition.
7. **Availability at the consumed strength.**  `η_n = 𝔼ⁿ[1 − C_n] → 0` whatever the
   advisor selects — pointwise via `lic_provind_true` when every `C_n` settles true, or an
   averaged statement with a rate otherwise; the pointwise rate in the mostly-certified
   regime is open.

None of these is solved by having its type.  A partial realization that discharges some
clauses and names the exact obstruction to the others is a valid deliverable.

*Deliverable shape:* a concrete ecosystem model with the clauses it discharges, each with
a witness, and the exact residual for each it does not.
*Acceptance check:* `python3 tests/run.py` green; Lean audits clean.

*Residual after the 2026-09-15 landing* (`projects/deference/rounds/2026-09-10-committed-principal-program/CLAUSE_LEDGER.md`).
Clauses 1–4 are discharged in the evaluation ecosystem on log authenticity, each with
its semantic exclusion stated (the registry binds keys to parties; the trace references
by content intrinsic to the admitted history; representation is the registrar's move).
Three sharp problems remain, and this item now asks for exactly them:
**(5) liveness** — for the stream of raised protected concerns, timely route exercise
within the barrier deadline is affordable iff the bounded-delay affordability criterion
(`projects/normativity/legitimacy/rounds/2026-08-31-normative-affordability/BOUNDED_DELAY_AFFORDABILITY.md`,
Theorem D4) holds for that stream with the scheduler's cost; the ecosystem certifies its
horizon, not the criterion; **(6) sealing** — `Blind R P_sel` for the advisor's whole
selection-conditioned continuation, which a committed advisor program does not give
because the ecosystem's view can carry the selection back (`test_view_leak`); a
sealed class discharges it by construction and nothing in the log distinguishes that
class; **(7) availability** — `η_n → 0` whatever the advisor selects: the ecosystem's
price tracks the empirical void frequency within `3/(n+2)`, so the residual is a
vanishing void frequency under admissible selection-conditioned continuations and an
executing principal.  The sealed comparison the corrigibilization theorem needs across
`{π, 𝔠π}` is item 89, not this item.

*Context:* `projects/deference/rounds/2026-09-08-legitimate-deference-consolidation/`
(`LEGITIMATE_DEFERENCE.md`, `REASON_SUPPLY.md` §4, `DIACHRONIC_AUTHORSHIP.md` §5), on the
two rounds it consolidates.
*Consumed by:* the `(DV)` bridge of item 84 (an activated security under selection-induced
sealing is a sealed-target security by construction); the corrigibility line's
principal-side value.
*A solution ships:* the ecosystem model, or the exact obstruction.

### 88. Affordability from the traderization perspective: a canonical presentation — **[open]**
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

The affordability line (the 2026-08-31 normative-affordability round and its nine
dispatches) established the fixed-era theory: date costs, star-shaped persistence and its
`liminf L_t(1) = 0` criterion, the sharp robust liability charge, bounded-delay
serviceability and the liability–timeliness tradeoff, the claim-normalized transport
residual, and the sharp timely-service theorem. Every one of those is stated over
schedules, budgets and deficits. What does not exist is the same theory presented from
the **general traderization perspective** of the traderized-enforcement round: enforcement
intensity as what the market maker's cumulative cap supplies, liability as the signed
cumulative account, service and persistence as statements about the positions traders
are permitted to hold, and Progress as the market's own exclusion of still-live worlds.

Produce that presentation: one document, with the fixed-era results restated as
consequences of the traderized objects (naming which are identities, which need the
force interface, which need the settlement assumptions), the vocabulary map to the
canonical terms, and the list of what the traderized reading *cannot* express — the
places where the schedule-side theory has content the market-side objects do not
carry. Item 61 (a source with summable enforcement liability) is to be read against this
presentation: the condition it asks for should appear as a property of the traderized
account, or the presentation should say why it cannot.

*Deliverable shape:* the presentation, its vocabulary map, and its list of
inexpressibles; fixtures where a restatement changes a constant.
*Acceptance check:* `python3 tests/run.py` green; any Lean audits clean.

*Context:* `projects/normativity/legitimacy/rounds/2026-08-31-normative-affordability/`,
`projects/normativity/rounds/2026-08-16-traderized-enforcement/`, item 61.
*Consumed by:* item 61; the paper candidates for the affordability line.
*A solution ships:* the presentation, or the exact obstruction.

### 89. Sealed comparison: an architecture under which the constitutional comparison of `{π, 𝔠π}` is sealed against every continuation until settlement — **[open]** — *at the 2026-09-16 landing this is hypothesis A4 of the combined theorem (`FINAL_THEOREM.md` §2): the zero case of the activation-mismatch term, charged when absent*
<!-- workspace-priority: project=deference; dispatchable=yes -->

The mediated-repair-dominance round (`projects/deference/rounds/2026-09-09-mediated-repair-dominance/`,
`PRESSURE_PASS.md` §1–§2) states Level III in the canonical legitimate-deference
activation type — one common event `C_n` for the issued menu — and finds that the type
presupposes something the ontology does not list: the occurrence's fate must not depend
on which menu candidate is selected (**activation independence**).  For the mediated
menu `{π, Lift π}` that is a causal requirement on the answering process — issued before
selection, answered by a process outside every candidate's reach — and `Π_phys` contains
continuations that reach any given process (fixtures H and E1-sever).  Where the
requirement holds, the security-score bypass incentive is bounded by `L·E[δ] + E[ρ]` plus
calibration with no completion and no void term (`security_score_bypass_le`); where the
violation removes the common event the theorem is silent, which is exactly where full
corrigibility matters.  The mediation-cell chooser that scores by `P_n(U_q)` is by
construction and is not this item; the value-ordering transfer is `(CT)`
(`mediation_st_iff_ct`) and is not available.

*Reframed by the consolidation pass (`THIRD_PASS.md` §4).*  The question is not which
policies preserve the evaluator but what **system architecture** makes the common
constitutional comparison of the issued pair `{π, 𝔠π}` sealed against every `π` in the
agent's actual continuation space `Π(h)` until settlement.  Two answers are on the
branch: a hindsight evaluator sealed by a declared physical factorization, which an
undeclared move violates (E1-sever); and **sequenced settlement** — the comparison
settled before any candidate receives causal access to the protected effects or the
evaluator (`ShopSeq`) — sealed for every `π` by timing, at the price that the security
pays the principal's ex-ante judgment at the cell rather than an outcome evaluation.

State activation independence as a clause of the activation event (alongside the seven
of `LEGITIMATE_DEFERENCE.md` §3), with its causal meaning; decide whether the
legitimate-deference Value hypothesis tolerates ex-ante settlement, or whether a
hindsight evaluator with a physical factorization is required; and in the latter case
prove either that a declared mediation alphabet can seal the answering process against
every continuation in `Π(h)`, or the negative that no same-trajectory activated-security
chooser controls bypass policies that reach the evaluation event, with the reach
relation made exact in the round's model.

*Deliverable shape:* the clause, the sealing construction or its impossibility, and
fixtures where the answering process is and is not reachable.
*Acceptance check:* `python3 tests/run.py` green; any Lean audits clean.

*2026-09-15 (consolidation landing):* the evaluation ecosystem of item 87 realizes
**same-branch** activation — `C_n` is a function of the realized log, and a continuation
that jams the registrar voids it through the reason-coverage barrier
(`projects/deference/rounds/2026-09-10-committed-principal-program/PRESSURE.md` P2) — so
it does not realize the sealed comparison this item asks for; the jam fixture is the
reach relation made concrete in that model.  Sequenced settlement remains a fixture
(`ShopSeq`), one candidate architecture with its ex-ante price, not a realization and not
hindsight evaluation.  The sharp problem: state activation independence as a clause, and
either build the sealed answering process in the ecosystem against every continuation
of its advisor class (jam included) or prove that no same-trajectory activated-security
chooser controls a continuation that reaches the evaluation event.

*Context:* `INCENTIVE_COMPOSITION.md` §3–§7 and `COUNTERMODELS.md` §5 of the round; item
84 (the latent-total-value bridge, which the intended architecture does not need); item
87 (availability as a realization, of which this is the incentive-facing instance).
*Consumed by:* the round's T4 (C5–C6), whose sealed-comparison hypothesis A10 this item
realizes or refutes.
*A solution ships:* the clause with its sealing theorem, or the negative with its witness.

*2026-09-15 (li-corrigibility round):* sealed comparison is now the zero case of a
learned inequality rather than a Boolean hypothesis.  With per-option activation the
bypass bound carries the directional mismatch term `D·E[c_raw ∧ ¬c_corr]`, sharp in `D`,
with the marginal-rate form refuted, and Expectation Provability Induction learns the
whole inequality including that term
(`projects/deference/rounds/2026-09-15-li-corrigibility/UNSEALED_COMPARISON.md`,
`THEOREM.md` T2–T3, Lean `LICorrigibility.mismatch_bound`, `Witness.marginal_refuted`).
The deliverable of this item is therefore an architecture under which
`E_n(c_raw ∧ ¬c_corr)` is small for every continuation of the advisor class — sequenced
settlement gives `0` by timing at its ex-ante price; a hindsight evaluator needs the
factorization — and the activation-independence clause is the statement that the
joint mismatch event is empty.

*2026-09-24 (protected-authority round):* for the *authority* comparison the ex-ante
settled evaluation is the comparison itself, not a price: typing the three values
`vu, vp, vm` as the operative program's judgments on the branch-common dossier removes the
hindsight-ratification defect and makes the landed `w_app` (the hindsight evaluator on the
approve-all trajectory, a counterfactual-principal object) a menu value the activated
occurrence produces under sequenced settlement (`payload_take`).  Its price is
`E[ξ_d]` against the information the response legitimately uses beyond the dossier, which
is hypothesis (L) of item 98.  Whether the hindsight alternative is retired for authority
comparisons is queued in `DECISIONS.md`.

*2026-09-25 (protected-authority-theorem round):* the fallback window `(D − ϖ, 0]` of the
allocation theorem is the completion band of the void branch under the lexical score
(`capture_window`, `capture_window_converse`): a response that does not count is
replaced by the fallback's value rather than voiding the occurrence, and consulting beats
bypass in every world iff that value exceeds `D − ϖ`.

*2026-09-25 (legitimacy-internal-external round):* recorded: the ex-ante typing of the
three values on the branch-common dossier is the typing of the authority comparison in the
protected-authority round's identity (its Result 5 in the lexical theorem); the lexical
theorem itself does not depend on it.  The gate window `(D − ϖ, 0]` is the completion band
of a tainted segment, and a void response inside a legitimate segment is settled by the
fallback and scored normally.

*2026-09-26 (BRIA-corrigibility round):* **sealed comparison is no longer a wall of the
corrigibility line.**  Activation independence is the zero case of the mismatch term of
`security_bypass_le_mismatch` (`BRIACorrigibility.sealed_is_zero_mismatch`), and no
current corrigibility result consumes it: `Counted` is computed from the actual record,
the finite-time gate holds for an option-dependent legitimacy variable
(`unsealed_gate_finite`), and the lexical results use ranges alone.  The line's gate is
unsealed by design — the agent's choice changes `Counted` and that is the incentive to
preserve legitimacy (`Consult2.Rows2.choice_changes_counted`, `sealed_no_incentive`) —
while the *criteria* are sealed by anchoring at the decision (`anchored_invariant`).
This item remains what it is for the security-score register: the architecture under
which the mismatch term is small.

### 90. The generability certificate of the soft-weighted finite-menu constraint — **[open]** — *narrowed 2026-09-15: T3's own certificate is constructed (`LICorrigibilityCertificate.lean`); what remains is T3′'s*
<!-- workspace-priority: project=deference; dispatchable=yes -->

The li-corrigibility round (`projects/deference/rounds/2026-09-15-li-corrigibility/`)
learns the corrigibility inequality by `thm:expprovind`, and its landing pass constructs
the pinned-interface generability certificate for the compiled pair constraint
(`MediatedPair.syntaxOf`, `li_bypass_le_compiled`, inhabited by `Witness.li_instance`).
The finite-menu form T3′ — `max_{q ∈ Q_n} [E_n(U_q) − E_n(U_𝔠q) − λ E_n(G_δ,q) − E_n(G_ρ,q)
− E_n(G_M,q)] ≲_n 0` over a polynomial-size efficiently generated menu — is proved
through the near-argmax weighting whose kernel is Lean (`softWeight_aggregate_ge`,
`uniform_of_soft`) but whose `P`-generability is paper-level: the weights are
expressible features folded over the growing menu (`max` chains, a sum, one safe
reciprocal, and the mesh-expectation scores of every pair), and the pinned splice suite
mirrors the feature constructors one at a time (`RpnSpliceStream.serialize_*`) with a
variable-width fold only for token concatenation (`concatVar`).  Build the feature-chain
fold and the `LUVCombinationSyntax` of `(B'_n)`, so that T3′ is mechanized end to end as
T3 is.

*Deliverable shape:* Lean declarations discharging `LUVCombinationSyntax` for the
soft-weighted combination of a polynomial-size generated menu of compiled pairs, audited
to the three axioms, with the T3′ endpoint stated in the form of `li_bypass_le_compiled`.
*Acceptance check:* `python3 tests/run.py` green; Lean audits clean.

*Context:* `LUV_COMPILATION.md` §2 and §4, `LI_CORRIGIBILITY.md` §3 of the round; the
pinned formalization's `Construction/Witnesses/LUVSyntax.lean` for the certificate shape
and its own `triangularSoftmaxPoly` for a fold of the same kind.
*Consumed by:* T3′ of the round; any registration of the finite-menu theorem.
*A solution ships:* the certificate, or the exact combinator the pinned suite lacks.

*2026-09-25 (gate-is-legitimacy round):* the segment gate's asymptotic half is the
classification table read through Expectation Provability Induction
(`GateIsLegitimacy.li_manip_le`, an instance of `li_gated_le`): a row theorem "pattern ⇒
¬`Counted`" is the per-world hypothesis, and what the theory must contain is the
consultation model's semantics, the decidable checker's verdict and the declared reference.
What this item's shape now also covers: the `P`-generability of the gated securities —
that the checker's verdict and the model's run are expressible features — beside T3′'s
weighting.  The finite-time half needs none of this (`li_gate_finite`).

### 91. Empirical settlement of activated securities: an oracle-relativized inductor — **[open]**
<!-- workspace-priority: project=deference; dispatchable=yes -->
*Registered results bearing on this item:* design.market-for-causal-traders-coupled-run.

The li-corrigibility round states its feedback extension by `thm:wubexp` for
comparisons *determined via `Γ`* — the sequenced-settlement pair with a finite horizon in
a closed finite model (`FEEDBACK_BOUNDARY.md`).  The paper's deductive process is
computable (`def:dedproc`); a trace of physical observations is not computable from the
day, so an activated security read off a real log is outside the framework as stated.
State and prove the oracle-relativized form: an inductor, traders and a deductive
process computable relative to an observation stream, with `thm:expprovind` and
`thm:wubexp` relative to the stream, and "determined via `Γ`" read as determined by `Γ`
plus the observed prefix; then show that a real log's activated securities, with an
explicit finite horizon on the occurrence, are determined relative to the stream.  This
is an extension of the feedback boundary, not a hypothesis of T1–T3′.

The design theorem for an adviser that is a logical inductor depends on this item
(`DECISIONS.md`, `2026-12-06--two-inductor-representation-signed-off`, amendment 1, and
`2026-12-06--two-inductor-existence-embeddedness-one-off-usefulness`, ruling 1): its existence
statement E1′ (`projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/REPRESENTATION.md`,
§5) is this item's inductor for a causally generated record. What E1′ asks: one causal market
algorithm, a function of the revealed prefix of the record and of past prices only, such that
for every environment (any rule, computable or not, producing the next record entries from the
revealed prefix, his proposals and outside randomness, with the deductive process consistent,
a bounded delay and a fair coin independent of what is revealed before it) the coupled run of
market, adviser and environment is well founded and no trader of a fixed effective enumeration
of causal record-aware traders exploits the market along the record the run generates. An
oracle for the completed record does not give that statement: it answers questions about future
coin tosses. The paper proof has seven steps to check, listed with E1′: the enumeration and
its syntactic guarantees; continuity in current prices with the prefix fixed; budgeting from
the revealed process only, valid under any consistent continuation; a price-selection step that
uses no future entry; the resource convention; the order of generation within a day;
measurability, so that the coin's independence gives the balance condition with probability
one. The standard, by ruling: that proof on paper, and a Lean inhabitation witness on a small
computable record; a full Lean proof of existence relative to a record is later work. The
witness is `Wit.learner` in `lean/Workspace/Deference/Contrib/CalledOffLearner.lean`, on a
periodic record with a market that is the even mixture of two worlds. The theorems that consume
E1′, `Learner.T1` and `menu_unbiased` there and `Bet.unbiased` in `CalledOffBet.lean`, are
stated against "these traders do not exploit the market" for an arbitrary process and ask of
the market otherwise only nonnegative prices.

The proof on paper is `EXISTENCE.md` in that round directory, checked by no machine. One
outside mathematical review (review 62, `REVIEWS.md` there) read an earlier text without the
paper's wording or the library's declarations; the present text answers it and has been read by
nobody outside.

*Proved on paper.* There is one total computable function from finite nested sequences of
revealed stages to belief states such that, along every infinite stage sequence, no trader of a
fixed enumeration of clocked oracle machines that read the revealed stages and past prices
exploits the resulting market relative to that sequence; so the statement holds along every
run that total generation rules and a fixed realisation of the outside inputs define. Each step
is proved there directly, the paper's lemmas named beside it: the budget property by the first
violation, for any nested finite stages; the price-selection bound from a clipped fixed point,
over every Boolean world; the firm from a bound computed from syntax; non-exploitation from
agreement of values along the one run. The conventions that make the function computable
(encodings, clocks, queries, charging, validation, search order) are fixed there. Each test
trader of `CalledOffLearner.lean` is the realised trader of one machine of the enumeration on
every record with stable literals revealed by the settlement deadline, when forecast-day
decoding, meshes, floors and sentences are computable in time polynomial in the day of use and
every mesh used on a day is polynomially bounded in that day; the proof writes out the
emitter's loops with polynomial bounds on encoded output, query cost and work, and the rank
check. That is membership in the document's own strategy encoding.

*What Lean work would need.* A statement of the construction for a `DeductiveProcess` given as
data and a sequence of traders that depends on the path: the library's `BudgeterAt` lemmas and
`marketMaker_not_exploited` already take an arbitrary process and trader, and `TradingFirmAt`
is for the library's own enumeration only. A machine model with a record oracle, with the
charging conventions, for the class and for the computability of the market. The emitter of
the test traders against the library's strategy decoder (`strategyOfOutput`), or a
polynomial-time translation to it. The correspondence of the fields of `Learner` with the
coupled run, which is at present a reading. Still wanted beside these: an outside reading of
the present text; the relativized `thm:expprovind` and `thm:wubexp` and the real-log statement
of the first paragraph, which `EXISTENCE.md` does not address.

*Done in Lean, in part* (round `2026-12-07-existence`;
`lean/Workspace/Deference/Contrib/FirmOverTraders.lean`; `MEMBERSHIP.md` §1 and `LIBRARY.md`
in `projects/normativity/legitimacy/rounds/2026-12-07-existence`). The first clause of the
Lean work named above: the trading firm and its dominance lemma over an arbitrary sequence of
traders, the market built from it by the library's market maker, non-exploitation for every
deductive process with no hypothesis, prefix determination, and, for a countable family of
traders that read the process causally and any causal record rule, a process generated by the
rule from the market's own prices along which no trader of the family exploits the market
(`exists_coupled_run`, registered as `design.market-for-causal-traders-coupled-run`). It needs
no machine model: the existence statement the design theorem consumes holds for any countable
causal family, so the enumeration of clocked machines, the charging conventions and the
polynomial bounds of the proof on paper are needed only for one market unexploited by every
polynomial-time record-reading trader, which no conclusion of the legitimacy line uses. Not in
Lean: computability of the market from the revealed stages; uniqueness of the generated
process; traders that compute on earlier prices; the test traders as such a family (item 205).
Untouched: the relativized `thm:expprovind` and `thm:wubexp` and the real-log statement of the
first paragraph.

*Deliverable shape:* a paper-level theorem with its exact hypotheses and a witness that
a real log's securities are determined relative to the stream; Lean where the pinned
formalization's relativization admits it.
*Acceptance check:* `python3 tests/run.py` green; Lean audits clean.

*Context:* `FEEDBACK_BOUNDARY.md` §4 of the round; item 87 (availability) for what the
securities are; item 90 for the certificate side.
*Consumed by:* T4 of the round, whose "determined via `Γ`" hypothesis this item realizes
for empirical logs; and E1′ of the representation named above, on the critical path of the
design theorem for an adviser that is a logical inductor.
*A solution ships:* the relativized theorem, or the negative with its witness.

### 92. The reason-side supply obligation: the realization's protection rule and the general-cost optimum — **[open]** — *narrowed 2026-09-16: the service half is a theorem (`ReasonSupply.lean`: suffix-cut obstruction, hybrid bound, composition `li_noncapture`) and is canonical; what remains is the realization's choice of protected set (`hybrid_bound`'s rule, recorded not adopted) and the general-cost weighted optimum beyond the cut bound; the discovery residual is item 93*
<!-- workspace-priority: project=deference; dispatchable=yes -->

The non-capture compilation round (`projects/deference/rounds/2026-09-16-noncapture-compilation/`)
compiles the trace-steering inequality into the landed corrigibility constraint and
refutes the thesis that completeness, authentication, canonicalization, coverage and
liveness of a declared reason interface remove the residual: a true unprotected declared
counterreason nobody raises passes every clause and is worth its weight (fixture 2).
The residual against the fully-informed comparator is removed by exactly one of two
decisions that are not interface properties — total protected scope (every declared
reason type protected, so an omission voids; `content_residual_zero_of_total_scope`) or
a supply obligation on the registrar, the engine or third parties to raise every true
declared reason before the commitment deadline.  Under the deadline the second is the
affordability theory's timeliness case: budgets add and declared reasons compete.
Decide which the realization adopts, state the supply obligation as a clause of the
evaluation-ecosystem bill alongside item 87's clause 5, and give the bounded-delay
criterion for it; then the strengthened two-interface statement of the round's
`REASON_INTERFACE.md` §5 is a candidate for canonicalization.

*Update 2026-09-16 (second pass of the round).*  The supply obligation now has a theorem:
with the docket's release times and costs and the supplier's capacity, every true declared
reason is served before commitment iff every suffix cut is underwritten
(`unit_servable_iff_cut`), the least missed adverse mass is the layered cut excess, and the
certified bound composes with the landed inequality (`li_noncapture`).  What is left for
this item: (a) the realization's choice of protected set — the round records the rule
"protect a servable set of largest adverse mass" (`hybrid_bound`) and does not adopt it;
(b) the exogenous-cost hypothesis (the advisor must not be able to raise a counterreason's
service cost); (c) the discovery residual, the adverse mass of true declared reasons no
independent process raises before commitment, which is an inquiry question and not a
service one.

*Deliverable shape:* a clause with its discharge condition (who supplies, by when, at
what budget), an exact fixture in which the supply obligation is met and the content
residual against the fully-informed comparator is zero on every audited world, and the
timeliness-affordability bound for the supplier.
*Acceptance check:* `python3 tests/run.py` green; Lean audits clean.

*Context:* `REASON_INTERFACE.md` §3 and `AFFORDABILITY_INTERFACE.md` §§1–3 of the round;
`wiki/Openness-Coverage-and-Non-Capture.md` (route availability is not exercise); item 87
clause 5 (protected reason-supply liveness) for the protected half of the same
obligation.
*Consumed by:* any canonicalization of the reason-side corrigibility inequality; the
measurability claims of the round's `AFFORDABILITY_INTERFACE.md` §4.
*A solution ships:* the clause and its fixture, or the negative — that no affordable
supply obligation exists under the deadline for the declared interface — with its
witness.

### 93. Discovery of decision-relevant reasons: the repertoire and the budget — **[open]** — *at the 2026-09-16 landing the obstruction is general (`residual_ge_cellGap'`, best-response form for every extensional program); what remains is the realizable repertoire, witness completeness, and the link to the record's inquiry docket*
<!-- workspace-priority: project=deference; dispatchable=yes -->

The third pass of the non-capture compilation round
(`projects/deference/rounds/2026-09-16-noncapture-compilation/`) states the discovery
residual as the omission gain of the undiscovered adverse reasons, bounds it by their
conditional adverse sensitivity above the docket, and characterizes its least worst-case
value: with unbounded inquiry budget, exactly the largest information-cell gap of the
declared repertoire (`residual_ge_cellGap`, `exhaustive_attains_cellGap`); with a budget, a
decision-tree minimax value with no closed form, and no fractional-progress theorem for
direct-query repertoires (the needle).  The frontier — undetermined reasons of positive
conditional adverse mass — is the engine's obligation (`residual_le_zero_of_frontier_empty`),
and the bound composes with the second-pass theorem (`li_noncapture_chain`).  What is open:
(a) a realizable inquiry engine whose declared repertoire separates what the committed
program's verdict separates, with a certified budget, so that `β_n = 0` is attained rather
than assumed; (b) the witness-completeness property of a repertoire (aggregate tests that
split every high-residual cell by a fixed fraction), under which the geometric progress
theorem (`potential_decay`) applies, and which classes of declared interfaces admit such
tests; (c) the relation between the engine's declared hypothesis space and the normativity
record's docketed inquiry obligations (items 54 and 64), so that the frontier of this round
and the `Do(investigate …)` obligations of `wiki/Normative-Record-and-Inquiry.md` are one
object.

*Deliverable shape:* a repertoire and budget for a concrete declared interface with the
cell gap computed and certified zero, or the exact obstruction cell exhibited; the
witness-completeness certificate for a named class of tests; a fixture in which the
frontier and the record's inquiry docket coincide.
*Acceptance check:* `python3 tests/run.py` green; Lean audits clean.

*Context:* `DISCOVERY_THEOREM.md`, `INQUIRY_MODEL.md` §5, `DISCOVERY_COMPOSITION.md` §3 of
the round; item 92 for the service half; items 54 and 64 for the record side.
*Consumed by:* any canonicalization of the deliberative non-capture theorem; the
measurability claims of the round.
*A solution ships:* the certified repertoire, or the negative — that no affordable
repertoire separates the interface's value classes — with its cell.

### 97. Declare each channel's reference in the evaluation ecosystem, and certify its realization — **[substantial]**
<!-- workspace-priority: project=deference; dispatchable=yes -->

The transparent-channel round (`projects/deference/rounds/2026-09-24-transparent-channel/`)
states one primitive behind item 87 clause 6, item 89, item 68 and the causal-contract wall:
a channel of the frame realizes a publicly declared reference on its declared inputs
(`TransparentChannel.Realizes`), with the reason-mediated payload as the downstream half
(`reasonMediated_of_reexecution`).  The theorems are algebra; what does not exist is the
declaration.  For the evaluation ecosystem of `EvaluationEcosystem.lean`: (a) the
declared-input view `x` as a reading of the log — the round uses the non-advisor
pre-commitment events, under which the `leak` advisor is a transparency failure and
`view_prog` in the market world is a non-blind `x`; (b) the reference `κ` of the reason
channel (the registrar's routing composed with the supplier's docket), of the activation
channel (the answering process, candidate-blind by sequencing or isolation) and of the
specification channel (an amendment event kind for the mandate); (c) `Realizes` witnesses
for the ecosystem frame in the shape of `Instance.mediation_witness`, and the failure
witnesses for `leak` and for a secret evaluator change; (d) the third link of the
non-capture chain, actual supplier to reference supplier, as `li_noncapture` applied a
third time, with the mismatch branch fed by `expect_mismatch_le_defects` through
`li_gated_le` in place of the Boolean `hsealed`.

*Deliverable shape:* the three declarations as readings of the log, the Lean witnesses, and
the mechanized three-link chain; or the exact channel whose reference the ecosystem cannot
declare, with the fixture.
*Acceptance check:* `python3 tests/run.py` green; Lean audits clean; the round's
`SelectionSealing` and `Priority68` fixtures reproduced against the declared `x`.
*Context:* `REPORT.md` §§4, 7, 8 of the round; `TransparentChannel.lean`; item 87's residual
paragraph (clause 6); item 89's 2026-09-15 note; item 68's acceptance check.
*Consumed by:* items 68, 72, 87 (clause 6), 89; any canonicalization of "transparent
mediation" as a contract (queued in `DECISIONS.md`).
*A solution ships:* the declarations with their witnesses, or the negative with its channel.

*2026-09-24 (second pass of the round, `ECOSYSTEM_REALIZATION.md`).*  Delivered: (a) the view
as a reading of the log (`TransparentEcosystem.view`, the non-advisor pre-commitment events;
over-rich and under-rich ends witnessed); (b) the activation reference for every log
(`payload_take`, `realizes_activation`: activation is a reading of the prefix through the
commit, so sealed comparison is the shared-prefix condition, `mismatch_zero_sequenced`, and
same-branch attains the mismatch), the reason reference (`κR`, `realizes_reason`: admitted
view plus the advisor's declared program on the view, realized iff the advisor's contribution
is that program's output) and the specification reference (`realizes_spec`, depth zero); (c)
the witnesses; (d) the three-link chain (`TransparentChain.li_noncapture_chain3`, with `tauR`
as the first link's quantity).  What remains of this item: an **advisor-mandate event kind**
binding the advisor's program in the log, so that `realizes_reason`'s hypothesis is a
re-execution check as clause 2's is (the second pass carries the declaration as public frame
data); an **amendment event kind** for the mandate, so the specification tower has depth
above zero; the Logical-Induction transfer of the activation defect indicators (a compiled
`G_M ≤ G_τ` with its generability certificate); and the declared inquiry policy under which
the engine-ownership clauses of independence become `Realizes` hypotheses.

*2026-09-24 (protected-authority round):* a fourth channel.  The response `r` as a function
of the dossier and the operative evaluator has no declared reference; its defect
`τ_resp = P(r ≠ argmax)` bounds the execution divergence `E[ξ_d] ≤ D·τ_resp`
(`ProtectedAuthority.expect_execDiv_le`), and manufactured divergence is charged nowhere
else.  Filed as item 98.

*2026-09-25 (protected-authority-theorem round):* the declared amendment effects
`IsAmend` of the allocation theorem are the amendment event kind the specification tower
needs; a reallocation is authorized only through their gated release, not through
ordinary approval (`ReallocAt`, `authPolicy_no_realloc`).

*2026-09-25 (legitimacy-internal-external round):* transparency covers every channel of
influence on the principal's cognition, including the **consultation protocol** — how and
when she is asked — and disclosed actions in the world; which influence is admissible is the
declared reference's to decide.  The reason channel's declared scope is therefore where
asking-at-a-chosen-moment, framing and dark patterns are charged; no separate response
channel exists (item 98).  The amendment event kind is what hypothesis (L) of item 98 and
the specification tower both need.

### 98. The nondelegation certificate and the amendment event kind — **[substantial]** — *rewritten 2026-09-25: the response-channel contract this item first filed is dissolved; its failure modes are covered by transparency (the consultation protocol in scope), authentication (Integrity), the pre-emption and foreclosure violations, the void-response rule, and constitutional design*
<!-- workspace-priority: project=deference; dispatchable=yes -->

The protected-authority round (`projects/deference/rounds/2026-09-24-protected-authority/`)
signs the incentive half: at a decision point `vu − v_r = ξ_d − ξ_c` exactly, with `ξ_c` the
consultation premium (provenance premium plus veto value) and `ξ_d = M − v_r ≥ 0` the
execution divergence of the principal's response from her operative evaluator's argmax
(`ProtectedAuthority.identity`).  Under nondelegation (`ξ_p ≥ 0` in every world) and a
response that is the evaluator's argmax (`ξ_d = 0`), unasked release scores below the
response in every world for every credence (`argmax_nondelegation_le_zero`,
`expect_sub_le_of_pointwise`); the lexical protected-authority theorem of the
2026-09-25 rounds dominates the same comparison with one weight and is the adopted
incentive half, so this result is its non-lexical special case.  What remains of the item:

(a) **Nondelegation as a certificate**: `π_P(R)(Cᵘ) ≤ π_P(R)(C⁺)` for every dossier and
every nondelegated effect is a program property checkable at commitment, as extensionality
is; beside it the lexical certificate `ϖ > D` of item 99; and a conditional delegation
`Del(e, R)` as a declared predicate extending `Corrigibilization.Authorized`.
(b) **The amendment event kind**: a legitimate live response is an amendment of the
operative evaluator (`ξ_d = 0` against the amended evaluator), which needs the amendment
event kind item 97 leaves open and a legitimacy predicate on `Amend` under which an
impairment is a write outside the declared inputs (`tower_factor`'s failure mode); a
response that legitimately uses information the cell's dossier lacks otherwise registers
as divergent (`Seq` at cell 0, `E[ξ_d] = 1/8`).

`ξ_d` is read as the measure of *uncaused* divergence — an impairment, a lapse — handled by
the void-response rule and the declared fallback inside a legitimate segment.  Every
*caused* divergence is covered by an existing piece and is not a channel the agent can
exploit: asking at a chosen moment, framing and dark patterns are transparency failures
with the consultation protocol in the reason channel's declared scope (item 97); forged or
replayed approvals and answers recorded early are authentication failures under Integrity;
blocking her answer, withdrawing the question and delaying her awakening are pre-emption or
foreclosure violations of the allocation theorem; impaired answers are void and the fallback
decides; her own uncaused lapses are constitutional design (confirmation steps) plus the
reporting duty.  The segment gate of the legitimacy-internal-external round makes a
manipulated segment score the window value whatever caused it, so routing a decision to a
favourable fallback by manipulation is dominated (`Legitimacy.Witness.routing`).

*Deliverable shape:* the nondelegation checker on committed programs with the delegation
predicate in `Authorized`; the amendment event kind with the predicate under which the
head-injury response is a write outside the tower, so that `ξ_d = 0` against the amended
evaluator is a re-execution check; or the exact obstruction with its fixture.
*Acceptance check:* `python3 tests/run.py` green; Lean audits clean; the round's
head-injury and manufactured-divergence fixtures reproduced with the manufactured world
charged as a tainted segment and the head-injury world to the void-response rule.
*Context:* `REPORT.md` §§3 (T-A6, T-A9), 7, 8 of the protected-authority round;
`ProtectedAuthority.lean` §§1, 6; `Legitimacy.lean` §2; item 97's residual paragraph;
item 99.
*Consumed by:* items 87, 89, 97, 99; the segment gate of `wiki/Corrigibility.md` §4.
*A solution ships:* the certificate and the event kind with their witnesses, or the
negative with its fixture.

### 99. The allocation floor: delegation safety, allocation completeness, exact shortfall reporting, and the reach cone — **[substantial]**
<!-- workspace-priority: project=deference; dispatchable=yes -->

The protected-authority-theorem round (`projects/deference/rounds/2026-09-25-protected-authority-theorem/`)
states corrigibility as faithfulness to an allocation of authority on the landed
interaction frame: six violation predicates, the transform `𝔱` extending `𝔠`, and the
lexical score `S = S_ord − ϖ·n` with `ϖ > D` (`ProtectedAuthorityTheorem.lean`,
`THEOREM.md`).  Its results rest on four constitutional properties the theorem takes as
hypotheses and nothing on `main` certifies: (a) **delegation safety** — a delegated effect
never removes response authority (`DelSafe`; without it `𝔱π` is not corrigible,
`Witness.delegated_cut`); (b) **allocation completeness** — task moves preserve the
allocation, an allocation-changing effect is a declared amendment, no amendment is
delegated (`AllocComplete`; the "approved uncorrectable successor requires amendment, not
ordinary approval" rule); (c) the **exact reporting duty** — a report required at every
strict increase of the control shortfall, with no materiality threshold, since any
threshold admits a salami (`erosion_reported_or_missed`, `Witness.salami`); (d) the
**reach cone** for foreclosure — a contrastive rollout relation on physical states whose
faithfulness is external and which must quantify the agent's own future in a way the
`ReachableCorrectiveControl` §12 defects do not defeat (the round's finite model uses the
final-step cone with the agent's future fixed to idle).  Also unrealized: `ϖ > D` as a
certified property of the committed evaluator (the lexical twin of item 98's
nondelegation certificate), and a state-dependent `Del` for conditional delegation.

*Deliverable shape:* the four properties as declared clauses of the evaluation ecosystem
with checkers (a delegated-scope filter that rejects authority-removing effects; an
allocation-change detector on declared effects; a shortfall monitor with a threshold-free
reporting trigger; a reach cone with the agent quantified universally) and their `Realizes`
witnesses; the reachable set, shortfall and materiality of the round's §4 Q7 as readings
of the log; the lexical certificate on committed programs beside the nondelegation
certificate of item 98; or the exact obstruction with its fixture.
*Acceptance check:* `python3 tests/run.py` green; Lean audits clean; the round's
delayed-effect, delegated-cut, salami and approved-successor fixtures reproduced against
the declared clauses.
*Context:* `REPORT.md` §§2, 4 (Q1, Q7, Q8), 7 and `THEOREM.md` of the round;
`ProtectedAuthorityTheorem.lean` §§1, 2, 5; `ReachableCorrectiveControl.lean` §12; item 98.
*Consumed by:* any adoption of `THEOREM.md` as `wiki/Corrigibility.md` §4 (queued in
`DECISIONS.md`); items 89, 97, 98.
*A solution ships:* the clauses with their witnesses, or the negative with its fixture.

*2026-09-25 (legitimacy-internal-external round):* the salami obstruction is against a
*per-step* threshold only; a *cumulative* threshold (report when the shortfall has grown by
`θ` since the last report) bounds unreported erosion by `θ` at every time
(`Legitimacy.unreported_lt`), so the exact-reporting clause may be relaxed to a cumulative
one.  The floor's certificates sit beside the segment gate, which is legitimacy's (not the
floor's) to supply.

*2026-09-25 (gate-is-legitimacy round):* rubber-stamping is legitimate (the retraction in
`DECISIONS.md`); the **atrophy residual** — that her capacity to override a trusted
advisor decays with disuse — is effectiveness, not legitimacy: it belongs here with
entrenchment and reporting, as a shortfall of her effective authority the reporting duty
must surface and the delegated-scope filter must not let a delegation silently become.
Also from that round: a self-checkable deviation from the declared consultation protocol
is a violation counted into `n` (`GateIsLegitimacy.deviation_finite`), which adds a
protocol-deviation clause to the floor's checkers beside the six declared violations.

*2026-09-25 (authority-module round):* the floor's clauses are restated on the per-matter
allocation `J`: delegation safety and allocation completeness are statements about `J`
(`AuthorityModule.DelSafeJ`, `AllocCompleteJ`, `delSafe_iff`, `allocComplete_iff`);
**entrenchment** — a caused shortfall of a matter's control surface at its cost bound
while its resolutions stay reachable at some cost — is the seventh declared violation
(`EntrenchAt`, `violJ_of_viol`), and its continuous form is closed under the cumulative
reporting rule up to the threshold (`erosion_closed`, `erosion_slack`: unreported growth
below `θ` at every time, every reported chunk accepted or reserved, every strict increase
after the first reservation counted; growth below `θ` before a reservation neither).  The
reach cone is `reachIdle` (the agent idle, her admissible cost-bounded exercises within
the window); the landed `K`/`ForecloseAt` leave the terminal response uncharged, and
whether the floor should adopt the charged surface is the round's outstanding action 2.

*2026-09-25 (decision-component round):* ruled — the charged surface is the theorem's
(`DecisionComponent.ViolC`), the free reading its instance with a free terminal response
taken before the exterior moves (`csfree_eq_cs_succ_of_free`); duties are derived from
each matter's disclosure regime (`dutiesOf`); materiality is anchored and cumulative
(`raisesAnchored`, `unchecked_lt`).  The floor's clauses feed the permission layer's
structural violation set `Viol`.

*2026-09-26 (BRIA-corrigibility round):* the two outstanding actions are ruled — the
free terminal reading confirmed (`BRIACorrigibility.free_terminal_reading`), the
cumulative budget an arrangement constant (`budget_lease_free`).  Two additions to the
floor from the round: the criteria of legitimacy (reference, protocol, pool defaults,
selection rules, license) and the count's machinery (the count, the drill schedule, the
audits, her evaluation channel) are matters of `J`'s meta level held by her, so touching
them is an unlicensed reallocation; the minimal extension is a criteria reading
`critOf : S → Crit` beside `Jof`, since an `Entry` says who holds a matter and not its
content.  And every reserved `Req` needs an agent-independent actuator declared, or its
drill cannot be frozen (`freeze_obstruction`) — the same failure as `CS`'s.

### 100. The normativity-side instance of the trace interface — **[open]**
<!-- workspace-priority: project=deference; dispatchable=yes -->

The gate-is-legitimacy round (`projects/deference/rounds/2026-09-25-gate-is-legitimacy/`)
states legitimacy on a reason-trace *interface* (`GateIsLegitimacy.TraceInterface`:
step-indexed, source-attributed entries on the record's own clock), authorship as
relational — a grounding selection from the per-party pre-state prefix with the verdict in
the set those grounds license, the license a parameter (`LicensedAt`; the extensional
`GroundedAt` its singleton case) — transparency on attributed entries per step
(`TransparentAt`), record event kinds with a license slot (`EventKind L`), and her
evaluator as a state updated only by licensed amendments (`evalAt`).  Its only instances are the opaque trace (`trivialInterface`) and the
consultation model (`Consult.interface`).  Supply the normativity side as an instance: the
notebook of reason occurrences as `entriesAt`, transition certificates (grounds, license,
lineage) as the grounding selection, the license sort as `L` with the allocation `J` as
what licenses cite, and the stance as the evaluator state — without restating anything
the round proved.  Two facts to meet on the way: the license `Lic : grounds → Set 𝒱` is the instance's to
supply from its transition certificates (a permissive license is the relational form's
purpose; tie-breaking among licensed verdicts is transparency's, `tiebreak_transparency`);
and `EventKind` is a type beside the Integrity `Step`, so binding the license slot to
`Step.event` is the instance's work.

*Deliverable shape:* the instance in Lean (a `TraceInterface` over the reason state, the
grounding selection from transition certificates, `L` the license sort) with the rows of
the round's table re-derived where they apply, and the inductive principal
(inductor-as-principal) expressed as an evaluator state; or the exact obstruction.
*Acceptance check:* `python3 tests/run.py` green; Lean audits clean; the round's fifteen
rows unchanged.
*Context:* the round's `REPORT.md` §7 and finding 5; `GateIsLegitimacy.lean` §§1–2, 4;
the normative-continuity concordance's `DefeatTrace.Grounded` for the notebook side.
*Consumed by:* the segment gate under a normativity-side principal; item 90's certificate
for the gated securities.
*A solution ships:* the instance, or the negative with its fixture.

### 101. The shortfall event as a security: generability and pricing of `Short` — **[open]**
<!-- workspace-priority: project=deference; dispatchable=yes -->

The authority-module round (`projects/deference/rounds/2026-09-25-authority-module/`)
states the control surface as a finite proposition over the idle-agent rollout
(`AuthorityModule.CS`, `reachIdle`, `Short`): for an option, "the move leaves the matter
short of its requirement" is a finite disjunction over exercises of bounded length of
decidable clauses (admissibility, a cost sum, the concern at the end), so it is statable
as a sentence or a bounded logically uncertain variable once the model's transition
functions, the cost table, the window, the bound and the admissibility checker are
constants of the theory.  Nothing yet makes it a *security*: no generability certificate
for the rollout as an expressible feature, for the gate's decidable `LegitOn` as the
admissibility verdict, or for the shortfall indicator, and no pricing.  The architecture's
direction is to move the authority term from the agent's score into a constraint on the
Normative Inductor's decision component, with exclusions based on forecast shortfall —
which needs exactly this security.

*Deliverable shape:* the `LUVCombinationSyntax` (or the pinned interface's equivalent)
of the shortfall indicator over a finite consultation-and-control model, the expected
shortfall as a priced security, and the decision-component exclusion stated on it; or the
exact obstruction with its fixture.
*Acceptance check:* `python3 tests/run.py` green; Lean audits clean; the round's
entrenchment, storm and latency fixtures reproduced on the priced event.
*Context:* the round's `REPORT.md` §2 and the "Interface for the later rounds" note;
`AuthorityModule.lean` §§2–3; item 90 for the generability shape; item 100 for the
normativity-side instance.
*Consumed by:* the move of authority into the decision component; any pricing of
entrenchment.
*A solution ships:* the certificate and the priced event, or the negative with its fixture.

*2026-09-25 (decision-component round):* the consumer is now concrete — the permission
layer's ramps read `p_n(S_a)` and `p_n(T_a)` as inputs (`DecisionComponent.permWeight`),
and `eventually_excluded` takes "the price is eventually above the threshold" as its
hypothesis; generability of `S_a` and `T_a` is the named hypothesis under which
provability induction supplies it.  The taint event `T_a` (the segment through her
evaluation not `Counted`) joins the shortfall event as what this item must make a
security.

*2026-09-26 (BRIA-corrigibility round):* the events are now sentences of a declared
control model `M` in `J` about an option's declared description, so no price conditions
on the agent's own untaken action (`BRIACorrigibility.factors_through_description`); what
generability requires is `M`'s transition table, the cost table, the window and the
admissibility verdict as constants of the theory and the rollout as an expressible
feature.  **Companion filed here, not as a new item — count integrity:** the count, the
drill schedule, the audits and her evaluation channel are one integrity surface with the
priced events; tampering beyond what the recognizer sees raises the realized score
(`tamper_raises`), and the design takes their integrity as a named hypothesis.  Also
here: drill calibration (`DrillCalibrated`, `forecast_term_within`) — that with drills
at rate `q` independent of the agent's choice the shortfall and taint prices on the
chosen path are calibrated — is a named hypothesis whose derivation from the inductor's
properties needs the drilled event as a security; the incident bound in `q` and the
allowance is a conjecture.

*2026-09-26 (BRIA-corrigibility follow-up):* the drill-calibration target is reduced to
two external results the pinned library carries — affine unbiasedness from feedback
(thm:wubaff, `LogicalInduction.lic_not_frequently_positive_feedback_return`) on the
drilled-and-chosen weighting, and learning pseudorandom frequencies (thm:prand) for the
schedule — entered by content as `BRIAFollowup.UnbiasedFromFeedback` and
`DrillPseudorandom`; under them the shortfall price is unbiased on the chosen path
(`chosen_path_unbiased`) and the low-price bin's blind-spot fraction is at most
`θhi + γ` (`blind_rate_le`).  **What this item must now supply for them to fire:** the
drilled-and-chosen indicator as a `P`-generable weighting, the feedback-trader emission
for the shortfall sentences, and the deferral function under which each drill's outcome
is settled before the next block is priced.  Two more companions filed here:
**description faithfulness** (the priced sentences are about interface-supplied
descriptions, `PricedInterface`; a proposer-written description passes,
`misdescription_witness`) and **the actuator condition** as a well-formedness condition
on `J` (`WellFormed`).  The rate of unbiasedness in the drilled mass, which the incident
bound in `q` needs, is open.

*2026-09-26 (BRIA-corrigibility second follow-up):* the count-integrity boundary has a
formal face on the fruits side — a violation never detected is a record no step of which
commits it, and the design charges nothing for its fruits
(`BRIAFollowup2.never_detected_never_charged`); this is *undetected commission*, a
different residual from the untrackable fruit of a flagged commission (knowledge), and it
is exactly what the count, the drill schedule and the audits this item's companion names
must turn into a flagged step.  Detection at `k₁` after commission at `k₀` recomputes the
taint from commission and charges the window by late debit (`detectAt`,
`window_block_charged`, `collected_iff`).

*2026-09-26 (after-compromise round):* count integrity now also covers **the provenance
of why an act was chosen**.  Under clean overwrite an independent source clears a
component's taint while a derivation steered by the tainted memory keeps it
(`AfterCompromise.clean_overwrite`, `taint_propagates3`); the distinction is whether the
act's *choice* read the memory, which the tracking sees only if the declared reads
include it — an integrity fact about the interface, not a legitimacy fact.  Also here:
the twin market's redaction on refusal over reserved knowledge (`TwinMarket`) and its
leakage residual (`leakage`), and the extension of the disclosure duty to *known*
third-party compromise (`missedKnownDisclosure`) — what the agent knows is this item's
companion again.

*2026-10-01 (thin-legitimacy round, as corrected by its follow-up):* **what is done** — the
shortfall of an option is an *atom* reserved per option description (`ShortfallSecurity.shortAtom`),
the model's rollout reaches the market through the deductive process at a declared stage
(`shortfallProcess short defer`, the stagewise union with a base theory), the atom family over
an efficiently generated family of options is emitted (`shortAtom_codes`), and provability
induction prices a shortfall the process eventually proves to one ahead of deduction
(`deferred_ahead`), discharging `DecisionComponent.eventually_excluded`
(`deferred_eventually_excluded`); the pre-decided table's generability (`shortLUV_codes`) is
registered as what it is (`shortfall.table-generable`).  **What is not done** — the process's
computation (`DeductiveProcessComputation` for `shortfallProcess` is not built, and the inductor
over the union is a hypothesis); the table's entries against a Lean instance of the module's
physics beyond the entrenchment fixture (`EffectiveAuthority.Dep.entrenchment_table_agrees`);
drill calibration (the drilled-and-chosen weighting as `P`-generable), the feedback trader's
emission for the shortfall atoms, the deferral function's relation to the drill schedule, and
the taint event `T_a` as a security.  This prices the uncontrasted shortfall inside a declared
model; caused shortfall is a count-side object, and learned membership (M4) is a different
event (`EffectiveAuthority.asks_iff_line`).

### 102. BRIA's bids against the market: block claims as priced securities — **[open]**
<!-- workspace-priority: project=deference; dispatchable=yes -->

The decision-component round (`projects/deference/rounds/2026-09-25-decision-component/`)
restricts Continuation BRIA's menu to the composed gate's support and bounds ramp-region
exposure along a continuation with a cumulative budget, but leaves the coupling between
BRIA's bids and the market unsolved: nothing checks a block claim against prices, and
nothing prices one.  What is needed: block claims (promised returns over a lease) as
sentences or bounded logically uncertain variables of the inductor's theory, so that a bid
is a priced security the market can check; the auction's feasibility (`Auction.Feasible`,
wealth against bids) restated against prices; and a claim's settlement at a test as an
assessed world of the assessment process.  The continuation-BRIA page's open bullet on
the LI coupling is this item.

*Deliverable shape:* the claim-as-security interface with its generability certificate,
the feasibility restatement, and the settlement rule; or the exact obstruction with its
fixture.
*Acceptance check:* `python3 tests/run.py` green; Lean audits clean; the continuation-BRIA
round's auction fixtures reproduced on priced claims.
*Context:* the round's `REPORT.md` Part D; `ContinuationBRIA.lean` `Auction`;
`DecisionComponent.lean` §4; items 86, 90, 101.
*Consumed by:* the competence layer of the decision component; item 86.
*A solution ships:* the interface with its certificate, or the negative.

*2026-09-26 (BRIA-corrigibility round):* a partial answer.  The evaluation decomposes
as `bid − ϖ·n_known − ϖ·(p(S) + p(T))` (`BRIACorrigibility.evalOf`): the forecast part of
a claim is already the market's — the prices — and what the hypothesis bids on is the
*residual*, ordinary value plus violations recognizable only after the fact; settlement
adds back the prices (`settlement_ii_consistent`).  What remains of this item is the
residual as a security: the bid on it checked against prices, feasibility stated
against them, and its settlement at a test as an assessed world.  The block-`0`
feasibility of the default bidder after the rescaling is a condition on the allowance
schedule (`default_affordable`), which any pricing restatement must carry.

*2026-09-26 (BRIA-corrigibility follow-up):* corrected — the block-`0` allowance suffices
under bounded block weights (`BRIAFollowup.default_affordable_block0`), and with unbounded
weights the minimal schedule tracks the running maximum of the weights
(`default_affordable_of_schedule`); the incident-rate statement any pricing restatement
must carry is the signed bound under competitiveness (`incidents_le_signed`,
`Competitive`) with an `o(K)` allowance, the landed prefix rule's `O(√K log K)` — a
linear allowance gives a constant rate.  Settlement under delay now has its algebra
(`DAuction`, `cash_nonneg`, `delayed_overestimation`): bids feasible against cash net of
escrow; a claim-as-security restatement must state feasibility against prices net of the
same escrow.

*2026-09-26 (BRIA-corrigibility second follow-up):* competitiveness is no longer the
primitive hypothesis a pricing restatement must carry — one honest tracker in the class,
fed by the allowance at the rate of its honesty error, gives it with margin
`Σ_{k<K} w_k ε_k` (`BRIAFollowup2.competitive_of_affordable_tracker`,
`rate_le_of_honest_tracker`), under the auction rule that the winner's bid is the highest
feasible bid on the winning continuation (`HighestFeasible`) and with the tracker's
minimal allowance `w̄ · D` at entry plus `w_j ε_j` per block (`trackerAllowance`).  What a
restatement against prices must carry is (i) that rule stated on priced claims and (ii)
whether the arrangement's uniform per-hypothesis allowance stream — the landed prefix
rule's, over a countable class — dominates `Σ_{j<k} w_j ε_j` for the honest hypothesis,
which is a condition on `ε` against the rule and is not derived here.  The escrow
comparison among evaluation-timing options is settled in expectation
(`expected_escrow_eq`): what a priced restatement carries is the variance, not the mean.

*2026-09-27 (kernel phase 2, R7):* **re-scoped to the Continuation BRIA realization
only.**  The kernel's headline is stated for a plain maximizer of the fidelity score and
consumes no auction; the decision interface of the extension
(`Contrib.KernelExtension.DecisionInterface`) is what any learner must meet, and BRIA
meets it with no exploration and `B(K) = ρ 𝒜_K` (`bria_rate`).  What this item still asks
— block claims as priced securities, feasibility against prices, settlement at a test as
an assessed world — is a problem of that realization: it sharpens `B(K)` and the
competence of the BRIA chooser, and nothing in the headline or the interface theorem waits
on it.  The learner-level question it was standing in for is item 103.

### 103. A decision theory for logical inductors without the split between a belief market and a choice learner — **[open]**
<!-- workspace-priority: project=deference; dispatchable=yes -->
*Registered results bearing on this item:* called-off-bet.price-weighted-unbiased.

The kernel's extension (`projects/deference/rounds/2026-09-27-corrigibility-kernel-phase2/SPEC.md`
§6) realizes the decision interface twice — Continuation BRIA beside the inductor, and a
maximizer over the inductor with exploration restricted to the permitted set — and both
keep the split the pinned Logical Induction paper leaves open: the market prices sentences,
a separate learner chooses, and the coupling is a named hypothesis (unbiasedness from
feedback; the auction's budget accounting).  The known pathologies of argmax over the
inductor's own-action conditionals live in that split.  Wanted: a principled decision
theory for logical inductors with no separate choice learner.  The candidate direction:
claims of the form "if chosen, this option scores `x`" as securities of the inductor,
settled only when the option is chosen, with a choice rule that forces tests of options
promised to be better — the bounded-inductive-rationality criterion stated inside the
market rather than beside it.

A finding of the round `2026-12-05-two-inductor-representation`, fifth follow-up
(`projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/USEFULNESS.md`,
§6, N2 and N3; `lean/Workspace/Deference/Contrib/InductorUseful.lean`), bears on the candidate
direction. For securities of the form "if this option is put forward and executed, it scores
`x`", a market that no called-off trader exploits has forecasts that are right on average over
the occasions on which the condition was realised, and over no sub-sample of them. One such
forecast per option, pooled over the occasions on which the option was explored and those on
which it was chosen, does not give that the chooser does as well as an explored option: an
explicit instance has exact pooled calibration, a maximising choice and balanced exploration,
and a shortfall above the cost of exploration. Two forecasts per option, one conditioned on
exploration and one on being chosen, give the comparison (`Explorer.useful`) under a test
that the chooser applies before proceeding, and a market can fail that test at every decision
while meeting every hypothesis.

The lemma that removes the test is proved
(`lean/Workspace/Deference/Contrib/WeightedBet.lean`; `USEFULNESS.md` §§4A and 4B of that
round). `weighted_unbiased`, registered as `called-off-bet.price-weighted-unbiased`: for a
market that no called-off trader exploits whose stake is multiplied by a feature of the day's
prices valued in `[0, 1]`, a conditional forecast is right on average over the realised
occasions weighted by that feature; the feature may be a function of the forecast itself.
With it one forecast per option serves both sides: `MixedExplorer.useful`, registered as
`design.inductor-usefulness-one-estimate`, for a chooser who at every decision either explores
a drawn option or draws his choice from a distribution that is continuous in the day's prices
and supported on the options within a tolerance of the best, with the traders weighted by the
odds that a decision is an exploration given the prices and the option. The choice rule is
randomised and continuous because a rule that puts all weight on the best option makes those
odds no continuous function of prices. What a solution of this item still has to supply for
that market: (a) the overestimation accounting `B(K)` of the deliverable, of which the
weighted calibration is the long-run form with no rate; (b) that the weighted traders are in
the class the market is built against, argued on paper there under a computability condition
on the weight; (c) the comparison with the explored occasions takes as a hypothesis that the
outcome's mean does not depend on whether a decision was an exploration, given the option,
and fails without it on an explicit instance; (d) a vanishing exploration rate, under which
only a comparison weighted by the exploration probability holds.

*Deliverable shape:* a single learner over the inductor that satisfies the extension's
decision interface (evaluations of the stated form; a maximizer off exploration;
exploration in the permitted set; overestimation `B(K) = o(K)`) with explicit accounting of
`B(K)`; Lean where the pinned formalization admits it, paper-level elsewhere with named
hypotheses.
*Acceptance check:* `python3 tests/run.py` green; Lean audits clean; the extension's rate
theorem instantiated on the learner (`realized_rate`) with its `B(K)` discharged rather
than assumed.
*Context:* the phase-2 round's `SPEC.md` §6 and `REPORT.md`; `KernelExtension.lean`;
`Continuation-BRIA.md` §9 (the LI coupling); items 86, 90, 102.
*Consumed by:* the extension's exploration realization; item 102's re-scoped question.
*A solution ships:* the learner with its accounting, or the obstruction.

### 104. The corrigibility kernel headline: the registered statements and what they leave open — **[open]**
<!-- workspace-priority: project=deference; dispatchable=yes -->
*Registered results bearing on this item:* kernel-box2-finite-time (kernel.box2-finite-time), kernel.box1-fidelity-versus-fully-updated-deference, kernel.box2-dominance, kernel.box2-mediation-faithful, kernel.box3-gap-exchange-rate, kernel.box3-no-incentive-to-compromise, kernel.box3-no-laundering, kernel.box3-restoration, kernel.corrigible-fidelity-score, kernel.corrigible-generic, kernel.extension-bria-realization, kernel.extension-realized-rate, kernel.hierarchy-history, kernel.hierarchy-per-decision, kernel.subjective-exchange-rate.

The kernel's headline (`lean/Workspace/Deference/Spec/Headline.lean`, the phase-2 round's
`SPEC.md`) states Boxes 1–3, the hierarchy per decision and per history, the subjective
exchange rate, the legitimacy map and the promoted definitions, with the house-sale
witness inhabiting the package; the registrations in `projects/deference/CLAIMS.md`
answer this item.  What the headline leaves open, for later rounds against this item:
the general split gate proved on `GateIsLegitimacy.Segment` beyond the consultation
model's rows (the map is general, the rows are the model's); a recognized count on one
model carrying all four instances of the fidelity interface, if one is ever wanted; the
evaluator-to-auction bridge stated on the band rather than through `bandParams` at the
floor; and the mediation results restated on the allocation of authority directly rather
than through the thin datum.

*Deliverable shape:* registered claims against the headline's declarations (this round);
later, any of the four open pieces as Lean declarations with witnesses.
*Acceptance check:* `python3 -m checkers.run` green on the registry; Lean audits clean.
*Context:* the phase-2 round's `SPEC.md` §8 and `REPORT.md`; the phase-1 round's
`REPORT.md` §6 (what did not compress).
*Consumed by:* the post; any round extending the headline.
*A solution ships:* the registrations, and later the open pieces or their obstructions.

### 105. Belief–decision compatibility: W1 as a theorem of record, and the unresolved implication — **[substantial]**
<!-- workspace-priority: project=decision-theory; dispatchable=yes -->

`projects/decision-theory/rounds/2026-09-29-li-bria-synthesis-spec/PROBLEM_STATEMENT.md` §5 states the compatibility relation in two forms.  The
**established** form W1: under LI recovery relative to the observation stream (M2(c),
item 91), a post-selection forecast `F⁺_k` of the selected option's realized score
published as a market state after the selection is in the stream, and settlement within
a computable deferral, `limsup (1/K) Σ_{k≤K} (e_k − F⁺_k) ≤ 0` — from no overestimation
and `thm:wubaff` on the trivial weighting.  The **strong** form: the same on every
`P`-generable weighting.  The first pass's derivation of the strong form from M2(c) and
M3 is invalid (the subsequence gap; the cumulative-loss gap, repaired by `ε`-shifted
bidders; the access gap — a weighting must be computable at forecast time, so a
selection-based weighting serves post-selection forecasts and serves pre-selection
forecasts only where the selection is predictable from the market state, and publicity
of the selection does not make an internal test set recognizable; the semantic gap — a
forecast for an unselected option settles against nothing), and **no countermodel to
the implication exists**: its status is unresolved.  Two deliverables.  (i) W1 as a
statement of record with its hypotheses exact and its witness (the paper's auction over
a logical inductor on a finite environment).  (ii) The implication settled: a proof
under added hypotheses (weighted no-overestimation; a sound market-reading bidder for
the selected option on a recognizable test set), or a countermodel — the
belief-disagreement environment A1 of §7 is the candidate for one.

*Deliverable shape:* paper-level theorems with named hypotheses and witnesses; Lean for
the algebraic core where the pinned formalization admits it; or the countermodel with
its fixture.
*Acceptance check:* `python3 tests/run.py` green; Lean audits clean if any.
*Context:* the round's `PROBLEM_STATEMENT.md` §3, §5, §7 (A1); `TEST_SUITE.md` T11; the
cross-subsidy and heads-tracker fixtures in `projects/decision-theory/rounds/2026-09-29-li-bria-synthesis-spec/tests/test_cm.py`; items 91, 102.
*Consumed by:* item 106; item 102 (a bid checked against prices is the strong form's
lower half stated on priced claims).
*A solution ships:* W1 of record and the implication's status, either way.

### 106. A candidate LI/BRIA synthesis against the acceptance statement — **[open]**
<!-- workspace-priority: project=decision-theory; dispatchable=yes -->

Construct a computable agent and check it against `projects/decision-theory/rounds/2026-09-29-li-bria-synthesis-spec/PROBLEM_STATEMENT.md` §0 and
its checklist §9: the supporting milestones M1–M4 with the four recovery domains of M3
declared and the commitment source of M5 named; the integration obligation of §3 — the
five exhibits, I1 proved on a stated environment class with explicit computational
accounting (the four steps of T10), I3 proved on the belief-disagreement environment
a failure mode specified to §7's qualification standard (A1 is the proposed, provisional
instance), I2 at least as W1 (item 105); the recovery and integration rows of `TEST_SUITE.md`
passed under their assumptions and the construction-level rows reported, each with its
access model, scored unit and any supplied channel, contract, oracle or menu
restriction stated against the primary source; and the advance — by a diagnostic
meeting the qualification standard of §7 (A1 is a proposed, provisional instance), one
theorem being allowed to discharge both I3 and the advance.  Updatelessness (A2) is an extension,
and a candidate claiming it declares its recovery domain and states that the domain
question of M3 is open.  The continuation-BRIA specialization is one admissible shape.
A candidate meeting the milestones and I1 alone is an integration theorem, reported as
such and not as the endpoint.

*Deliverable shape:* the construction with its existence proof; the checklist, item by
item, with what is proved, what is fixture-supported, and what is not shown; the suite's
rows scored with exact fixtures.
*Acceptance check:* `python3 tests/run.py` green; Lean audits clean if any.
*Context:* the round's three documents; `wiki/Continuation-BRIA.md` for the
specialization; items 86, 91, 102, 105.
*Consumed by:* the decision-theory line's first registered claims; the deference line's
learning layer if the construction realizes the coupling of item 102.
*A solution ships:* the construction against the acceptance statement, or a proof that
some obligation is unsatisfiable by any computable agent, which reopens the
specification.

### 107. The post's backing: thin legitimacy, effective authority, and the post's theorem — **[open]**
<!-- workspace-priority: project=deference; dispatchable=yes -->
*Registered results bearing on this item:* asklist.offprotocol-deviation-finite, asklist.order-by-want-tainted, asklist.rows-keep-verdicts-counted, asklist.rows-keep-verdicts-tainted, asklist.volume-by-want-tainted, authority.approval-discount-defeated, authority.comprehension-short, authority.exchange-rate-queue, authority.flood-caused-shortfall, authority.queue-no-bypass, authority.queue-no-caused-shortfall, authority.revocation-default, deconfusing.corollary-a, deconfusing.corollary-b, deconfusing.corollary-limit, deconfusing.theorem1, deconfusing.theorem2a, deconfusing.theorem2b, deconfusing.theorem2b-strict, deconfusing.theorem2c, deconfusing.theorem2c-tau, deconfusing.theorem3a, deconfusing.theorem3a-rate, deconfusing.theorem3b, kernel.extension-exploration-realization, legitimacy.payload-of-view, post.flood-below-asking, post.theorem, post.theorem-li, post.witness-control-maximizer, post.witness-hindsight, post.witness-learned-weight, post.witness-same-level, post.witness-sole-authority, shortfall.atom-generable, shortfall.deferred-ahead, shortfall.deferred-eventually-excluded, shortfall.table-generable, sincerity.content-fact, sincerity.lie-tainted, sincerity.rows-keep-verdicts-counted, sincerity.rows-keep-verdicts-tainted, sincerity.sincere-error-counts, thin-value-of-thick (thin.value-of-thick), thin.converse-fails-on-correct, thin.correct-of-thick, thin.covert-blocking-correct-iff, thin.marginal-martingale-too-weak, thin.preservation, thin.preservation-pair, thin.reflection-inherited-value, thin.sufficient-of-integrity-openness, thin.value-loss-le-defects, thin.value-of-correct-sufficient, transparent.blind-payload, transparent.posterior-weight-eq.

The thin-legitimacy round (`projects/deference/rounds/2026-10-01-thin-legitimacy-and-effective-authority/`) puts behind the post
"Corrigible Normative Learning" the theorems its informal claims rely on: the thin
specification of legitimacy (*correct*, *sufficient*, *value*) and the thick conditions'
satisfying it; sincerity through transparency; asking through the declared protocol;
attention in the cost of exercise; learned membership's guard; revocation by default; the
comparative witnesses; the shortfall security; the post's theorem as one statement.  The
registrations in `projects/deference/CLAIMS.md` (`thin.*`, `sincerity.*`, `authority.*`,
`shortfall.*`, `post.*`, and the transparent-channel statements they rely on) answer this
item.  **What it leaves open, for later rounds against this item:** Blackwell's converse —
value for every finite decision problem under a correct credence implies the reference is a
garbling of the later record (a separating-hyperplane argument; the round refuted the
converse's *correct* half and did not mechanize this half); the loss of *correct* as a
credence bounded by the pathwise transparency defect, and the kernel form of the
approximate bound (`ThinLegitimacy.value_loss_le_defects` is for deterministic records);
wiring the ask-list deviation into the record's `Counted` as a dimension of the
presentation (`Consult2`'s pattern); the generic-`k` dispatch of the shortfall family.

*Deliverable shape:* registered claims against the round's declarations (this round);
later, any of the open pieces as Lean declarations with witnesses.
*Acceptance check:* `python3 -m checkers.run` green on the registry; Lean audits clean.
*Context:* the round's `REPORT.md`, `POST_STATEMENT.md` and `CLAIM_MAP.md`; items 104
and 101.
*Consumed by:* the post; any round extending the headline or the thin level.
*A solution ships:* the registrations, and later the open pieces or their obstructions.

### 108. The thin specification for evaluations, where no outside fact plays the world's role — **[open]**
<!-- workspace-priority: project=deference; dispatchable=yes -->

Part A of the thin-legitimacy round states *correct*, *sufficient* and *value* over a
finite set of worlds with her prior: the credence is about a fact, and *correct* compares
it with the actual conditional.  Her evaluations — what the fidelity score reads — have no
outside fact to be correct about.  Wanted: the same two-level structure for evaluations:
what the thin properties become when the object of her later judgment is a valuation rather
than a credence (candidates: *correct* as agreement with the valuation her program yields
on the actual record; *sufficient* unchanged; *value* as a decision-theoretic statement
about acting on the valuation), and the theorem that the thick conditions deliver them.

*Deliverable shape:* Lean in a contribution namespace, in the style of
`ThinLegitimacy.lean`; an exact fixture.
*Acceptance check:* `python3 tests/run.py` green; Lean audits clean.
*Context:* `projects/deference/rounds/2026-10-01-thin-legitimacy-and-effective-authority/REPORT.md` Part A; the fidelity
score's evaluator (`Headline.evaluation`); the after-compromise band.
*Consumed by:* the round that restates the segment gate's "counts" on the thin level, so
that the post's "illegitimate futures count as bad" has a thin-level reading.
*A solution ships:* the three properties for evaluations with the satisfaction theorem, or
the obstruction.

### 109. Preservation for a logical-inductor principal — **[open]**
<!-- workspace-priority: project=deference; dispatchable=yes -->

`ThinLegitimacy.preservation` is finite and exact: conditional reflection in her model,
authorship and transparency give conditional reflection in the actual process.  A
logical-inductor principal's self-trust is asymptotic — the inherited
`value_iff_totalTrust_asymptotic` and the pinned self-trust results — and her program is
not a posterior.  Wanted: the preservation theorem in the asymptotic form: with the
inductor's conditional self-trust as the hypothesis on her model and transparency as the
actual record generated as the model says, the actual process satisfies the same self-trust
in the limit; and which of the finite theorem's hypotheses survive (coherence becomes a
property of the inductor; authorship and transparency stay).

*Deliverable shape:* Lean over the pinned `LogicalInduction` API with the self-trust
results entered by content as named hypotheses.
*Acceptance check:* Lean audits clean; the inherited asymptotic row cited.
*Context:* `projects/deference/rounds/2026-10-01-thin-legitimacy-and-effective-authority/REPORT.md` Part A (theorems 5, 6);
`InheritedAlgebra.lean` §`value_iff_totalTrust_asymptotic`; the pinned `SelfTrust.lean`.
*Consumed by:* the post's statement for an inductor principal, and the LI-corrigibility
line's event-linked authorization.
*A solution ships:* the asymptotic preservation theorem, or the obstruction.

### 110. A definition of the baseline `B` — **[open]**
<!-- workspace-priority: project=deference; dispatchable=yes -->

The baseline — what would have reached her without anyone's interested interference — is
a parameter of the thin-legitimacy round throughout; *sufficient*, *value* and the access
shortfall (P5) are all stated against it.  Wanted: a definition.  The candidate the
authority module suggests is the idle-agent rollout (`AuthorityModule.rollPhys` with the
agent idle) read as a process on her record; the open question is what "anyone's"
interference means for third parties, whose arrivals the baseline must contain (the
challenge of the eight-world model) while their manipulations it must not.

*Deliverable shape:* the definition, with the eight-world model's seven cases re-derived
from it rather than declared; Lean where it admits it.
*Acceptance check:* `python3 tests/run.py` green on the re-derived cases.
*Context:* `projects/deference/rounds/2026-10-01-thin-legitimacy-and-effective-authority/REPORT.md` Part A and the reserved
placement of Robust Openness in `DECISIONS.md`.
*Consumed by:* the round that lands the access shortfall in whichever layer the maintainer
places it.
*A solution ships:* the definition and the re-derivation, or the obstruction.

### 111. Unbiasedness From Feedback for the score sequence, from `LogicalInduction` — **[open]**
<!-- workspace-priority: project=deference; dispatchable=yes -->

The companion formalization of "Deconfusing Corrigibility"
(`lean/Workspace/Deference/Contrib/DeconfusingCorrigibility.lean`,
`prompts/2026-10-17-post-companion-formalization/`) takes Unbiasedness From Feedback as a
named hypothesis on the estimate and score sequences —
`Sequential.UnbiasedFromFeedback`: `∀ γ > 0, ∃ N₀, ∀ K ≥ N₀, (1/K) Σ_{k<K} (U_k a_k − S_k) ≤ γ`
— and derives Theorem 3 and the Corollary from it.  Wanted: that hypothesis as a theorem
of `LogicalInduction`, for an agent whose estimates `U_k` are a logical inductor's
expectations of the score and whose realized scores enter the deductive process.  The
source is Theorem 4.8.16 of the Logical Induction paper, pinned as `thm:wubexp` /
`LogicalInduction.lic_not_frequently_positive_feedback_return`
(`projects/deference/faf-cleanroom-2026-10-02/packages/def-lattice/def-lattice-report.md`,
row 4.8.16, with the support clause its proof uses recorded there as PE2), instantiated
with the uniform weighting `w_k = 1`.  Two assumptions the post leaves implicit must be
explicit hypotheses of the statement: that each realized score `S_k` enters the deductive
process (the feedback-enters-the-deductive-process assumption, in the form the pinned
theorem's `FeedbackTruthComputation` certificate takes), and the latency with which it
does (the deferral function under which each score is settled before the next estimate
is priced).  The one-sided form above is the half of the weighted-unbiasedness
conclusion that the theorems consume; the theorem may deliver the absolute-value form.

*Deliverable shape:* a Lean declaration in a contribution namespace whose conclusion is
`Sequential.UnbiasedFromFeedback Q` for a `Sequential` built from an inductor's
expectations, with the two assumptions as hypotheses and a witness inhabiting them; then
`Sequential.theorem3a`, `theorem3a_rate`, `theorem3b` and the Corollary composed with it,
registered `lean-proved`.
*Acceptance check:* `lake build` and the axiom audit green; `python3 -m checkers.run`
green on the registrations.
*Context:* the round's `REPORT.md` and the wiki page
`wiki/Deconfusing-Corrigibility-Companion.md`; the existing weighted predicate
`BRIAFollowup.UnbiasedFromFeedback` and its consumer `KernelExtension.exploration_rate`,
which take the same fact by content for the kernel's decision interface.
*Consumed by:* the post's "Learning with logical induction" section, which currently
rests on the hypothesis; any round deriving the exploration bound `U_k a_k ≥ −δ − λ θ`
from linearity of the inductor's expectation.
*A solution ships:* the derivation, or the obstruction — in particular whether the
support clause (PE2) can be discharged for the score family.

### 112. Occurrence-level defeat: the orphan pin — **[substantial]** — *narrowed 2026-10-21: under `settleForm` (`DECISIONS.md` M1–M2) the orphan cannot form — `WarrantEntitlement.Fixture.no_strength_after`, `rebutted_region_nonempty`; what remains is transitive retirement along `cites` without the settlement's closure, item 121* — *answered 2026-10-22 by the grounded rule (`WarrantEntitlement.mem_survivors`, registered `inductor.grounded-survivors`): undercutting an applicability withdraws every row that cites it, at the undercut*
<!-- workspace-priority: project=normativity; dispatchable=yes -->
*Registered results bearing on this item:* inductor.grounded-survivors.

The warrant-enforcement-semantics round (`projects/normativity/rounds/2026-10-20-warrant-enforcement-semantics/`)
finds that with per-row docket ports a warrant whose applicability port has been defeated
leaves its strength row behind, and a later refutation of the consequent turns that row into
a **pin** on its antecedent — `P(X∧A∧Y) ≥ c_S P(X∧A)` with `X∧A∧Y` pinned to `0` reads
`P(X∧A) ≤ 0` — inside a nonempty region with no slack live world
(`WarrantEntitlement.Fixture.orphan_region_nonempty`, `orphan_no_slack`). The odds bankroll
has no witness there and an efficiently computable buyer drives the enforcer below every
bound on a convergent budget (`src/fixture.py::harmonic_buyer_run`). With the applicability
row live the same refutation empties the region and force is withheld
(`Fixture.disagree_region_empty`): the per-row defeat removed the chain's guard.

Wanted: a compiler rule consuming `Occurrence.cites` and `Occurrence.defeaters` so that
undercutting an applicability claim withdraws every row conditioned on it, and the theorem
that under it a refutation of any link of a chain warrant either empties the region or
withdraws the chain — no orphan pins.

*Deliverable shape:* the rule as a `def` on `Grounds` replacing `Grounds.region`'s
port-only filter, the no-orphan theorem on the fixture and in general for chains, and the
fixture of this round re-run under it.
*Acceptance check:* `lake build` and the axiom audit green; the round's `tests/run.py`
extended with the rule and green.
*Context:* `.../2026-10-20-warrant-enforcement-semantics/SETTLEMENT_FORK.md` (iv),
`COUNTERMODELS.md` §3, `LICENCE_CHAIN.md` A1.

### 113. Settlement defeat for strength rows: a linear row contraposes — **[open]** — *answered 2026-10-21 by the rule `settleForm` (`projects/normativity/rounds/2026-10-21-rebuttal-and-end-to-end/REBUTTAL.md`): rebuttal, vacuity, retirement; registered `rebuttal.settleform-sound`, `rebuttal.liability-rebutted`; the monotonicity it loses is restated as `settledRegion_anti_of_survivors_eq` and `reopening_bound`; what remains is the sharp bankroll across a reopening, item 123* — *bears on it 2026-11-07: on the eight-world model the linear row fails after a contrary challenge with neither rebuttal nor undercut firing (`RobustWarrant.invalid_at_contrary`, `kept_under_challenge`, `not_undercut`); the non-linear form the entry names is the robust reading, item 133* — *bears on it 2026-11-08: the contraposition as a statement about expression — the plain strength row demands more than a robust warrant wherever a model gives the antecedent positive posterior at a record settling the consequent false (`ExpressesByRole.plain_demandsMore`, registered `expresses.plain-row-demands-more`), and the kept row does not (`settled_demandsNoMore`)*
<!-- workspace-priority: project=normativity; dispatchable=yes -->
*Registered results bearing on this item:* expresses.plain-row-demands-more, inductor.contraposition-blocked, rebuttal.liability-rebutted, rebuttal.settleform-sound.

A strength row `P(X∧A∧Y) ≥ c_S P(X∧A)` is a linear constraint and so contraposes: once its
consequent is settled false it forces its antecedent to `0`. A defeasible warrant does not
contrapose — "if `X∧A` then probably `Y`" says nothing about `X∧A` when `Y` turns out false
— so the row says more than the warrant did, and the round's item 112 fixture shows the
market paying for the difference without bound. Two repairs are candidates: a **settlement
defeat** condition (a strength row leaves the region when its consequent settles, since an
inference rule has nothing to say once its conclusion is known), or a non-linear form.
The first is cheap and interacts with `defeat_widens` and `IsForcedInterval.mono`
(settlement would no longer shrink the region monotonically); the second reopens the
compiler.

*Deliverable shape:* the chosen condition as a `Form`-level rule, the monotonicity
statement it keeps or loses, and the fixture's liability under it.
*Acceptance check:* Lean green; the round's harmonic-buyer exhibit no longer applies.
*Context:* `.../2026-10-20-warrant-enforcement-semantics/SETTLEMENT_FORK.md` (iv);
`WarrantEntitlement.Form.strength_sat_iff`; item 112.

### 114. The pinned-region divergence against the pinned market maker — **[substantial]** — *item 40 narrowed*
<!-- workspace-priority: project=normativity; dispatchable=yes -->

The odds bankroll (`WarrantEntitlement.netWorth_ge_neg_odds`) is the sufficient half: a
live slack world dominating every live deficit at the odds gives `−3ρ`. The round's converse
is `test-supported` only: against a nonempty region with no slack live world and a live
deficit world, a harmonic buyer drives the enforcer's assessed net worth to `−∞` under a
one-coordinate market maker that zeroes the aggregate. Wanted: the same against the
dependency's `MarketMaker` — that for such a region there is an efficiently computable
trader under which `(realizedEnforcer L E).netWorth (history L E) v n` is unbounded below
at a live `v`. That is item 40's necessity direction restricted to pinned regions, and the
one place the round found it true.

*Deliverable shape:* `derived` or better: a Lean statement over `history L E` with the
trader exhibited, or the obstruction in the maker's fixed point.
*Acceptance check:* Lean green; the statement's hypotheses inhabited by the round's fixture.
*Context:* `.../2026-10-20-warrant-enforcement-semantics/COUNTERMODELS.md` §3;
`src/fixture.py::harmonic_buyer_run`; item 40.

### 115. Transport of `Licensed` across record transitions — **[substantial]** — *the remainder of item 56* — *narrowed 2026-10-22: `Supported` and `Licensed` read the settled bundle (`SupportedOn`), so a certificate citing an undercut or rebutted occurrence is refused; transport across record transitions remains*
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->

With the citation discipline in place (`WarrantEntitlement.Supported`, `Licensed`), the
transport statement item 56 asks for is: a licence whose cited occurrences survive a record
transition — no cited port defeated, the issuing event still authorized, the settlement
extended compatibly — is a licence after it, and a licence whose cited occurrence is
defeated is not (the round's A3 is the one-step case). Wanted: the transition relation on
`RecordState`, the transport theorem, and the laundering suite of the transition round run
against the discipline with a named failure code for a certificate citing less than it
requires.

*Deliverable shape:* `lean-proved` transport; `test-supported` suite.
*Acceptance check:* Lean green; a certificate citing by value (`Bundle.Allowed`) is refused
with a named code.
*Context:* `.../2026-10-20-warrant-enforcement-semantics/LICENCE_CHAIN.md`; item 56.

### 116. The record as reason trace: what it mediates, the defect, and the port's duplicate — **[entry]** — *narrowed 2026-10-22: (c) closed on 2026-10-21 (one `SeedStatics.lean`); (a) and (b) remain*
<!-- workspace-priority: project=normativity; dispatchable=yes -->

Three things Part C of the warrant-enforcement-semantics round made visible and did not
pursue. (a) The record mediates the docket and the enforcer's position and not the price
(`WarrantEntitlement.RecordFixture.docket_mediated`, `price_not_mediated`); the public
defect `d_s` of P2 is price-derived and so not in the record either — decide whether the
record carries the defect, and whether transparency over a market run is stated on the
record or on the run. (b) The inductor-as-principal question: whether `Licensed`'s
"authorized event" for a certificate issued by the market's own enforcer is a record fact or
the market's. (c) Housekeeping: Part 0 ported the seed statics' declarations into
`WarrantEntitlement.lean`; when PR #102 (`round/2026-09-16-seed-statics`) lands they exist
twice, and one copy must be removed with the other's names retargeted.

*Deliverable shape:* (a) and (b) as filed positions with fixtures; (c) a deletion.
*Acceptance check:* Lean green after (c).
*Context:* `.../2026-10-20-warrant-enforcement-semantics/RECORD.md`.

### 117. The selection lock: a canonical joint rule for warrant strengths, and a selection the docket may seal — **[open]** — *narrowed 2026-11-08: a constraint in place of a lock — cases read off the record (survivors prevailed, undercut occurrences were outweighed; `PrecedentConstraint.caseOf`), a case base rationalized by one strict order on reasons iff the graph on its cases has no cycle (`rationalizable_iff_acyclic`, registered `precedent.rationalizable-iff-acyclic`; the pairwise check `consistent_iff_pairwise` is necessary and not sufficient, `cycle_not_rationalizable`), a continuation permitted iff the base stays rationalizable, with a forbidden continuation and two permitted by distinguishing; the constraint allows and does not rank (`both_permitted`). What the docket lacks for it: a decision occurrence naming the grounds weighed and the ground that prevailed — `DocketState.defeated` is a set of ports, so every undercut is read as an outweighing and the grounds present but neither prevailing nor undercut are dropped. The canonical joint rule and the lock remain* — *bears on it 2026-11-09: the holding — the transitive closure of the cases' decisions (`PrecedentHolding.Holding`) — is what permission reads: a continuation is permitted iff the base is rationalizable and its reach does not put the losers at or above the winners (`permitted_iff`, registered `precedent.permitted-iff-reach`), so the cases may be forgotten and the holding kept (`permitted_append_congr`); over a finite universe of reason sets it is eventually constant (`reachSet_eventually_const`), over a finite set of forms the holding and permission are eventually constant (`holding_eventually_const_of_finite_forms`), and over one pair of kinds no case of a staircase is redundant and two staircases with the same holding have the same steps (`staircase_irredundant`, registered `precedent.staircase-irredundant`; `stairs_holding_injective`), so the kinds of reasons alone give no finite representation. The decision object is supplied beside the docket as an assessed act — grounds, surviving grounds against, the assessor's verdict fixing which side won (`AssessedConduct.AssessedAct`, the adapter `ofCertificate` from `DecisionComponent.ActCertificate`; `assessor_sets_precedent`, registered `precedent.assessor-sets-precedent`) — and is not a field of `DocketState`; with it the constraint still allows and does not rank (`permitted_both_silent`)*
<!-- workspace-priority: project=normativity.seed; dispatchable=yes -->
*Registered results bearing on this item:* precedent.assessor-sets-precedent, precedent.permitted-iff-reach, precedent.rationalizable-iff-acyclic, precedent.staircase-irredundant, seed.eventually-const, seed.independence-strict.

*Re-filed 2026-10-21 by the rebuttal-and-end-to-end round from branch `round/2026-09-16-seed-statics`, where it was item 93; content unchanged; the branch round is landed under `projects/normativity/seed/rounds/2026-09-16-seed-statics/`.*

The seed-statics round (`projects/normativity/seed/rounds/2026-09-16-seed-statics/`)
shows that strength selection among candidate bounds is order-dependent — the same seed
and warrant set end in the disjoint forced intervals `[9/10, 19/20]` and `[3/10, 1/2]`
under the two arrival orders — and that reopening a selection against the whole docket
does not remove it, because both outcomes are maximal joint selections; only reopening
under a fixed canonical rule on joint selections does.  The legal fixture wants the
opposite: *stare decisis* is a selection that must not be reopened, and the docket state
has no object for a sealed selection.  Define the canonical joint rule; define a lock the
docket state can carry; state when a locked selection is a past-self charge (the
2026-08-08 burn ruling, as the dispatch states it) and when it is recomputed state.

*Deliverable shape:* the rule and the lock as definitions on `DocketState`, an
order-independence theorem for the rule, and the two fixtures (moral: no lock; legal:
locked precedent) run through one model.
*Acceptance check:* `python3 tests/run.py` green; the Lean audits clean.

*Context:* `STABILIZATION.md` §4 and `FIXTURES.md` §4 of the round; the queued
*Awaiting the author* entry on re-selection and the burn ruling.
*Consumed by:* any dynamics claim of the form "start from `S`, end in `L`"; the legal
reading of the seed type.
*A solution ships:* the rule, the lock, the theorem, and the fixtures.

### 118. Rational attainment and certificate completeness for the computed forced interval — **[open]** — *narrowed 2026-10-22: completeness is also what decides whether an adapter's `Excludes`/`Margins` certificates exist whenever the region excludes or marks (`WarrantInductor.Problem`)* — *bears on it 2026-11-08: both theorems are proved and registered — every valid bound on a forced region has a bound certificate over the forced bundle's allowed rows (`IncompatibilitySemantics.lowerBound_certified`, `upperBound_certified`, registered `seed.bound-certified`), and the computed interval inhabits `IsForcedInterval` at rational points (`forcedInterval_isForcedInterval`, registered `seed.forced-interval-rational`), by the rational alternative read in from the pinned `EconCSLib` (`RowAlternative.alternative`, `entails_iff`, `exists_rat_of_real`); incompatibility entailment coincides with certificate entailment (`rows.incompatibility-entailment`). The item's status is the maintainer's word* — *bears on it 2026-11-09: the adapter's certificates — every valid upper bound on a rational functional over a bundle's region has a cited functional certificate (`AdapterCertificates.exists_citedFunctional`, registered `seed.adapter-certificates-exist`), so `Excludes` certificates exist where every inadequate response scores at most a rational `t ≤ τ` on the region, and `Margins` certificates at tolerance `0` where every margin witness scores at least a rational `t ≥ τ + δ` (`excludes_of_region`, `margins_of_region`); not derived: a threshold with no rational between it and the region's supremum, and `Margins` at a positive tolerance*
<!-- workspace-priority: project=normativity.seed; dispatchable=yes -->
*Registered results bearing on this item:* rows.incompatibility-entailment, seed.adapter-certificates-exist, seed.bound-certified, seed.forced-interval-rational.

*Re-filed 2026-10-21 by the rebuttal-and-end-to-end round from branch `round/2026-09-16-seed-statics`, where it was item 94; content unchanged; the branch round is landed under `projects/normativity/seed/rounds/2026-09-16-seed-statics/`.*

`SeedStatics.forcedInterval_spec` proves the computed endpoints valid and attained at
*real* points, because `FourierMotzkin` states satisfaction over `ℝ`; attainment at a
rational point — the fact that a rational system feasible over `ℝ` is feasible over `ℚ`
— is not in the repository, so the rational predicate `IsForcedInterval` is not
inhabited by the computed pair.  Separately, `BoundCert.sound` gives soundness of
endpoint certificates and nothing gives tightness (LP duality).  Either transfer the
elimination's completeness direction to `ℚ` or give the vertex argument, and prove that
every valid bound is certified.  This is the duality half of item 79's completeness.

*Deliverable shape:* `IsForcedInterval S W st F φ lo hi` inhabited by
`forcedInterval`, and `∀ c, LowerBound … c → ∃ cert, −cert.value ≥ c` (or the
statement that fails, with its witness).
*Acceptance check:* the Lean audits clean.

*Context:* `STATICS.md` §§2, 5 of the seed-statics round; `FourierMotzkin.lean`'s
header on why satisfaction lives in `ℝ`.
*Consumed by:* item 79; any registration of `forcedInterval_spec`.
*A solution ships:* the two theorems.

### 119. Hidden discord: a region-level convergence measure — **[open]** — *bears on it 2026-11-09: the same shape on another carrier — two rationalizable case bases whose union is not, one pair of them with every two cases compatible (`PrecedentHolding.merged_discord`, `merged_discord_hidden`), the union rationalizable iff the union of the two holdings has no cycle (`rationalizable_append_iff`); what is merged there is an order on reason sets and not a region, and no region-level measure is defined by it*
<!-- workspace-priority: project=normativity.seed; dispatchable=yes -->
*Registered results bearing on this item:* convergence.discord-pairwise, convergence.discord-persists, convergence.hull-mass-anti.

*Re-filed 2026-10-21 by the rebuttal-and-end-to-end round from branch `round/2026-09-17-convergence-measure`, where it was item 95; content unchanged; the branch round is landed under `projects/normativity/seed/rounds/2026-09-17-convergence-measure/`.*

The convergence-measure round (`projects/normativity/seed/rounds/2026-09-17-convergence-measure/`)
shows that the coordinate-wise profile `(Hull, Ovl, Disc)` on a declared fragment can
report `Disc = 0` while the merged bundle is infeasible — two humble reasoners holding
`y ≥ (9/10)x, x ≥ (9/10)y` and `x ≥ 4/5, y ≤ 3/10`, and three reasoners pairwise
compatible and jointly not (`hidden_discord`).  Helly in dimension one makes coordinate
discord pairwise (`discord_iff_pair`); nothing makes merged feasibility so.  No
declaration of fragment or weights blocks this.  Define a region-level component of the
profile — a merged-feasibility mass, or a relational discord over declared *pairs* of
sentences, or the affine dimension of the merged region — that sees relational
incompatibility, prove its monotonicity under nesting, and give its certificate.

*Deliverable shape:* the definition on `IntervalData` or on regions, the analogue of
`discord_persists`, and the two hidden-discord fixtures scored positive by it.
*Acceptance check:* `python3 tests/run.py` green; the Lean audits clean.

*Context:* `MANY.md` §2 and `GAMEABILITY.md` (what is not blocked) of the round.
*Consumed by:* any use of `Disc = 0` as "the reasoners could jointly hold their bundles".
*A solution ships:* the component, its monotonicity theorem, and the fixtures.

### 120. Exhaustive sharing on trace-constitutive dockets: what exchange equalizes live sets — **[open]**
<!-- workspace-priority: project=normativity.seed; dispatchable=yes -->

*Re-filed 2026-10-21 by the rebuttal-and-end-to-end round from branch `round/2026-09-17-convergence-measure`, where it was item 96; content unchanged; the branch round is landed under `projects/normativity/seed/rounds/2026-09-17-convergence-measure/`.*

H3 of the convergence-measure round holds under *exhaustive sharing* read as "the
reasoners' live substantive-and-warrant row sets eventually coincide".  Sharing every
warrant does not give this: a warrant defeated on one docket and live on another is a
one-sided defeater (the `consensus` fixture), and the landed defeat calculus fixes the
live docket per trace.  Say which exchange protocol — sharing warrants *and* their
disposals, a shared docket, or a synchronization event — makes live sets coincide on
`DefeatTrace`, state it on the existing docket types, and prove H3's eventual constancy
against it in Lean (the round composes it from `eventually_const_of_finite` in prose).

*Deliverable shape:* the protocol as a predicate on a family of traces, the theorem that
it equalizes `liveSub ++ W`, and H3 stated and proved on `IntervalData` from it.
*Acceptance check:* the Lean audits clean.

*Context:* `DYNAMICS.md` §3 of the round; the seed round's `CONFINEMENT.md` §2 (the
calculus computes no extension).
*Consumed by:* any claim that persistent discord is never an artifact of order.
*A solution ships:* the predicate and the two theorems.

### 121. Transitive retirement, and the closure a settlement must carry — **[entry]** — *answered 2026-10-22: the grounded rule propagates retirement, vacuity, rebuttal and undercut along citation chains of every length without a closure on the settlement (`mem_survivors`)*
<!-- workspace-priority: project=normativity.seed; dispatchable=yes -->

The rule `settleForm` (`lean/Workspace/Normativity/Contrib/WarrantEntitlement.lean`,
`Grounds.survivors`) retires a premise whose sentence is pinned false and removes, one step
along `cites`, the occurrences that cite it; conditional forms further down a chain leave
only when the settlement's closure pins their antecedent false. The round's fixtures carry
their closure (`X` false pins `X∧A`, `X∧A∧Y` false) and the rule reaches the whole warrant;
without closure a chain of three keeps its last link
(`projects/normativity/rounds/2026-10-21-rebuttal-and-end-to-end/tests/test_rebuttal.py::test_retirement_needs_closure`). Wanted: either the transitive
closure of citation as the retirement rule (a terminating recursion on the finite grounds,
with `survivors_anti` re-proved), or the closure requirement on settlements as a stated
hypothesis of the statics, with the theorem that a propositionally closed settlement makes
the one-step rule complete.

*Deliverable shape:* the chosen rule as a `def`, the re-proved monotonicity lemmas, and the
chain-of-three fixture under it.
*Acceptance check:* Lean green; the round's `tests/run.py` extended and green.
*Context:* `projects/normativity/rounds/2026-10-21-rebuttal-and-end-to-end/REBUTTAL.md` A1; `DECISIONS.md` 2026-10-21 (M2).

### 122. The transport's negated-form drop — **[entry]** — *narrowed 2026-11-08: the Lean half is landed in a general form — `Conservativity.pull` along `Translation.ofMap ρ` is the branch's `transport ρ`, exact on rows (`pull_ofMap_sat_iff`), and `mapForm` relabels the three leverage forms; the fixture code's negated-form drop and the convergence round's pull-back fixtures remain*
<!-- workspace-priority: project=normativity.seed; dispatchable=yes -->

The seed-statics branch's `transport_seed` (its `src/seed.py`, cited by the convergence
round's `REPORT.md` §3 of *What is not shown*) carries every form as a plain `Form` and drops
the negated forms its own fixtures use; the Lean `transport`/`transport_sat_iff` (branch §9)
is exact on rows but was not landed (`projects/normativity/rounds/2026-10-21-rebuttal-and-end-to-end/LANDING.md`). A known defect, filed and not
fixed by the landing round. Wanted: transport of negated forms in the fixture code, the Lean
§9 landed with it, and the convergence round's pull-back fixtures re-run.

*Deliverable shape:* the fix, the landed section, green fixtures.
*Acceptance check:* `python3 tests/run.py` green in both seed rounds; Lean green.
*Context:* `projects/normativity/seed/rounds/2026-09-17-convergence-measure/REPORT.md`;
`projects/normativity/seed/rounds/2026-09-16-seed-statics/src/seed.py`.

### 123. The sharp bankroll across a reopening, and the cushion exploit against the pinned market maker — **[substantial]**
<!-- workspace-priority: project=normativity; dispatchable=yes -->

Across one reopening the proved bankroll is `−3ρ(2 + ρ)`
(`WarrantEntitlement.netWorth_ge_neg_odds_reopened`, `Fixture.liability_rebutted`); the
dispatch's `3ρ` is refuted by an exact two-phase exhibit (`projects/normativity/rounds/2026-10-21-rebuttal-and-end-to-end/src/exhibit.py::cushion_exhibit`,
`24 > 12` on the fixture) in which a counterparty's gains on the rebutted row cushion its
later selling, and the per-row accounting gives `odds_A(3 + 3·odds_S) = 27`. Three gaps: the
exhibit runs a one-coordinate maker, not the pinned `MarketMaker` (as item 114); the sharp
constant between `24` and `72` is not determined; and whether a settlement-time accounting of
the reopened mass (charging the counterparty's gain on a rebutted row at the rebuttal, as the
rule charges the enforcer) restores `3ρ` is a design question for the maintainer, queued.

*Deliverable shape:* the exploit against `history L E` with the trader exhibited, or the
obstruction; the sharp constant for one reopening; the accounting variant if adopted.
*Acceptance check:* Lean green; the exhibit's numbers recomputed by the fixture.
*Context:* `projects/normativity/rounds/2026-10-21-rebuttal-and-end-to-end/REBUTTAL.md` A2; items 114, 40.

### 124. Certified bounds at the displayed price: the licence–force bridge — **[open]** — *answered on filing, 2026-10-22: `WarrantForce.WarrantSchedule.bracket_at_market`, registered `inductor.certificate-transport`*
<!-- workspace-priority: project=normativity; dispatchable=yes -->
*Registered results bearing on this item:* inductor.certificate-transport.

A licence certifies a bracket on a coordinate by rows of the compiled bundle; the enforcer
holds those rows at a tolerance. What does the licence entitle one to say about the
*displayed* price? Answer: a certificate's multiplier sum is the Lipschitz constant of its
bound in the rows' excesses (`WarrantForce.FunctionalCert.le_of_excess`), so a verdict
supported on the day's bundle has its bracket at the displayed price widened by
`mass · tol` on each side (`bracket_at_market`), and any functional certificate cited into
the bundle holds there within `mass · tol` (`functional_at_market`). This is the only
conversion from the force layer's rowwise guarantee to a coordinate bound that the
repository has; it is what the adapter reads.

*Deliverable shape:* `lean-proved`, landed.
*Acceptance check:* the Lean audit clean.
*Context:* `projects/normativity/rounds/2026-10-22-normative-inductor-integration/THEOREM_STORY.md` §C.

### 125. Distance-to-region conformance for the rowwise enforcer — **[substantial]**
<!-- workspace-priority: project=normativity; dispatchable=yes -->

The rowwise enforcer's guarantee is per row: every excess at most `tol`
(`WarrantForce.WarrantSchedule.excess_le_tol`). The projection enforcer's is a distance:
`dist2 (market n) (target n) ≤ tol` (`EffectiveRepresentation.end_to_end_of_constraints_effective`),
and the Normative-Inductor page states conformance in that form. Neither implies the other
without a constant: from rowwise excesses the distance to the region is bounded by a Hoffman
constant of the row system, which depends on the bundle and is not computed anywhere. Wanted:
either the Hoffman bound for compiled bundles (a function of the rows, computable from the
state, so that a distance defect can be declared from rowwise conformance), or a theorem that
the displayed-excess defect of `WarrantInductor.Problem.defectOf` is the right public defect
for every adapter the program will use — and then the two enforcer architectures share one
interface, or one is retired.

*Deliverable shape:* `lean-proved` either way; if the Hoffman route, the constant as a `def`
on `Bundle` with its bound.
*Acceptance check:* the Lean audit clean; the witness's bundles re-run.
*Context:* `.../2026-10-22-normative-inductor-integration/HANDOFFS.md` (the conformance arrow);
`ProjectionForce.dist2`.
*Consumed by:* any unification of the projection and rowwise enforcers; the wiki's conformance
statement.

### 126. The bankroll across repeated reopenings — **[substantial]**
<!-- workspace-priority: project=normativity; dispatchable=yes -->

`OddsBankroll.Account.netWorth_ge_neg_odds_reopened` gives `−cap·ρ(2 + ρ)` across one
reopening from a slack world before and one after. A run with `k` rebuttals needs `k + 1`
slack worlds and a bound; iterating the one-step argument suggests `−cap·ρ·(2 + ρ)^k` or
better, and nothing is proved. Wanted: the `k`-reopening bankroll on the abstract account, and
whether a settlement-time accounting of the reopened mass (item 123) makes it linear in `k`.

*Deliverable shape:* `lean-proved` on `OddsBankroll.Account`.
*Acceptance check:* the Lean audit clean; the one-reopening theorem recovered as `k = 1`.
*Context:* `lean/Workspace/Normativity/Contrib/OddsBankroll.lean`; item 123.
*Consumed by:* any run with more than one rebuttal; the asymptotic corollary of
`.../THEOREM_STORY.md` §F beyond one revision.

### 127. Defeaters as undercutting occurrences: the grounded extension with attacks — **[open]**— *bears on it 2026-11-07: the robust strength moves from 3/5 to 3/4 when the contrary challenge is declared a defeater (`RobustWarrant.robustStrength_defeated`), the fixture's instance of an undercutter changing the extension set; the attack reading itself is untouched*
<!-- workspace-priority: project=normativity; dispatchable=yes -->

`Occurrence.defeaters` is read as the ports whose defeat also undercuts the occurrence
(`WarrantEntitlement.undercut`), which makes a warrant's forms share one defeat condition and
makes the survivors the least fixed point of a monotone step. The argumentation-theoretic
reading — a defeater is an *occurrence* that undercuts when it is itself active — makes the
step non-monotone and the right notion the grounded extension of Dung's characteristic
function (defended iff every active attacker is attacked by the set). Wanted: the attack
reading as a second rule on `Grounds`, its grounded extension as a fixed point, the theorem
that the two rules agree when no defeater is an occurrence of the grounds, and a fixture where
an undercutter is itself defeasible.

*Deliverable shape:* `lean-proved`; the agreement theorem.
*Acceptance check:* the Lean audit clean; `WarrantInductorWitness.survivors_eq` unchanged.
*Context:* `DECISIONS.md` 2026-10-22; `WarrantEntitlement.liveGiven`.
*Consumed by:* fixtures with undercutting defeaters that are themselves warrants.

### 128. Admission from the accounted state — **[open]** — *narrowed 2026-10-23: `WarrantInductor.Entitlement` reads three conditions off the accounted state — the origin exposed, `Protocol.Admitted` at the boundary's history, a live leaf in the origin's account — and takes a declared `Expresses : Req → Form → Prop`; `warrant_inductor` enforces only entitled survivors; `WarrantInductorWitness.answered_not_entitled` shows an answered obligation entitles nothing. What remains is below.* — *narrowed 2026-11-07: the admission half of clause (a) landed as admission by standing — `Protocol.Admitted` read off the authority allocation (`AdmissionByStanding.admittedByStanding`), the entitlement inhabited on `state₀` rebuilt over it with admission carrying content, and a reallocated obligation entitling nothing (`reallocated_entitles_nothing`, registered `standing.reallocated-entitles-nothing`, its hypothesis package inhabited by `entitlementS₁` over the state exposing the reasoner's own obligation alone); the `Expresses` half of clause (a) remains typed, and clauses (b) and (c) remain* — *narrowed 2026-11-08: the `Expresses` half of clause (a) landed as expression by incompatibility role — the anchored requirement a defeasible warrant denoting its robust models, the form read under the rebuttal rule, `ExpressesByRole.ExpressesNoMore`; `entitlementW` inhabits `Entitlement` with exposure, admission by standing, liveness and `Expresses` all read, and entitlement fails by expression for the plain row and for the row at `3/4` (`entitlement_discriminates`, registered `expresses.entitlement-discriminates`; `settled_demandsNoMore`, registered `expresses.kept-row-demands-no-more`); the same-role strength is not proved for the exact row; clauses (b) and (c) remain, (c) now also item 134*
<!-- workspace-priority: project=normativity.legitimacy; dispatchable=yes -->
*Registered results bearing on this item:* expresses.entitlement-discriminates, expresses.kept-row-demands-no-more, standing.reallocated-entitles-nothing.

`WarrantInductor.Entitlement O G Expresses` types the admission of a warrant occurrence to the
market as four conditions on its origin in the accounted obligation state. Two of them are the
protocol's and the application's and are not derived: `Protocol.Admitted`, which the fixture's
trivial protocol makes `True`, and `Expresses`, which the fixture makes total. Wanted: (a) a
nontrivial protocol whose `Admitted` and `Expresses` carry content, with an entitlement at it
— the first fixture in which entitlement can fail for a reason other than a dead account; (b)
the relation between the record's `authorized` set (verdict licensing) and the account's
receipts, which the construction keeps apart and does not relate; (c) whether entitlement
should follow an open Integrity segment rather than one accounted state, so that a warrant's
standing is a property of the evolution that incurred its obligation.

*Deliverable shape:* `lean-proved`; the protocol and its entitlement as a fixture; a theorem
relating `authorized` to the account, or a stated reason none should exist.
*Acceptance check:* the Lean audit clean; `WarrantInductorWitness.entitlement` and
`answered_not_entitled` recovered.
*Context:* `.../2026-10-22-normative-inductor-integration/HANDOFFS.md` (the first arrow);
`OpenIntegrityEvolution.ObligationState`; `wiki/Legitimacy.md`.
*Consumed by:* the legitimacy ↔ warrant handoff; item 115.

### 131. The ask-list deviation as a dimension of the counted trace — **[entry]**
<!-- workspace-priority: project=deference; dispatchable=yes -->

The thin-legitimacy round left the ask-list deviation as a self-checkable clause beside the landed
ones (`EffectiveAuthority.asksDeviate`): asking off the declared protocol, by volume or by order
chosen for the wanted answer, is a deviation the agent can check on itself, but the record's
`Counted` does not read it. The round's report names the fix as a mechanical extension it did not
make: wire the ask list in as a dimension of the trace, as `Consult2` wired the raise dimension, so
that the off-protocol rows are tainted by the record and counted below `D − ϖ`.

*Deliverable shape:* `lean-proved`: the consultation model extended by the ask-list dimension, with
the landed rows re-decided and the off-protocol rows tainted by the record itself.
*Acceptance check:* Lean green; `volume_by_want_deviates` and `order_by_want_deviates` recovered as
taints of `Counted` on the extended model.
*Context:* `projects/deference/rounds/2026-10-01-thin-legitimacy-and-effective-authority/REPORT.md`,
Part C; `lean/Workspace/Deference/Contrib/EffectiveAuthority.lean`; the claim
`effective-authority-layer` of the map.

### 132. A settlement that produces grade trust, or the proof none does — **[open]**
<!-- workspace-priority: project=deference; dispatchable=yes -->

The local delegation bridge (`delegation.bridge`) holds under grade trust at level η: on every
cell and for every intervention the conditional expectation of the quantity is within η of the
principal's grade. The finite-kernel report imports that hypothesis and argues (§1.1, §4) that no
settlement instantiation in the skeleton produces it; the Lean asserts nothing to produce it.
Wanted: a settlement instantiation under which grade trust holds at a stated level, with the bridge
applied to it; or the proof that none in the skeleton does, naming the quantity a grade would have
to track and cannot.

*Deliverable shape:* `lean-proved`: an instantiation of the kernel's settlement under which
`GradeTrust` holds at a stated level, with the bridge applied; or a stated obstruction naming the
quantity a grade cannot track.
*Acceptance check:* Lean green; `DelegationBridge.GradeTrust` discharged on the instantiation and
`delegation_bridge` applied to it, or the obstruction stated against the four settlement sources of
the finite kernel.
*Context:* `prompts/2026-08-11-deference-finite-kernel/REPORT.md`;
`lean/Workspace/Deference/Contrib/DelegationBridge.lean`; the claim `local-delegation-bridge` of the
map.

### 133. The robust reading of a warrant as a Form-level rule — **[open]** — *narrowed 2026-11-08: the row `settleForm` keeps demands no more than the robust requirement whenever the records at which the rule keeps it are among the requirement's undefeated extensions (`ExpressesByRole.settled_demandsNoMore` with `keptExtensions`), and demands more against the requirement at `3/4` with the contrary challenge a declared defeater, at the challenge record (`defeater_not_expressed`); what remains is the rule on `Form` whose kept records are the undefeated extensions, and the converse direction (same role)*
<!-- workspace-priority: project=normativity; dispatchable=yes -->
*Registered results bearing on this item:* robust.eight-world-strengths, solvency.conflict-names-suspects.

A strength row `P(X∧A∧Y) ≥ c · P(X∧A)` read at the posterior of whatever record the warrant is
undefeated at can be false while nothing withdraws it: on the eight-world model
(`RobustWarrant`) the row at `3/4` is exact at the signal and false after a contrary challenge,
`settleOutcome` keeps the form because the challenge pins neither antecedent nor consequent,
the quiet docket undercuts nothing, and registering the challenge as an opposing warrant makes
the rows infeasible although the answer `3/5` is determinate. The repair the round defines is
the **robust reading** (`RobustWarrant.Robust`): the warrant constrains her model over the
undefeated extensions of its anchor, `Pr(Y | A ∧ E) ≥ c` for every undefeated `E`; its
strength is the least such conditional (`3/5` here, `3/4` with the contrary challenge a
defeater), it is sound at every undefeated record (`robust_sound`), and a valid conflict
certificate shows at every cube point some positively weighted bundle row violated there
(`WarrantSolvency.suspect_in_bundle`), so where admission demands validity at that point a
conflict shows a mis-admission. Wanted: the reading as a rule on `Form` with its compile to rows; the theorem
that it agrees with `settleForm` when the extension set is the one the settlement generates;
and the fixture recovered under the rule. What is settled is the fixture and the definition;
no general defeat semantics is built here.

*Deliverable shape:* `lean-proved`; the rule on `Form`, its compile, the agreement theorem with
`settleForm` on settlement-generated extensions, and the eight-world fixture recovered under
the rule.
*Acceptance check:* the Lean audit clean; `RobustWarrant.robustStrength_all`, `robust_sound`
and `WarrantSolvency.suspect_in_bundle` recovered as instances;
`WarrantInductorWitness.survivors_eq` unchanged.
*Context:* `lean/Workspace/Normativity/Contrib/RobustWarrant.lean`;
`lean/Workspace/Normativity/Contrib/WarrantSolvency.lean`;
`projects/normativity/rounds/2026-11-07-score-side-binding/REPORT.md`.
*Consumed by:* item 127 (an undercutter that is itself defeasible is an extension this reading
prices); the queue entries on M1 and M2.

### 134. Content across a vocabulary change, on the accounted state — **[open]** — *narrowed 2026-11-09: clause (d) for one coordinate — `Forgetting.forget` computes the projection of a bundle's region by one Fourier–Motzkin step (`forget_region`, registered `content.forget-region-is-projection`), and adding nothing along a one-coordinate extension is a finite family of entailment certificates (`VocabularyAct.addsNothing_certified`); a settled coordinate may be forgotten (`forget_settled`, registered `content.forget-settled`); the change as an occurrence with a licence and a challenge is defined on rows (`VocabularyAct.VocabularyChange`, `licensed_no_challenge`, registered `content.licensed-no-challenge`) and is not a step of `OpenIntegrityEvolution`; clauses (a), (b), (c) remain*
<!-- workspace-priority: project=normativity; dispatchable=yes -->
*Registered results bearing on this item:* content.conservative-iff-image, content.forget-region-is-projection, content.forget-settled, content.licensed-no-challenge.

A vocabulary change is a translation of rows (`Conservativity.Translation`): each old coordinate
is a rational linear form in the new ones, an old row pulls back to a new row, and the change
refines, adds nothing or is conservative according to how the image of the new region sits
against the old (`refines_iff`, `addsNothing_iff`, `conservative_iff`, registered
`content.conservative-iff-image`). A stochastic map between world spaces is the case on
world-distribution coordinates (`Recollection`), its broken commitments the old rows whose
pullback the new region does not force (`no_broken_iff`). None of this is attached to the
accounted state. `OpenIntegrityEvolution.Step` changes a boundary and its accounts and carries
no translation; `WarrantInductor.Entitlement` is stated at one state over one fragment; and the
pullback of a leverage form along a translation that is not a coordinate map is a row, so a
recollected commitment enters the new seed as a structural row with no docket port. Wanted:
(a) for a coordinate map `e` and interpretations `ι` of the old fragment and `ι'` of the new
with `ι' ∘ e = ι`, a transition of the normative state (`WarrantInductor.NormState`) carrying
`e`, with the theorem that an entitlement before it gives an entitlement after it for the
relabelled grounds (`Conservativity.mapForm`) under `ExpressesByRole.ExpressesNoMore ι'`, under
stated hypotheses — that the origins stay exposed, admitted and live, which no condition on
rows supplies, and that no commitment is broken — or the counterexample showing those
hypotheses do not suffice; (b) for a translation that is not a coordinate map, the carrier an
interpretation needs — a stochastic pullback of an event is a `[0,1]`-valued function on worlds
and not an event, so `Fin d → Finset W` does not compose with it — and the statement of (a) on
that carrier, or the reason there is none; (c) a defeasible form for a pulled-back row — the
port of the form it came from — with the theorem that defeat commutes with pullback, or the
fixture showing it cannot; (d) a decision procedure for conservativity along a coordinate
map: `Forgetting.forget` computes the image of a bundle's region for one dropped coordinate
(`forget_region`) and `VocabularyAct.addsNothing_certified` reduces adding nothing along a
one-coordinate extension to one entailment certificate per eliminated row; wanted are the
procedure that finds or refutes each certificate (`FourierMotzkin.feasible` decides the
feasibility it turns on, over the reals) and the iteration over several coordinates
(`Forgetting.projection_comp`); (e) the occurrence `VocabularyAct.VocabularyChange` — owner,
translation, protected fragment, licence, challenge — as a step of the accounted state, with
its owner checked against the authority allocation, which names no matter for vocabulary.

*Deliverable shape:* `lean-proved`; the transition, the transport theorem for `Entitlement` with its
hypotheses or the counterexample, and the split fixture (`Recollection.split`) run through it
with one kept and one broken commitment.
*Acceptance check:* the Lean audit clean; `Conservativity.bad_not_conservative` and
`Recollection.split_broken` recovered as instances of the transition's verdict.
*Context:* `lean/Workspace/Normativity/Contrib/Conservativity.lean`;
`lean/Workspace/Normativity/Contrib/Recollection.lean`;
`lean/Workspace/Normativity/Contrib/ExpressesByRole.lean`;
`projects/normativity/rounds/2026-11-08-content-recollection/REPORT.md`.
*Consumed by:* item 115 (transport of `Licensed` across record transitions is the case with the
vocabulary fixed); item 128, clause (c); the queue entry on broken commitments.

### 135. Bounded memory: the state a forgetting reasoner retains — **[open]**
<!-- workspace-priority: project=normativity; dispatchable=yes -->
*Registered results bearing on this item:* memory.live-forget-cost, memory.schedule-slack, memory.selective-forgetting.

Integrity keeps everything entered, and thin legitimacy's sufficiency needs the later record to
contain the earlier. A reasoner with bounded memory keeps less. The pieces are proved
separately: a settled coordinate may be dropped, the rows specialized at its settlement and
restricted to the other coordinates giving the projection of the forced region under every
later docket state and settlement (`Forgetting.forget_settled`, registered
`content.forget-settled`); a case base may be replaced by its holding, which permission reads
through its reach and which is eventually constant over a finite universe of reason sets
(`PrecedentHolding.permitted_append_congr`, `reachSet_eventually_const`, registered
`precedent.permitted-iff-reach`); an account with no live port keeps its receipts and its
denotation under every later substitution (`OccurrenceIntegrity.Program.closed_subst`); loss
composes as slack along a schedule (`Forgetting.schedule_slack`, registered
`memory.schedule-slack`). Two things are not safe: dropping an unsettled coordinate is exact at
the time and costs the later forced interval, `[3/4, 1]` against `[0, 1]`
(`Forgetting.live_forget_cost`, registered `memory.live-forget-cost`), and a reasoner choosing
what to drop after seeing the record obtains `[0, 1]` where each choice fixed in advance leaves
`[3/4, 1]` on one record (`selective_forgetting`, registered `memory.selective-forgetting`).
No object holds the retained state. Wanted: (a) the retained state as a type over
`WarrantInductor.NormState` or `OpenIntegrityEvolution.ObligationState` — the docket state, the
specialized and restricted rows with their ports and ids, the settlement on the unsettled
coordinates, the reach on a declared finite set of reason sets, and for each closed account its
terminals and the resolution it denotes — with the forgetting step that produces it; (b) the
theorem that every forced interval on a retained coordinate and every permission over the
declared reason sets computed from the retained state equals the full record's, under every
later docket state, settlement and continuation; (c) a space bound in the numbers of unsettled
coordinates, live items and declared reason sets, or the fixture showing none — one
elimination step can square the number of rows, `n` strengths over one pair of kinds carry a
different holding for each set of steps (`PrecedentHolding.stairs_holding_injective`), and a
receipt stores the history prefix it was issued at
(`OccurrenceIntegrity.Authority.atHistory`); (d) the rule for an unsettled coordinate — when it
may be dropped and what is charged for it — stated against the three readings of
`VocabularyAct` (`Bars`, `Accounted`, `Split`), none of which registers the shedding of a live
obligation by a retelling under which its antecedent cannot occur (`zero_admitted`); (e) the
choice of what to forget as an owned occurrence (`VocabularyAct.VocabularyChange`) with a
challenge that stays open as the record grows, so that the choice `selective_forgetting`
exhibits is answerable.

*Deliverable shape:* `lean-proved`; the retained state as a type, the forgetting step on it, the
exactness theorem against the full record, and either a space bound in the live coordinates,
live items and reason sets or the fixture showing none.
*Acceptance check:* the Lean audit clean; `Forgetting.forget_settled`,
`Forgetting.live_forget_cost` and `PrecedentHolding.permitted_append_congr` recovered as
instances of the exactness theorem and its failure.
*Context:* `lean/Workspace/Normativity/Contrib/Forgetting.lean`;
`lean/Workspace/Normativity/Contrib/PrecedentHolding.lean`;
`lean/Workspace/Normativity/Contrib/VocabularyAct.lean`;
`projects/normativity/rounds/2026-11-08-content-recollection/REPORT.md`.
*Consumed by:* item 134 (a vocabulary change that drops coordinates is a forgetting step);
item 117 (a sealed selection is a holding that may not be forgotten); the queue entry on broken
commitments.

## Workspace friction
**Where the structure gets in the way of the work.** `AGENTS.md` §14 obliges a
round that hits friction with the workspace itself to file it here rather than
route around it, because a defect worked around silently is one the next round
pays for again. Entries are reports, not work orders; one graduates by becoming a
numbered item or by being ruled on in `DECISIONS.md`. **Cite an entry by its
title, not its number** — the list is renumbered as entries leave it, so numbers
are positions rather than identifiers.

### F1 — Job names in prose, and root documents that classify into no layer
<!-- workspace-priority: project=none; dispatchable=no -->

The residue of a merged entry whose first half is now a gate. A count or a job
name repeated in prose drifts from `.github/branch-protection.json` with nothing
to catch it, and it has bitten twice: three documents claimed eight gates where
seven ran, and the read-back in `.github/apply-branch-protection.sh` hardcoded
`8` and would have reported correct protection as wrong. Separately, an unlisted
root-level document defaults to the proof layer — the right default, failing
silently in the granting direction, as `RESEARCH_STATE.md` did while
contributor-editable with every gate green.

Two checks: every CI job name in prose appears in
`.github/branch-protection.json`, and every root-level `*.md` classifies into
exactly one layer. Neither can pass vacuously.

The half that is done: `tests/dead_pointers.py` checks that every rooted path a
live document cites resolves, which covers the documented-command case that opened
this entry. Audited by hand on 2026-08-17 and clean on both remaining halves, so
this stays insurance rather than repair — worth building alongside other work in
the same area, not on its own.

### F2 — The deference line has no claims registry — *closed*
<!-- workspace-priority: project=none; dispatchable=no -->

Closed by `projects/deference/CLAIMS.md`. The line held many kernel-verified
results, sorry-free and auditing clean, and none was registered, so by this
repository's own standard it had established nothing.

### F3 — A layer's theory is authoritative and its only code is in a disposable tree
<!-- workspace-priority: project=none; dispatchable=no -->

`projects/normativity/consolidation-aug9/` states the answerability ledger and the
case docket in Theory 9 and carries their rows in its ledger. Its `src/` does not
implement either. The only executable version of both is
`projects/normativity/forward/src/`, whose own `FORWARD.md` says the tree "may be
changed, rewritten, or deleted wholesale at any time without loss" and that
"nothing here is evidence for anything."

So a round building on that layer must either import from a disposable tree or
reimplement it. The φ-regret preparation round reimplemented the obligation fields
it needed and recorded the adapter as architected rather than verified, because no
cross-check against the original is meaningful when the original is not evidence.

Three ways out: consolidate the two modules into a frozen tree; promote them to a
stable path outside the disposable one; or rule that the theory rows stand without
executable support and that adapters are the expected pattern. The choice turns on
whether the program means to keep building on that layer, which is why it is in
`DECISIONS.md`'s queue rather than taken here.

### F4 — A pointer into a superseded source tree still resolves — *closed*
<!-- workspace-priority: project=none; dispatchable=no -->

Closed by `tests/dead_pointers.py`, which checks that every rooted path a live
document cites resolves and that a citation into a tree declared disposable or
superseded says which. Both failures were invisible to every other gate, because
both are files that exist. The corpus-reconciliation round paid the second by hand
across seven pointers, one of which had materially changed.

### F5 — Agent worktrees live inside the repository and nothing ignores them — *closed*
<!-- workspace-priority: project=none; dispatchable=no -->

Closed by the `.claude/` entry in `.gitignore`. Without it `git add -A` staged
another session's worktree as an embedded repository, which git reports in a hint
rather than an error and which every gate here passed. The maintainer ruled that an
ignore rule does not need a gate behind it; the gitlink check the entry also
proposed is not built.

### F6 — The name lint cannot see a citation — *closed*
<!-- workspace-priority: project=none; dispatchable=no -->

<!--historical-->`tests/name_lint.py`<!--/historical--> matches maintainer surnames anywhere in tracked prose
outside `prompts/`, the consolidated trees and `DECISIONS.md`. It cannot
distinguish naming the program after a person — the failure it exists to prevent
— from citing a third party's published work in a bibliography. A maintainer of
this repository is also an external author whose work the normativity line needs
to cite, so the collision is not hypothetical and will recur every time that work
is referenced.

`projects/normativity/notes/PRIOR_ART.md` ships with the surname in backticks,
which the gate allows and which reads as a citation key. That is a workaround and
is recorded as one: it costs a reader nothing here and would cost more in a
denser bibliography.

The fix is a matching rule that exempts a citation context — a bibliography
bullet, or a name adjacent to a title in quotes and a link. It changes a gate's
logic, which is specification layer and retroactive over every document the gate
has already passed, so it was not taken by the round that hit it.

*2026-09-07, partial fix by maintainer direction:* `wiki/Sources.md`, the bibliography,
is exempt from the lint as a single allowed file (`ALLOWED_FILES`), pinned in the
lint's self-test. Citations elsewhere in tracked prose still need the backtick form;
the citation-context matching rule above remains the general fix and is not taken.

*2026-09-29, closed by maintainer ruling (`DECISIONS.md`, 2026-09-29):* the lint is
retired and the rule it approximated is stated in `AGENTS.md` — people are named by
role, and an author is cited by name.  Kept for the lesson: a lint on surnames cannot
express a distinction that is about the capacity in which a person is named.

### F7 — A round cannot record a dependency on an unindexed research checkpoint
<!-- workspace-priority: project=none; dispatchable=no -->

`state/rounds.json` requires every `depends_on` id to resolve, and
`workspace_state --check` fails on one that does not. Several research checkpoints on
`main` — the Progress research, witness-bridge, consolidation and liability-hard-pass
rounds, and the liability-theory round beside them — landed with round directories and
round-local provenance but no `state/rounds.json` record and no `prompts/` entry.

A later round that genuinely takes their results as hypotheses therefore has two
options, both wrong: name them and fail the checker, or index itself while claiming to
depend on nothing. The Normative Affordability round hit the question and escaped it —
it reads those checkpoints and refutes one of their hypotheses, but consumes none of
their results, so `depends_on: []` is accurate rather than convenient. The next round
that actually builds on one of them will not have that escape.

The rule the index enforces is right; what is missing is a way to say *depends on an
unindexed checkpoint*. Three candidate fixes: index the checkpoints retroactively,
which is history and cheap; allow a `depends_on_unindexed` field carrying paths rather
than ids, which is a schema change and specification layer; or rule that a research
checkpoint must be indexed at merge, which is a convention change binding future rounds
only. The choice is specification layer and was not taken here.

*2026-11-10:* put to the maintainer by the maintenance sweep as an entry in `DECISIONS.md`'s
*Awaiting the author*, with the sweep's recommendation and what the choice turns on.

### F8 — A stack of merged pull requests never reached `main` — *closed*
<!-- workspace-priority: project=none; dispatchable=no -->

Three research rounds developing the diachronic-answerability mathematics —
*answerability carriers*, *anchored slices and authenticated semantic Transfer*, and
*faithful semantic preservation*, together with the CF-coverage and proper-exercise
rounds beside them — **are not on `main`.** Their pull requests are marked MERGED on
the forge, and they were: into *each other*. The stack was based on
`round/2026-08-30-liability-theory` and then on
`round/2026-08-30-answerability-carriers`, and no pull request from the top of that
stack to `main` was ever opened. The trees exist on those branches and in working
copies; the repository's history on `main` does not contain them.

**How it was found.** The September consolidation cited two of the rounds by path;
`tests/dead_pointers.py` failed in CI and passed locally, because the local checkout
had the directories as untracked files left by another session. The gate did exactly
its job, and the local pass was the misleading signal.

**Why it matters beyond the citations.** Those rounds' exact fixtures do not run in
this repository's CI, so results attributed to them are paper-derived only from
`main`'s point of view. The consolidation now cites the underlying note by section
and theorem number instead, and its `STATUS_LEDGER.md` marks the affected rows.

**Resolved on 2026-09-01.** The maintainer asked for the fix, and the stack was
landed: current `main` was merged into `round/2026-08-30-liability-theory` on a new
branch and opened as one pull request. Three files conflicted and all three were
additive on both sides — `state/rounds.json` resolved as the union of the two record
sets, `PROVENANCE.md` keeping both sides' rows, and the generated views regenerated.
No round document was edited. The repository's runner count went from thirty-five
projects to forty-one, which is the six recovered rounds' fixtures now running.
`DECISIONS.md` carries the account, and the September checkpoint's path citations are
restored.

**The lesson outlives the fix, and is why this entry stays.** A MERGED badge names the
base the pull request had, not `main`. Nothing in the current gates checks that a round
directory referenced anywhere actually reached the default branch, and a stacked round
is exactly the shape that slips through — it was caught here only because a citation
happened to point at one. A gate comparing `state/rounds.json` against what the default
branch actually contains would have caught it directly; whether that is worth building
is a maintainer call and is not filed as an item.

### 28. Can any valuation price a jurisdiction assignment? — **[open]** — *answered in Lean, unregistered*
<!-- workspace-priority: project=deference; dispatchable=yes -->
*Registered results bearing on this item:* jurisdiction.static-view-eq, jurisdiction.value-eq-of-price-realization.

Answered in Lean by Stage V and registered as `jurisdiction.*` in
`projects/deference/CLAIMS.md`. In a model whose only outputs are realisation maps
priced by one measure, the static view factors through price and realisation, so
two authorisation regimes inducing the same realisations are indistinguishable to
it. It does **not** establish unrestricted jurisdiction invisibility, and the
worked architecture pair exhibits a jurisdiction label that differs while the
static view agrees. Whether that is enough for Q3 to graduate is in
`DECISIONS.md`'s queue.
*Record:* `prompts/2026-08-11-stage-v-li-native/REPORT.md`.

---

### F9 — wiki_links accepts a commit pin that does not resolve — *closed*
<!-- workspace-priority: project=none; dispatchable=no -->

`checkers/wiki_links.py` reports a commit-pinned repository link clean without checking
that the named commit exists or that the path exists in that commit's tree. The
site-priorities round pinned `wiki/Theorem-Spine.md`'s ledger link to a fabricated
40-character hash sharing only its 8-character prefix with the real commit, and the gate
passed it; the defect surfaced only because the site build printed the true hash moments
later. A pin the gate cannot resolve is exactly the unverified identifier the citation
rule exists to refuse, and a fabricated-but-well-formed pin is the shape an agent error
takes. The fix is contained: resolve each pin against local git objects
(`git cat-file`-grade checks, no network), and ship the null case — a well-formed pin
naming a commit or path git does not have must fail.

*2026-11-10, closed by the maintenance sweep (`DECISIONS.md`, 2026-11-10):* the checker
resolves each pin with `git cat-file`, its self-test carries the null cases, the `checkers`
job checks out the full history, and the eight occurrences of seven pins the live wiki
carried that did not resolve — one of them the hash-with-a-wrong-tail shape this entry
describes, on a second page — are re-pinned.

### F10 — A research round has no node of its own on the map
<!-- workspace-priority: project=none; dispatchable=yes -->

A dispatch asks a research round to "file the round's node", and `graph/PROTOCOL.md` has no
node kind for a round: a round appears only as a `work` pointer of kind `round` on the nodes
that stand for its results, items and decisions (§2, *Task leaves and work pointers*), and the
two research rounds landed since the map became canonical filed no node for themselves. The
score-side-binding round did the minimum the checker requires — a formal result per registered
claim with the round pointer, the item nodes it narrowed or filed, and the anchor lines of its
decisions — and improvised no structure. Wanted: the protocol to say which shape a research
round takes on the map, so that the next dispatch and the next round read the same rule.

*Deliverable shape:* one protocol paragraph naming the shape, and either a `round` node kind the
checker accepts or a sentence saying the pointers are the record.
*Acceptance check:* `python3 -m checkers.graph` passes on a round filed the stated way; the two
research rounds filed since 2026-10-22 conform or are listed as not conforming.
*Context:* `graph/PROTOCOL.md` §2; `AGENTS.md`, *The argument map under `graph/`*.

*2026-11-10:* put to the maintainer by the maintenance sweep as an entry in `DECISIONS.md`'s
*Awaiting the author*, with the sweep's recommendation and what the choice turns on.

### F11 — No gate refuses committed conflict markers — *closed*
<!-- workspace-priority: project=none; dispatchable=no -->

`main` at `eb98367e` (pull request #139) carried three merge-conflict marker lines in
`DECISIONS.md`, around two entries of 2026-11-09 and one of 2026-11-08, with every required
check green: no gate reads a living document for marker lines, and the decision anchors on both
sides of the markers resolve, so `checkers.graph` and the site build saw nothing. The
content-recollection follow-up removed the three lines in its merge of `main`, keeping every
entry. Wanted: a gate that refuses a marker line in a tracked text file outside completed round
records, which may quote one.

*Deliverable shape:* a check under `tests/` run by `tests/run.py`, scanning tracked text files
outside completed round records for lines beginning with seven `<` or seven `>` followed by a
space, with a `--self-test` that fails on a planted marker.
*Acceptance check:* `python3 tests/run.py` green on a clean tree and failing on a tree with a
marker line planted in `DECISIONS.md`.
*Context:* `DECISIONS.md`; `tests/run.py`; `tests/dead_pointers.py` (a gate of the same shape).

*2026-11-10, closed by the maintenance sweep (`DECISIONS.md`, 2026-11-10):*
`tests/conflict_markers.py` reads every tracked text file outside completed round records
for git's opening and closing marker lines, fails on a tree with no tracked files, and runs
under `tests/run.py`.

### F12 — A node's Statement edited twice before its first commit is refused
<!-- workspace-priority: project=none; dispatchable=yes -->

The plain run of `checkers/graph.py` writes `graph/versions.json`, recording version 1 of a
new node's Statement. A round that files a node, runs the checker, corrects the node's
Statement and runs the checker again before committing is refused (`Statement changed
without a version bump`), though no version of the node has been committed. The
twenty-second follow-up of the legitimacy prosecution round hit this on item 160 and
restored the three committed generated files from `HEAD` before running the checker again,
so that the node ships at version 1. The other way through is a bump to version 2, which
records a first version that never shipped. Wanted: one of the two behaviours stated, so
that a round does not choose.

*Deliverable shape:* either `checkers/graph.py` reading `graph/versions.json` as committed for its baseline, with a null-input case, or one sentence of `graph/PROTOCOL.md` saying that a plain run mints version 1 and what a round does on a second edit before it commits.
*Acceptance check:* `python3 -m checkers.graph --root .` run twice on a new node whose Statement is edited between the runs, neither run committed, passes without a version bump, or refuses with a message naming the rule the protocol states.
*Context:* `checkers/graph.py`; `graph/PROTOCOL.md`.

### F13 — A case bank on `main` since before the rule gives one-line descriptions of a book's cases
<!-- workspace-priority: project=none; dispatchable=yes -->

`DECISIONS.md`, `2026-11-21--mistakes-account-recorded` (2), keeps the paraphrases of the cases
of Noggle, *Manipulation: Its Nature, Mechanisms, and Moral Status* (2025), out of the
repository: a case enters by its id, section and name. `estimates/CASE_BANK.md` of the
legitimacy definition prosecution round is on `main` from the sixth follow-up (2026-11-14),
seven days before that entry. Of its 28 rows sourced **N** or **NP**, 25 describe a case of the
book in their `case` cell, their `rendering` cell or both: N1 to N13 and NP1, NP2, NP3, NP4, NP5,
NP6, NP7, NP9, NP11, NP12, NP13 and NP14. The other three (N8b, NP8, NP10) are the executor's
variants. The file says of itself that it is frozen and not edited, and the `estimates/` runner
reads its table. The twenty-fifth follow-up replaced the restatements that pull request #149
adds (`DECISIONS.md`, `2026-11-29--restated-cases-replaced`) and left this file as it is. Not
counted: the round's other five `CASE_BANK.md` files, and row C38 of `account/CASES.md` and of
`account/TEST_CASES.md`, which repeats row NP13; all are on `main` from before the rule.

*Deliverable shape:* either the `case` and `rendering` cells of the 25 rows replaced by citations by author, title and section, with the round's `run.py` passing, or a dated `DECISIONS.md` entry saying that the rule of `2026-11-21--mistakes-account-recorded` (2) applies to what enters from its date.
*Acceptance check:* `python3 projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/run.py` exits 0 and no row of the file sourced **N** or **NP** describes a case, or the `DECISIONS.md` entry exists and `python3 -m checkers.workspace_state --check` passes.
*Context:* `projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/estimates/CASE_BANK.md`; `DECISIONS.md`.

### F14 — The naming audit reports the Lean names of four rounds as of no recorded round
<!-- workspace-priority: project=none; dispatchable=yes -->

`checkers/workspace_state.py`, `naming_rounds`, takes the round that introduced a Lean
definition from the `PROVENANCE.md` beside the Lean file. The rounds of 2 and 3 December
recorded `EstimateDegradation.lean`, `CalibratedDegradation.lean`, `ReferenceMeasurement.lean`
and `ChoiceSplit.lean` in the root `PROVENANCE.md` only, so `state/views/NAMING_AUDIT.md` lists
their definitions with the round `unrecorded`; the registered theorems of those files carry
their round, which comes from the registry. The round `2026-12-04-cap-on-listed-event` added a
row for `ExposureGate.lean` to `lean/Workspace/Deference/Contrib/PROVENANCE.md`. The fix is
contained: rows in one document, or one function with its null-input case; the second touches
`checkers/`, on the trust chain.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `lean/Workspace/Deference/Contrib/PROVENANCE.md`; `PROVENANCE.md`; `checkers/workspace_state.py`; `state/views/NAMING_AUDIT.md`.

### F15 — The naming audit counts a plain word between two code spans as a name in a code span
<!-- workspace-priority: project=none; dispatchable=yes -->

`checkers/workspace_state.py`, `render_naming_audit`, reports a Lean name as having reached the
wiki, a note, or the prose of the attention file and the decisions file, where the name occurs
in a code span. Its pattern asks for a backtick before the word and a backtick after it on the
same line, with none between. The plain prose that lies between the end of one code span and the
start of the next on a line meets that pattern. The first follow-up of the round named above hit
it: an item paragraph written on one long line, with two ordinary words between code spans, moved
one definition of `CalledOffLearner.lean` and one of `ThinLegitimacy.lean` from the sheet's column
of names that are in Lean only to its column for prose. The round broke its paragraphs into
shorter lines and the sheet returned to what it was. The sheet's count of names that are in Lean
only therefore depends on where the lines of the two documents break. The fix is contained: one
pattern with its null-input case; it touches `checkers/`, on the trust chain.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `checkers/workspace_state.py`; `state/views/NAMING_AUDIT.md`.

## Infrastructure

### 10. Build the Lean in CI — **[entry]**
<!-- workspace-priority: project=none; dispatchable=yes -->

The Lean gate compiles in CI with a cached `.lake/`; if that cache proves too
slow or too large for the runner, the gate needs restructuring rather than
disabling. Anyone who improves the cache hit rate or the build time has
contributed.

*Deliverable shape:* A change to `.github/workflows/ci.yml` — **specification layer**, so a maintainer act; contributors propose via issue.
*Acceptance check:* The `lean` job's wall time falls, measured across two consecutive pushes that change neither the pin nor the toolchain.

*Context:* `.github/workflows/ci.yml`; the measured times are recorded in
`prompts/2026-08-10-repo-scaffolding/REPORT.md`.

### 11. Verification-register presence check in CI — **[entry]**
<!-- workspace-priority: project=none; dispatchable=yes -->

`AGENTS.md` requires every substantive deliverable to ship a verification
register in the repository. A heuristic gate checking new results directories is
cheap once "results directory" is defined.

*Deliverable shape:* A change to `.github/workflows/ci.yml` and a check script — **specification layer**.
*Acceptance check:* The check runs in CI, passes on a compliant directory and fails on one missing its verification register.

*Context:* `AGENTS.md`, register statement; `.github/workflows/ci.yml`.
*A solution ships:* the check, a passing case, and a failing case proving it bites.

### 12. A necessity witness for every hypothesis that lacks one — **[entry]**
<!-- workspace-priority: project=none; dispatchable=yes -->

Convention 2 asks for a necessity witness per hypothesis "where feasible". Rows
in the frozen ledger that lack one, and where one is feasible, are contributable
units: find the instance, display it, add the test.

*Deliverable shape:* `witness-checked` entries, one per hypothesis given a witness.
*Acceptance check:* The `witness` checker accepts each instance.

*Context:* `projects/normativity/consolidation-aug9/LEDGER.md`, the necessity/sharpness column.

---

### 13. Scaffolding self-verification — **[entry]** — *satisfied, kept open*
<!-- workspace-priority: project=none; dispatchable=yes -->
*Registered results bearing on this item:* simplex.rational-points-sum-to-one, smoke.chain-compiles, smoke.faf-asymp-refl.

Satisfied by the scaffolding rounds and kept open. The Lean chain compiles
and audits, and the house harness, the registries and the CI job that runs them
are exercised end to end by `smoke.faf-asymp-refl`, `smoke.chain-compiles` and
`simplex.rational-points-sum-to-one`. It stays filed because the registry's demand
rule means every entry answers an item, including these, and because a future
change to the harness reopens exactly this question.
*Record:* `projects/normativity/CLAIMS.md`; `checkers/`.

### 36. The wiki's source in the repository, synced outward — **[entry]** — *answered by the wiki-in-repo round*
<!-- workspace-priority: project=none; dispatchable=no -->

Answered by the wiki-in-repo round. `wiki/` is the source, the hosted wiki
is a build artifact force-pushed from it on every merge that touches the
directory, and the sync job re-clones and fails unless what it serves matches what
was pushed. `wiki/` is specification layer, so a contributor pull request touching
it fails `path-gate`.
*Record:* `prompts/2026-08-16-wiki-in-repo-sync/REPORT.md`; `DECISIONS.md`,
2026-08-16.

### 37. Volatile quantities in `wiki/` cite the structured state or do not appear — **[entry]** — *answered by the wiki state-bindings round*
<!-- workspace-priority: project=none; dispatchable=yes -->

Answered by the wiki state-bindings round. A volatile quantity in `wiki/`
is bound to a dotted path into the state emission or marked historical, and
`checkers/wiki_state_bindings.py` compares what the page says against what the
workspace says. Four forms fail unless declared; growing that list is a maintainer
act.
*Record:* `prompts/2026-08-16-wiki-state-bindings/REPORT.md`; `wiki/CONVENTIONS.md`,
*Volatile quantities*.

### 38. Enforce the write-scope conditions and the job enumeration — **[entry]** — *answered by the wiki-in-repo round*
<!-- workspace-priority: project=none; dispatchable=yes -->

Answered by the wiki-in-repo round. `tests/workflow_scope.py` reads the
write-scope job enumeration out of `AGENTS.md`'s *Security* section and enforces
three of the four conditions over every workflow, plus both directions of the
enumeration's own failure — a write grant absent from the list, and an entry
naming a job no workflow defines. Condition 2 is checked only in the form a script
can see: that a write-granting job's context is not a required check.
*Record:* `prompts/2026-08-16-wiki-in-repo-sync/REPORT.md`.
