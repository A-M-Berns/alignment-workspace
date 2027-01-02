# Claims registry — normativity

**Specification layer.** Every entry's *statement of record* is a checker
invocation or a fully-qualified Lean declaration, never prose. The class is part
of the claim; a class change is a diff to this file and therefore a maintainer
act. See `AGENTS.md`.

Schema: `### <id>` followed by one fenced `json` block with `class`,
`statement_of_record`, `answers_item`, `provenance`, and `docs`.

## The frozen consolidation is not migrated into this registry

`projects/normativity/consolidation-aug9/` carries **180 claims** with their own statuses. They
are **deliberately not re-registered here**, and the reason is not laziness.

Their statements of record are theory-part prose plus a verifier **inside the
frozen tree** — code that predates this regime and that a contributor did not
write, but that is also not the house checker harness. Re-registering them would
mean either relabelling 180 claims under a class vocabulary they were not stated
in, or asserting that the house checkers adjudicate them, and neither is true.
The frozen tree is immutable, so its own labels cannot be changed even if that
were desirable.

What holds instead: the tree is a **foundation**, verified continuously by CI's
`consolidation-verification` gate, which re-runs its own verifier on every push and
confirms 180 claims with statuses agreeing between its theory parts and its
ledger. Cite its claims by identifier against the frozen path, carrying the
status the tree itself gives them.

Migrating selected claims — most naturally as Lean ports — is filed as an open
problem rather than done by relabelling.

---

## Registered claims

### The traderization arc

Every entry below is a theorem its round presented as a result, filed with
the pull request that shipped it. `docs.verification` is the paper handoff,
which states each theorem in the form the paper would; `docs.context` is the
round register that says what it rests on.

### li.assessment.budgeter-value

```json
{
  "project": "normativity",
  "short_name": "lem:budgeter 1 over an assessment process",
  "origin_round": "2026-08-16-traderized-enforcement",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.AssessmentProcess.BudgeterAt_value_eq_of_safe"
  },
  "answers_item": "47",
  "provenance": {
    "generator": "maintainer's round 2026-08-16-traderized-enforcement",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/notes/GENERALIZED_LI_PAPER_HANDOFF.md",
    "context": "projects/normativity/rounds/2026-08-16-traderized-enforcement/THEOREM_MAP.md"
  },
  "note": "The budgeted trader's value equals the raw trader's while the budget is safe, over an arbitrary assessment process. Nesting is consumed here as well as in the floor: the available capital in each world's loss cap must be positive."
}
```

### li.assessment.budgeter-floor

```json
{
  "project": "normativity",
  "short_name": "lem:budgeter 2 over an assessment process",
  "origin_round": "2026-08-16-traderized-enforcement",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.AssessmentProcess.budgetedTrader_netWorth_floor"
  },
  "answers_item": "47",
  "provenance": {
    "generator": "maintainer's round 2026-08-16-traderized-enforcement",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/notes/GENERALIZED_LI_PAPER_HANDOFF.md",
    "context": "projects/normativity/rounds/2026-08-16-traderized-enforcement/THEOREM_MAP.md"
  },
  "note": "The budgeted trader's net worth has the source's floor at every plausible assessment. Nonemptiness of the world family is not a hypothesis: the scaling infimum over an empty plausible set is one."
}
```

### li.assessment.budgeter-exploits

```json
{
  "project": "normativity",
  "short_name": "lem:budgeter 3 over an assessment process",
  "origin_round": "2026-08-16-traderized-enforcement",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.AssessmentProcess.exists_budgetedTrader_exploits"
  },
  "answers_item": "47",
  "provenance": {
    "generator": "maintainer's round 2026-08-16-traderized-enforcement",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/notes/GENERALIZED_LI_PAPER_HANDOFF.md",
    "context": "projects/normativity/rounds/2026-08-16-traderized-enforcement/THEOREM_MAP.md"
  },
  "note": "An exploiting trader yields a budgeted exploiting trader, over an arbitrary assessment process."
}
```

### li.assessment.firm-dominance

```json
{
  "project": "normativity",
  "short_name": "lem:tfdom over an assessment process",
  "origin_round": "2026-08-16-traderized-enforcement",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.AssessmentFirm.trading_firm_dominance"
  },
  "answers_item": "47",
  "provenance": {
    "generator": "maintainer's round 2026-08-16-traderized-enforcement",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/notes/GENERALIZED_LI_PAPER_HANDOFF.md",
    "context": "projects/normativity/rounds/2026-08-16-traderized-enforcement/THEOREM_MAP.md"
  },
  "note": "The generalized trading firm dominates every budgeted trader, stated against the pinned dependency's own Strategy, Trader, EF and PCWorld."
}
```

### li.assessment.criterion

```json
{
  "project": "normativity",
  "short_name": "the generalized market is not exploited",
  "origin_round": "2026-08-16-traderized-enforcement",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.AssessmentFirm.no_efficient_trader_exploits"
  },
  "answers_item": "47",
  "provenance": {
    "generator": "maintainer's round 2026-08-16-traderized-enforcement",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/notes/GENERALIZED_LI_PAPER_HANDOFF.md",
    "context": "projects/normativity/rounds/2026-08-16-traderized-enforcement/THEOREM_MAP.md"
  },
  "note": "MarketMaker applied to the generalized trading firm satisfies the exploitation criterion relative to the assessment process. The market-computability premise is carried exactly as the pinned source carries it for itself."
}
```

### force.strategy-value

```json
{
  "project": "normativity",
  "short_name": "the enforcement position's exact rational market value",
  "origin_round": "2026-08-16-traderized-enforcement",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.EnforcementStrategy.marketValueRat_enforcementStrategy"
  },
  "answers_item": "41",
  "provenance": {
    "generator": "maintainer's round 2026-08-16-traderized-enforcement",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/notes/GENERALIZED_LI_PAPER_HANDOFF.md",
    "context": "projects/normativity/rounds/2026-08-16-traderized-enforcement/ENFORCEMENT.md"
  },
  "note": "The compiled enforcement position is a legal Strategy whose value against a payout table is exactly the quantity the force inequalities bound. Without this identity those inequalities are algebra about a vector rather than theorems about the strategy the market prices."
}
```

### force.row-tolerance

```json
{
  "project": "normativity",
  "short_name": "per-row conformance from a sufficient intensity",
  "origin_round": "2026-08-16-traderized-enforcement",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.EnforcementStrategy.rowViolation_le_of_intensity_ge"
  },
  "answers_item": "41",
  "provenance": {
    "generator": "maintainer's round 2026-08-16-traderized-enforcement",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/notes/GENERALIZED_LI_PAPER_HANDOFF.md",
    "context": "projects/normativity/rounds/2026-08-16-traderized-enforcement/ENFORCEMENT.md"
  },
  "note": "Positivity of the disturbance is load-bearing and is carried in the statement: at zero disturbance the intensity condition is met by a zero intensity, which enforces nothing."
}
```

### force.preservation

```json
{
  "project": "normativity",
  "short_name": "bounded assessed liability preserves the criterion",
  "origin_round": "2026-08-16-traderized-enforcement",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.EnforcementPreservation.no_efficient_trader_exploits"
  },
  "answers_item": "41",
  "provenance": {
    "generator": "maintainer's round 2026-08-16-traderized-enforcement",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/notes/GENERALIZED_LI_PAPER_HANDOFF.md",
    "context": "projects/normativity/rounds/2026-08-16-traderized-enforcement/FUNDING_AND_SAFETY.md"
  },
  "note": "Sufficiency only. The converse is item 40 and the forward proof discards information, so this is not an equivalence. The added trader is arbitrary; being an enforcement trader is not used."
}
```

### force.deductive-day-nonneg

```json
{
  "project": "normativity",
  "short_name": "zero liability at every date, deductively",
  "origin_round": "2026-08-16-traderized-enforcement",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.DeductiveEnforcement.enforcement_day_value_nonneg"
  },
  "answers_item": "41",
  "provenance": {
    "generator": "maintainer's round 2026-08-16-traderized-enforcement",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/notes/GENERALIZED_LI_PAPER_HANDOFF.md",
    "context": "projects/normativity/rounds/2026-08-16-traderized-enforcement/DEDUCTION_SPECIAL_CASE.md"
  },
  "note": "Every deductively plausible world lies in the coherence polytope, so the enforcement position's day value is nonnegative there for any nonnegative intensity."
}
```

### force.deductive-cumulative-nonneg

```json
{
  "project": "normativity",
  "short_name": "zero cumulative liability, deductively",
  "origin_round": "2026-08-16-traderized-enforcement",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.DeductiveEnforcement.enforcement_netWorth_nonneg"
  },
  "answers_item": "41",
  "provenance": {
    "generator": "maintainer's round 2026-08-16-traderized-enforcement",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/notes/GENERALIZED_LI_PAPER_HANDOFF.md",
    "context": "projects/normativity/rounds/2026-08-16-traderized-enforcement/DEDUCTION_SPECIAL_CASE.md"
  },
  "note": "Per-date nonnegativity summed. This is why deduction is the free case rather than one instance among equals: the risk capital is exactly zero, so no affordability side-condition binds and the tolerance schedule is unconstrained."
}
```

### force.deductive-criterion

```json
{
  "project": "normativity",
  "short_name": "the modified market satisfies the original criterion",
  "origin_round": "2026-08-16-traderized-enforcement",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.DeductiveEnforcement.no_efficient_trader_exploits_of_worldInclusive"
  },
  "answers_item": "41",
  "provenance": {
    "generator": "maintainer's round 2026-08-16-traderized-enforcement",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/notes/GENERALIZED_LI_PAPER_HANDOFF.md",
    "context": "projects/normativity/rounds/2026-08-16-traderized-enforcement/DEDUCTION_SPECIAL_CASE.md"
  },
  "note": "The dominance step is the pinned source's own trading_firm_dominance at its own DeductiveProcess, so the conclusion is the source's criterion over D rather than a generalization of it."
}
```

### force.deductive-inductor

```json
{
  "project": "normativity",
  "short_name": "the modified market is a logical inductor",
  "origin_round": "2026-08-16-traderized-enforcement",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.DeductiveEnforcement.isLogicalInductor_of_computableMarket"
  },
  "answers_item": "41",
  "provenance": {
    "generator": "maintainer's round 2026-08-16-traderized-enforcement",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/notes/GENERALIZED_LI_PAPER_HANDOFF.md",
    "context": "projects/normativity/rounds/2026-08-16-traderized-enforcement/DEDUCTION_SPECIAL_CASE.md"
  },
  "note": "The criterion form, assembled as the dependency's own IsLogicalInductor. Its computable-market hypothesis is discharged separately by the projection arc's compiler."
}
```

### force.deductive-witness

```json
{
  "project": "normativity",
  "short_name": "the safety theorem's hypothesis package is inhabited",
  "origin_round": "2026-08-16-traderized-enforcement",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.DeductiveEnforcement.witness_market_not_exploited"
  },
  "answers_item": "41",
  "provenance": {
    "generator": "maintainer's round 2026-08-16-traderized-enforcement",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/notes/GENERALIZED_LI_PAPER_HANDOFF.md",
    "context": "projects/normativity/rounds/2026-08-16-traderized-enforcement/DEDUCTION_SPECIAL_CASE.md"
  },
  "note": "A deductive process revealing one atom, an added trader, and the liability bound derived from the force algebra rather than assumed, at a presentation a legal price can violate. A theorem whose hypotheses nothing satisfies is empty, and the kernel cannot see the difference."
}
```

### coherence.modulus-soundness

```json
{
  "project": "normativity",
  "short_name": "no support-function row reports more than the distance",
  "origin_round": "2026-08-16-traderized-enforcement",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.CoherenceModulus.gap_le_of_mixture"
  },
  "answers_item": "42",
  "provenance": {
    "generator": "maintainer's round 2026-08-16-traderized-enforcement",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/notes/GENERALIZED_LI_PAPER_HANDOFF.md",
    "context": "projects/normativity/rounds/2026-08-16-traderized-enforcement/PROOF_CLOSURE.md"
  },
  "note": "The soundness half of the coherence measure. It does not answer item 42, which asks for a polynomially presentable family; it is the half of the measure item 42's narrowing is stated against."
}
```

### coherence.modulus-net-cover

```json
{
  "project": "normativity",
  "short_name": "conformance on a net bounds the support gap",
  "origin_round": "2026-08-16-traderized-enforcement",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.CoherenceModulus.gap_le_of_net_cover"
  },
  "answers_item": "42",
  "provenance": {
    "generator": "maintainer's round 2026-08-16-traderized-enforcement",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/notes/GENERALIZED_LI_PAPER_HANDOFF.md",
    "context": "projects/normativity/rounds/2026-08-16-traderized-enforcement/PROOF_CLOSURE.md"
  },
  "note": "Conformance at tolerance on an l1-net of a stated mesh bounds every support gap by tolerance plus mesh, with Lipschitz constant one. The constant is attained, so the bound is sharp; row conformance on an arbitrary presentation bounds no distance at all."
}
```

### compiler.schedule-end-to-end

```json
{
  "project": "normativity",
  "short_name": "the projection schedule's effective market is a logical inductor",
  "origin_round": "2026-08-18-projection-enforcement",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.EnforcedCompiler.ProjectionSchedule.end_to_end_effective"
  },
  "answers_item": "48",
  "provenance": {
    "generator": "maintainer's round 2026-08-18-projection-enforcement",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/notes/GENERALIZED_LI_PAPER_HANDOFF.md",
    "context": "projects/normativity/rounds/2026-08-18-projection-enforcement/FINAL_FORMALIZATION_STATUS.md"
  },
  "note": "No supplied market, region or representation. The one standing hypothesis is that the enforcer's trade map is primitive recursive, which is the definition of an effective enforcer and sits where the source's own process certificate sits."
}
```

### compiler.constraints-end-to-end

```json
{
  "project": "normativity",
  "short_name": "the constraint schedule's effective market is a logical inductor",
  "origin_round": "2026-08-18-projection-enforcement",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.EffectiveRepresentation.end_to_end_of_constraints_effective"
  },
  "answers_item": "48",
  "provenance": {
    "generator": "maintainer's round 2026-08-18-projection-enforcement",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/notes/GENERALIZED_LI_PAPER_HANDOFF.md",
    "context": "projects/normativity/rounds/2026-08-18-projection-enforcement/FINAL_FORMALIZATION_STATUS.md"
  },
  "note": "The generic form over a rational constraint schedule, written a second time over raw non-dependent data because the structured pipeline's types are not Primcodable. The obstruction was never that the generator is ineffective."
}
```

### compiler.deductive-end-to-end

```json
{
  "project": "normativity",
  "short_name": "finite-date coherence with the original criterion, deductively",
  "origin_round": "2026-08-18-projection-enforcement",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.DeductiveEffective.deductive_end_to_end"
  },
  "answers_item": "48",
  "provenance": {
    "generator": "maintainer's round 2026-08-18-projection-enforcement",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/notes/GENERALIZED_LI_PAPER_HANDOFF.md",
    "context": "projects/normativity/rounds/2026-08-18-projection-enforcement/FINAL_FORMALIZATION_STATUS.md"
  },
  "note": "The source's criterion over D together with per-date conformance at a computable tolerance schedule, assuming nothing about the deductive process beyond the source's own certificate plus propositional satisfiability of each stage. Computable, not efficient: the generator is doubly exponential in the fragment dimension."
}
```

### maxmin.representation

```json
{
  "project": "normativity",
  "short_name": "a piecewise affine function is a max of mins of its components",
  "origin_round": "2026-08-18-maxmin-representation",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.MaxMinRepresentation.exists_maxMin_representation"
  },
  "answers_item": "50",
  "provenance": {
    "generator": "maintainer's round 2026-08-18-maxmin-representation",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/notes/GENERALIZED_LI_PAPER_HANDOFF.md",
    "context": "projects/normativity/rounds/2026-08-18-maxmin-representation/README.md"
  },
  "note": "Ovchinnikov Theorem 4.1(a), for a nonempty convex domain in a topological real vector space. The source's proof silently needs full-dimensionality; the statement does not, and the round's errata carry a counterexample to the source's own nonemptiness claim."
}
```

### maxmin.converse

```json
{
  "project": "normativity",
  "short_name": "a max of mins of affine components is piecewise affine",
  "origin_round": "2026-08-18-maxmin-representation",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.MaxMinRepresentation.isPiecewiseAffineOn_maxMin"
  },
  "answers_item": "50",
  "provenance": {
    "generator": "maintainer's round 2026-08-18-maxmin-representation",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/notes/GENERALIZED_LI_PAPER_HANDOFF.md",
    "context": "projects/normativity/rounds/2026-08-18-maxmin-representation/README.md"
  },
  "note": "Theorem 4.1(b). The agreement obligation quantifies over all pieces, including index triples outside the relevant selection sets, so each piece carries a guard."
}
```

### region.patterns-sound

```json
{
  "project": "normativity",
  "short_name": "every enumerated pattern is realised by a plausible world",
  "origin_round": "2026-08-19-deductive-region",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.DeductiveRegion.admissiblePatterns_sound"
  },
  "answers_item": "51",
  "provenance": {
    "generator": "maintainer's round 2026-08-19-deductive-region",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/notes/GENERALIZED_LI_PAPER_HANDOFF.md",
    "context": "prompts/2026-08-19-deductive-region/REPORT.md"
  },
  "note": "Stated with the rational payout table rather than the real-valued one, which is what makes the list rational; the two agree by the repository's existing payout identity."
}
```

### region.patterns-complete

```json
{
  "project": "normativity",
  "short_name": "every plausible world's pattern is enumerated",
  "origin_round": "2026-08-19-deductive-region",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.DeductiveRegion.admissiblePatterns_complete"
  },
  "answers_item": "51",
  "provenance": {
    "generator": "maintainer's round 2026-08-19-deductive-region",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/notes/GENERALIZED_LI_PAPER_HANDOFF.md",
    "context": "prompts/2026-08-19-deductive-region/REPORT.md"
  },
  "note": "Completeness over the priced fragment, with no hypothesis on the fragment: coordinates may repeat or be empty."
}
```

### region.patterns-nonempty-iff

```json
{
  "project": "normativity",
  "short_name": "the enumeration is nonempty exactly when the stage is satisfiable",
  "origin_round": "2026-08-19-deductive-region",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.DeductiveRegion.admissiblePatterns_ne_nil_iff"
  },
  "answers_item": "51",
  "provenance": {
    "generator": "maintainer's round 2026-08-19-deductive-region",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/notes/GENERALIZED_LI_PAPER_HANDOFF.md",
    "context": "prompts/2026-08-19-deductive-region/REPORT.md"
  },
  "note": "A biconditional, so the satisfiability hypothesis is exact rather than merely sufficient: no weaker hypothesis suffices and no stronger one is used."
}
```

### region.hull

```json
{
  "project": "normativity",
  "short_name": "the region restricted to the fragment is the hull of the vertex list",
  "origin_round": "2026-08-19-deductive-region",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.DeductiveRegion.deductiveRegion_eq_convexHull"
  },
  "answers_item": "51",
  "provenance": {
    "generator": "maintainer's round 2026-08-19-deductive-region",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/notes/GENERALIZED_LI_PAPER_HANDOFF.md",
    "context": "prompts/2026-08-19-deductive-region/REPORT.md"
  },
  "note": "An image equality, which is the form with content: membership is defined through the hull, so the unfolding form is definitional and says nothing. Duplicate-freeness of the fragment is used in the surjectivity direction only. The predicate is not a decision procedure: membership of an arbitrary real price vector is not decided here."
}
```

### smoke.faf-asymp-refl

```json
{
  "project": "normativity",
  "short_name": "FAF asymptotic-equivalence reflexivity smoke test",
  "origin_round": "2026-08-10-repo-scaffolding",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Smoke.faf_asympEq_refl"
  },
  "answers_item": "13",
  "provenance": {
    "generator": "maintainer's round 2026-08-10-repo-scaffolding",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "prompts/2026-08-10-repo-scaffolding/REPORT.md",
    "context": "README.md"
  },
  "note": "Reaches a real declaration in the pinned dependency. Certifies the chain, not mathematics."
}
```

### smoke.chain-compiles

```json
{
  "project": "normativity",
  "short_name": "dependency-chain compilation smoke test",
  "origin_round": "2026-08-10-repo-scaffolding",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Smoke.chain_compiles"
  },
  "answers_item": "13",
  "provenance": {
    "generator": "maintainer's round 2026-08-10-repo-scaffolding",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "prompts/2026-08-10-repo-scaffolding/REPORT.md",
    "context": "README.md"
  },
  "note": "States a Mathlib limit in the dependency's own vocabulary, so it typechecks only if both halves of the chain agree."
}
```

### simplex.rational-points-sum-to-one

```json
{
  "project": "normativity",
  "short_name": "rational simplex points sum to one",
  "origin_round": null,
  "status": "active",
  "class": "enumeration-verified",
  "statement_of_record": {
    "kind": "checker",
    "checker": "enumeration",
    "parameters": {
      "domain": "rational-simplex",
      "dimension": 3,
      "denominator": 6,
      "property": "satisfies-linear-constraints",
      "constraints": [
        {"coefficients": [1, 1, 1], "rhs": 1, "equality": true}
      ]
    }
  },
  "answers_item": "13",
  "provenance": {
    "generator": "maintainer's round 2026-08-10-contribution-architecture",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "checkers/README.md",
    "context": "CONTRIBUTING.md"
  },
  "note": "A worked example of the schema, not a research result: the house enumeration checker generates the 28 rational simplex points at denominator six and confirms each sums to one. It exists so the registry, the checker and the CI job are exercised by something real before any research claim depends on them."
}
```

### The legitimacy spine

The canonical theory of legitimacy and Normative Induction, registered at the
canonicalization of 2026-09-08 against item 78 and renamed at the
legitimacy-internal-external round of 2026-09-25. Legitimacy is internal ∧ external:
internal legitimacy is Integrity (the record's evolution, `integrity.*`) and authorship
(`authorship.*` in the deference registry); external legitimacy is Robust Openness
(`openness.*`) and transparency (unregistered, `TransparentChannel.Realizes`). The
conjunction of Integrity with Robust Openness at every state is the **open Integrity
evolution** (`open-integrity.*`), one component of legitimacy and the object the
activated-value stack consumes. Statements are exact; the conditional Normative Inductor
theorems are deliberately absent (see `ni.progress-bound`).

Old → new map of the renaming (the old entries stay below, `superseded`, and their
declarations resolve through deprecated aliases for one release):

| old id | new id | declaration | reason |
|---|---|---|---|
| `legitimacy.evolution-conservation` | `integrity.evolution-conservation` | `Workspace.Normativity.Contrib.LegitimateEvolution.Evolution.conservation` → `Workspace.Normativity.Contrib.OpenIntegrityEvolution.Evolution.conservation` | an Integrity result; the id names the component of internal legitimacy it belongs to |
| `legitimacy.propagate-to-segment` | `integrity.propagate-to-segment` | `Workspace.Normativity.Contrib.LegitimateEvolution.Evolution.propagate_toSegment` → `Workspace.Normativity.Contrib.OpenIntegrityEvolution.Evolution.propagate_toSegment` | an Integrity result; the id names the component |
| `legitimacy.receipts-immutable` | `integrity.receipts-immutable` | `unchanged` → `unchanged` | an Integrity result stated in `OccurrenceIntegrity`; the id names the component |
| `legitimacy.faithful-carry` | `integrity.faithful-carry` | `unchanged` → `unchanged` | an Integrity result stated in `OccurrenceIntegrity`; the id names the component |
| `legitimacy.multiplicity-witness` | `integrity.multiplicity-witness` | `unchanged` → `unchanged` | an Integrity witness; the id names the component |
| `legitimacy.segment-trans` | `open-integrity.segment-trans` | `Workspace.Normativity.Contrib.LegitimateEvolution.LegitimateSegment.trans` → `Workspace.Normativity.Contrib.OpenIntegrityEvolution.OpenIntegritySegment.trans` | the conjunction Integrity ∧ Robust Openness is the open Integrity evolution, one component of legitimacy, not legitimacy |
| `legitimacy.endpoint-trans` | `open-integrity.endpoint-trans` | `Workspace.Normativity.Contrib.LegitimateEvolution.Legitimate.trans` → `Workspace.Normativity.Contrib.OpenIntegrityEvolution.OpenIntegrity.trans` | the endpoint relation of the open Integrity evolution |
| `legitimacy.answerable` | `open-integrity.answerable` | `Workspace.Normativity.Contrib.LegitimateEvolution.LegitimateSegment.answerable` → `Workspace.Normativity.Contrib.OpenIntegrityEvolution.OpenIntegritySegment.answerable` | Diachronic Answerability is derived from the open Integrity evolution |
| `legitimacy.endpoint-only-insufficient` | `openness.endpoint-only-insufficient` | `Workspace.Normativity.Contrib.LegitimateEvolution.Witness.endpoint_only_insufficient` → `Workspace.Normativity.Contrib.OpenIntegrityEvolution.Witness.endpoint_only_insufficient` | a Robust Openness necessity witness; the id names the component of external legitimacy |

### integrity.evolution-conservation

```json
{
  "project": "normativity",
  "short_name": "Integrity evolution conserves answerability",
  "origin_round": "2026-09-07-final-pressure-pass",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.OpenIntegrityEvolution.Evolution.conservation"
  },
  "answers_item": "78",
  "provenance": {
    "generator": "maintainer's round 2026-09-07-final-pressure-pass",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2026-09-07-final-pressure-pass/THEOREMS.md",
    "context": "projects/normativity/legitimacy/rounds/2026-09-07-final-pressure-pass/READINESS.md"
  },
  "note": "Answerability Conservation: along an Integrity evolution between accounted states, exposure only grows, every recorded answer or closure receipt persists, and the resolution witness each occurrence's account denotes is transported from the earlier state. Inhabited by `Witness.ev₀₁`. The hypotheses are the certificate data; nothing semantic is assumed beyond the protocol's typed inputs. Renamed 2026-09-25 (the legitimacy-internal-external round): an Integrity result; the id names the component of internal legitimacy it belongs to.",
  "supersedes": "legitimacy.evolution-conservation"
}
```

### legitimacy.evolution-conservation

```json
{
  "project": "normativity",
  "short_name": "Integrity evolution conserves answerability",
  "origin_round": "2026-09-07-final-pressure-pass",
  "status": "superseded",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.LegitimateEvolution.Evolution.conservation"
  },
  "answers_item": "78",
  "provenance": {
    "generator": "maintainer's round 2026-09-07-final-pressure-pass",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2026-09-07-final-pressure-pass/THEOREMS.md",
    "context": "projects/normativity/legitimacy/rounds/2026-09-07-final-pressure-pass/READINESS.md"
  },
  "note": "Answerability Conservation: along an Integrity evolution between accounted states, exposure only grows, every recorded answer or closure receipt persists, and the resolution witness each occurrence's account denotes is transported from the earlier state. Inhabited by `Witness.ev₀₁`. The hypotheses are the certificate data; nothing semantic is assumed beyond the protocol's typed inputs. Superseded 2026-09-25 by `integrity.evolution-conservation`; the declaration name is kept resolving by a deprecated alias for one release.",
  "superseded_by": "integrity.evolution-conservation"
}
```

### integrity.propagate-to-segment

```json
{
  "project": "normativity",
  "short_name": "the target account is the propagation of the source",
  "origin_round": "2026-09-07-final-pressure-pass",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.OpenIntegrityEvolution.Evolution.propagate_toSegment"
  },
  "answers_item": "78",
  "provenance": {
    "generator": "maintainer's round 2026-09-07-final-pressure-pass",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2026-09-07-final-pressure-pass/THEOREMS.md",
    "context": "projects/normativity/legitimacy/rounds/2026-09-07-final-pressure-pass/READINESS.md"
  },
  "note": "An evolution's target account equals the propagation of its source account along the underlying segment: the account is determined by the certificate, so witnesses cannot disagree about either endpoint. Renamed 2026-09-25 (the legitimacy-internal-external round): an Integrity result; the id names the component.",
  "supersedes": "legitimacy.propagate-to-segment"
}
```

### legitimacy.propagate-to-segment

```json
{
  "project": "normativity",
  "short_name": "the target account is the propagation of the source",
  "origin_round": "2026-09-07-final-pressure-pass",
  "status": "superseded",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.LegitimateEvolution.Evolution.propagate_toSegment"
  },
  "answers_item": "78",
  "provenance": {
    "generator": "maintainer's round 2026-09-07-final-pressure-pass",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2026-09-07-final-pressure-pass/THEOREMS.md",
    "context": "projects/normativity/legitimacy/rounds/2026-09-07-final-pressure-pass/READINESS.md"
  },
  "note": "An evolution's target account equals the propagation of its source account along the underlying segment: the account is determined by the certificate, so witnesses cannot disagree about either endpoint. Superseded 2026-09-25 by `integrity.propagate-to-segment`; the declaration name is kept resolving by a deprecated alias for one release.",
  "superseded_by": "integrity.propagate-to-segment"
}
```

### integrity.receipts-immutable

```json
{
  "project": "normativity",
  "short_name": "a transition rewrites no recorded receipt",
  "origin_round": "2026-09-06-mathematical-consolidation",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.OccurrenceIntegrity.Program.terminals_subst"
  },
  "answers_item": "78",
  "provenance": {
    "generator": "maintainer's round 2026-09-06-mathematical-consolidation",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2026-09-06-mathematical-consolidation/THEOREMS.md",
    "context": "projects/normativity/legitimacy/rounds/2026-09-06-mathematical-consolidation/CONSOLIDATION.md"
  },
  "note": "Substitution at live ports keeps every terminal receipt and adds only the terminals of the substituted accounts. With `livePorts_subst` this is the three-fate accounting at the leaf level: terminal fates persist, live leaves are replaced. Renamed 2026-09-25 (the legitimacy-internal-external round): an Integrity result stated in `OccurrenceIntegrity`; the id names the component.",
  "supersedes": "legitimacy.receipts-immutable"
}
```

### legitimacy.receipts-immutable

```json
{
  "project": "normativity",
  "short_name": "a transition rewrites no recorded receipt",
  "origin_round": "2026-09-06-mathematical-consolidation",
  "status": "superseded",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.OccurrenceIntegrity.Program.terminals_subst"
  },
  "answers_item": "78",
  "provenance": {
    "generator": "maintainer's round 2026-09-06-mathematical-consolidation",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2026-09-06-mathematical-consolidation/THEOREMS.md",
    "context": "projects/normativity/legitimacy/rounds/2026-09-06-mathematical-consolidation/CONSOLIDATION.md"
  },
  "note": "Substitution at live ports keeps every terminal receipt and adds only the terminals of the substituted accounts. With `livePorts_subst` this is the three-fate accounting at the leaf level: terminal fates persist, live leaves are replaced. Superseded 2026-09-25 by `integrity.receipts-immutable`; the declaration name is kept resolving by a deprecated alias for one release.",
  "superseded_by": "integrity.receipts-immutable"
}
```

### integrity.faithful-carry

```json
{
  "project": "normativity",
  "short_name": "carry is faithful by construction",
  "origin_round": "2026-09-06-mathematical-consolidation",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.OccurrenceIntegrity.Program.evaluate_subst"
  },
  "answers_item": "78",
  "provenance": {
    "generator": "maintainer's round 2026-09-06-mathematical-consolidation",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2026-09-06-mathematical-consolidation/THEOREMS.md",
    "context": "projects/normativity/legitimacy/rounds/2026-09-06-mathematical-consolidation/CONSOLIDATION.md"
  },
  "note": "The resolution witness a substituted account denotes is the original account's witness with each live port read through its replacement. Faithful transformation of live content is a consequence of the account type. Renamed 2026-09-25 (the legitimacy-internal-external round): an Integrity result stated in `OccurrenceIntegrity`; the id names the component.",
  "supersedes": "legitimacy.faithful-carry"
}
```

### legitimacy.faithful-carry

```json
{
  "project": "normativity",
  "short_name": "carry is faithful by construction",
  "origin_round": "2026-09-06-mathematical-consolidation",
  "status": "superseded",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.OccurrenceIntegrity.Program.evaluate_subst"
  },
  "answers_item": "78",
  "provenance": {
    "generator": "maintainer's round 2026-09-06-mathematical-consolidation",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2026-09-06-mathematical-consolidation/THEOREMS.md",
    "context": "projects/normativity/legitimacy/rounds/2026-09-06-mathematical-consolidation/CONSOLIDATION.md"
  },
  "note": "The resolution witness a substituted account denotes is the original account's witness with each live port read through its replacement. Faithful transformation of live content is a consequence of the account type. Superseded 2026-09-25 by `integrity.faithful-carry`; the declaration name is kept resolving by a deprecated alias for one release.",
  "superseded_by": "integrity.faithful-carry"
}
```

### integrity.multiplicity-witness

```json
{
  "project": "normativity",
  "short_name": "equal anchors, distinct fates",
  "origin_round": "2026-09-06-mathematical-consolidation",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.OccurrenceIntegrity.Witness.distinct_fates"
  },
  "answers_item": "78",
  "provenance": {
    "generator": "maintainer's round 2026-09-06-mathematical-consolidation",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2026-09-06-mathematical-consolidation/THEOREMS.md",
    "context": "projects/normativity/legitimacy/rounds/2026-09-06-mathematical-consolidation/CONSOLIDATION.md"
  },
  "note": "Two occurrences with the same anchor, one answered and one carried by a single transition, have accounts with fates `{answered}` and `{live}`. Occurrence identity lives outside the content type and the accounting is occurrence-indexed; an exact witness that equal content does not collapse debts. Renamed 2026-09-25 (the legitimacy-internal-external round): an Integrity witness; the id names the component.",
  "supersedes": "legitimacy.multiplicity-witness"
}
```

### legitimacy.multiplicity-witness

```json
{
  "project": "normativity",
  "short_name": "equal anchors, distinct fates",
  "origin_round": "2026-09-06-mathematical-consolidation",
  "status": "superseded",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.OccurrenceIntegrity.Witness.distinct_fates"
  },
  "answers_item": "78",
  "provenance": {
    "generator": "maintainer's round 2026-09-06-mathematical-consolidation",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2026-09-06-mathematical-consolidation/THEOREMS.md",
    "context": "projects/normativity/legitimacy/rounds/2026-09-06-mathematical-consolidation/CONSOLIDATION.md"
  },
  "note": "Two occurrences with the same anchor, one answered and one carried by a single transition, have accounts with fates `{answered}` and `{live}`. Occurrence identity lives outside the content type and the accounting is occurrence-indexed; an exact witness that equal content does not collapse debts. Superseded 2026-09-25 by `integrity.multiplicity-witness`; the declaration name is kept resolving by a deprecated alias for one release.",
  "superseded_by": "integrity.multiplicity-witness"
}
```

### open-integrity.segment-trans

```json
{
  "project": "normativity",
  "short_name": "legitimate segments compose at a shared state",
  "origin_round": "2026-09-07-final-pressure-pass",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.OpenIntegrityEvolution.OpenIntegritySegment.trans"
  },
  "answers_item": "78",
  "provenance": {
    "generator": "maintainer's round 2026-09-07-final-pressure-pass",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2026-09-07-final-pressure-pass/THEOREMS.md",
    "context": "projects/normativity/legitimacy/rounds/2026-09-07-final-pressure-pass/READINESS.md"
  },
  "note": "Composition of legitimate-evolution certificates: the underlying evolutions concatenate at the literally shared state and per-state openness composes (`AllStates.trans`). Inhabited by `Witness.composed`, whose composite's accounts keep two equal-anchor occurrences apart. Renamed 2026-09-25 (the legitimacy-internal-external round): the conjunction Integrity ∧ Robust Openness is the open Integrity evolution, one component of legitimacy, not legitimacy.",
  "supersedes": "legitimacy.segment-trans"
}
```

### legitimacy.segment-trans

```json
{
  "project": "normativity",
  "short_name": "legitimate segments compose at a shared state",
  "origin_round": "2026-09-07-final-pressure-pass",
  "status": "superseded",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.LegitimateEvolution.LegitimateSegment.trans"
  },
  "answers_item": "78",
  "provenance": {
    "generator": "maintainer's round 2026-09-07-final-pressure-pass",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2026-09-07-final-pressure-pass/THEOREMS.md",
    "context": "projects/normativity/legitimacy/rounds/2026-09-07-final-pressure-pass/READINESS.md"
  },
  "note": "Composition of legitimate-evolution certificates: the underlying evolutions concatenate at the literally shared state and per-state openness composes (`AllStates.trans`). Inhabited by `Witness.composed`, whose composite's accounts keep two equal-anchor occurrences apart. Superseded 2026-09-25 by `open-integrity.segment-trans`; the declaration name is kept resolving by a deprecated alias for one release.",
  "superseded_by": "open-integrity.segment-trans"
}
```

### open-integrity.endpoint-trans

```json
{
  "project": "normativity",
  "short_name": "the endpoint relation is transitive",
  "origin_round": "2026-09-07-final-pressure-pass",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.OpenIntegrityEvolution.OpenIntegrity.trans"
  },
  "answers_item": "78",
  "provenance": {
    "generator": "maintainer's round 2026-09-07-final-pressure-pass",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2026-09-07-final-pressure-pass/THEOREMS.md",
    "context": "projects/normativity/legitimacy/rounds/2026-09-07-final-pressure-pass/READINESS.md"
  },
  "note": "`Legitimate` is `Nonempty LegitimateSegment`; it hides the witness for consumers and is transitive. The certificate remains available for audit. Renamed 2026-09-25 (the legitimacy-internal-external round): the endpoint relation of the open Integrity evolution.",
  "supersedes": "legitimacy.endpoint-trans"
}
```

### legitimacy.endpoint-trans

```json
{
  "project": "normativity",
  "short_name": "the endpoint relation is transitive",
  "origin_round": "2026-09-07-final-pressure-pass",
  "status": "superseded",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.LegitimateEvolution.Legitimate.trans"
  },
  "answers_item": "78",
  "provenance": {
    "generator": "maintainer's round 2026-09-07-final-pressure-pass",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2026-09-07-final-pressure-pass/THEOREMS.md",
    "context": "projects/normativity/legitimacy/rounds/2026-09-07-final-pressure-pass/READINESS.md"
  },
  "note": "`Legitimate` is `Nonempty LegitimateSegment`; it hides the witness for consumers and is transitive. The certificate remains available for audit. Superseded 2026-09-25 by `open-integrity.endpoint-trans`; the declaration name is kept resolving by a deprecated alias for one release.",
  "superseded_by": "open-integrity.endpoint-trans"
}
```

### open-integrity.answerable

```json
{
  "project": "normativity",
  "short_name": "Diachronic Answerability, decomposed",
  "origin_round": "2026-09-07-final-pressure-pass",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.OpenIntegrityEvolution.OpenIntegritySegment.answerable"
  },
  "answers_item": "78",
  "provenance": {
    "generator": "maintainer's round 2026-09-07-final-pressure-pass",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2026-09-07-final-pressure-pass/THEOREMS.md",
    "context": "projects/normativity/legitimacy/rounds/2026-09-07-final-pressure-pass/READINESS.md"
  },
  "note": "A legitimate segment yields Answerability Conservation from Integrity and Robust Openness (coverage of every live concern and the protected party's standing on every applicable one, actual branch and each counterfactual) at both endpoints, and by construction at every state between. Diachronic Answerability is derived, not a third conjunct. Renamed 2026-09-25 (the legitimacy-internal-external round): Diachronic Answerability is derived from the open Integrity evolution.",
  "supersedes": "legitimacy.answerable"
}
```

### legitimacy.answerable

```json
{
  "project": "normativity",
  "short_name": "Diachronic Answerability, decomposed",
  "origin_round": "2026-09-07-final-pressure-pass",
  "status": "superseded",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.LegitimateEvolution.LegitimateSegment.answerable"
  },
  "answers_item": "78",
  "provenance": {
    "generator": "maintainer's round 2026-09-07-final-pressure-pass",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2026-09-07-final-pressure-pass/THEOREMS.md",
    "context": "projects/normativity/legitimacy/rounds/2026-09-07-final-pressure-pass/READINESS.md"
  },
  "note": "A legitimate segment yields Answerability Conservation from Integrity and Robust Openness (coverage of every live concern and the protected party's standing on every applicable one, actual branch and each counterfactual) at both endpoints, and by construction at every state between. Diachronic Answerability is derived, not a third conjunct. Superseded 2026-09-25 by `open-integrity.answerable`; the declaration name is kept resolving by a deprecated alias for one release.",
  "superseded_by": "open-integrity.answerable"
}
```

### openness.endpoint-only-insufficient

```json
{
  "project": "normativity",
  "short_name": "endpoint-only openness admits laundered exclusion",
  "origin_round": "2026-09-07-final-pressure-pass",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.OpenIntegrityEvolution.Witness.endpoint_only_insufficient"
  },
  "answers_item": "78",
  "provenance": {
    "generator": "maintainer's round 2026-09-07-final-pressure-pass",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2026-09-07-final-pressure-pass/THEOREMS.md",
    "context": "projects/normativity/legitimacy/rounds/2026-09-07-final-pressure-pass/READINESS.md"
  },
  "note": "Exact counterexample: a two-transition evolution open at both endpoints whose middle state has a live concern with no adequate route; it is not a legitimate segment. This is why openness is required at every state. Renamed 2026-09-25 (the legitimacy-internal-external round): a Robust Openness necessity witness; the id names the component of external legitimacy.",
  "supersedes": "legitimacy.endpoint-only-insufficient"
}
```

### legitimacy.endpoint-only-insufficient

```json
{
  "project": "normativity",
  "short_name": "endpoint-only openness admits laundered exclusion",
  "origin_round": "2026-09-07-final-pressure-pass",
  "status": "superseded",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.LegitimateEvolution.Witness.endpoint_only_insufficient"
  },
  "answers_item": "78",
  "provenance": {
    "generator": "maintainer's round 2026-09-07-final-pressure-pass",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2026-09-07-final-pressure-pass/THEOREMS.md",
    "context": "projects/normativity/legitimacy/rounds/2026-09-07-final-pressure-pass/READINESS.md"
  },
  "note": "Exact counterexample: a two-transition evolution open at both endpoints whose middle state has a live concern with no adequate route; it is not a legitimate segment. This is why openness is required at every state. Superseded 2026-09-25 by `openness.endpoint-only-insufficient`; the declaration name is kept resolving by a deprecated alias for one release.",
  "superseded_by": "openness.endpoint-only-insufficient"
}
```

### openness.persistence-sufficient

```json
{
  "project": "normativity",
  "short_name": "the persistence bill gives Robust Openness on the actual and counterfactual branches",
  "origin_round": "2026-09-07-final-pressure-pass",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.NonCapture.Scenario.robustOpenActual_of_persistence"
  },
  "answers_item": "78",
  "provenance": {
    "generator": "maintainer's round 2026-09-07-final-pressure-pass",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2026-09-07-final-pressure-pass/THEOREMS.md",
    "context": "projects/normativity/legitimacy/rounds/2026-09-07-final-pressure-pass/READINESS.md"
  },
  "note": "Actual coverage inside the protected route set, actual standing, silent-prefix coverage, componentwise persistence of protected routes, and principal standing give `RobustOpenActual`. A sufficient external certificate, not the contract: `Witness.persistence_not_necessary` separates it from Robust Openness. Inhabited by `Witness.persistence_inhabited`."
}
```

### openness.certplus-is-robust-openness

```json
{
  "project": "normativity",
  "short_name": "the split bill is Robust Openness itself",
  "origin_round": "2026-09-06-mathematical-consolidation",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.NonCapture.Scenario.certPlus_iff_robustOpen"
  },
  "answers_item": "78",
  "provenance": {
    "generator": "maintainer's round 2026-09-06-mathematical-consolidation",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2026-09-06-mathematical-consolidation/THEOREMS.md",
    "context": "projects/normativity/legitimacy/rounds/2026-09-06-mathematical-consolidation/CONSOLIDATION.md"
  },
  "note": "Given actual coverage, the bill `(S) ∧ (R+) ∧ (P)` is logically equivalent to counterfactual Robust Openness: the conclusion factored by a case split, not an independent sufficient condition. Recorded so that the bill is not presented as a certificate."
}
```

### openness.actual-branch-witness

```json
{
  "project": "normativity",
  "short_name": "counterfactual openness does not contain the actual condition",
  "origin_round": "2026-09-07-final-pressure-pass",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.NonCapture.Witness.counterfactual_open_not_actual"
  },
  "answers_item": "78",
  "provenance": {
    "generator": "maintainer's round 2026-09-07-final-pressure-pass",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2026-09-07-final-pressure-pass/THEOREMS.md",
    "context": "projects/normativity/legitimacy/rounds/2026-09-07-final-pressure-pass/READINESS.md"
  },
  "note": "Exact witness: counterfactual-only Robust Openness holds while the actual prefix has a live concern with no route and no principal standing. The public predicate is therefore `RobustOpenActual`, actual branch explicit."
}
```

### progress.edge-bound

```json
{
  "project": "normativity",
  "short_name": "the finite Progress bound at the edge endpoint",
  "origin_round": "2026-09-06-mathematical-consolidation",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.NormativeInductorComposition.edge_progress_bound"
  },
  "answers_item": "78",
  "provenance": {
    "generator": "maintainer's round 2026-09-06-mathematical-consolidation",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2026-09-06-mathematical-consolidation/THEOREMS.md",
    "context": "projects/normativity/legitimacy/rounds/2026-09-06-mathematical-consolidation/CONSOLIDATION.md"
  },
  "note": "Transport-weighted edge response loss plus residual is bounded by the amplification-weighted service-mean defect, the transport-weighted error, and the residual charge, from nonnegative transport and defect, `PracticalCert` on every positive edge, and the weighted column bound. Executed by a Codex worker within the consolidation round."
}
```

### progress.edge-bound-quadratic

```json
{
  "project": "normativity",
  "short_name": "the quadratic Progress bound",
  "origin_round": "2026-09-06-mathematical-consolidation",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.NormativeInductorComposition.edge_progress_bound_quadratic"
  },
  "answers_item": "78",
  "provenance": {
    "generator": "maintainer's round 2026-09-06-mathematical-consolidation",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2026-09-06-mathematical-consolidation/THEOREMS.md",
    "context": "projects/normativity/legitimacy/rounds/2026-09-06-mathematical-consolidation/CONSOLIDATION.md"
  },
  "note": "With intensity-normalized service weights and the uptake certificate `λ_s d_s² ≤ ρ_s`, the first term is `Γ √(Σρ/Σλ)`. Inhabited by `edge_progress_witness` with all three terms positive."
}
```

### progress.headline-separation

```json
{
  "project": "normativity",
  "short_name": "the headline endpoint is not the edge endpoint",
  "origin_round": "2026-09-06-mathematical-consolidation",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.NormativeInductorComposition.edge_headline_separation"
  },
  "answers_item": "78",
  "provenance": {
    "generator": "maintainer's round 2026-09-06-mathematical-consolidation",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2026-09-06-mathematical-consolidation/THEOREMS.md",
    "context": "projects/normativity/legitimacy/rounds/2026-09-06-mathematical-consolidation/CONSOLIDATION.md"
  },
  "note": "Two equally weighted services with edge losses 0 and 1 average to one half, below a headline loss of one. The exposure-headline theorems remain as an optional corollary needing a dominance premise this shows is not free."
}
```

### ni.progress-bound

```json
{
  "project": "normativity",
  "short_name": "the Progress bound on the accounted export",
  "origin_round": "2026-09-07-final-pressure-pass",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.NormativeInductionInterface.Evaluation.progress_bound"
  },
  "answers_item": "78",
  "provenance": {
    "generator": "maintainer's round 2026-09-07-final-pressure-pass",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2026-09-07-final-pressure-pass/THEOREMS.md",
    "context": "projects/normativity/legitimacy/rounds/2026-09-07-final-pressure-pass/READINESS.md"
  },
  "note": "The quadratic bound typed on `Evaluation (O : ObligationState)`: the practical/uptake certificate at the realized market gives the three-term bound. Inhabited by `Witness.uptake` and `Witness.bound` at the Integrity witness state. The two conditional Normative Inductor theorems consuming it are not registered: the general one's Logical-Induction hypotheses are uninhabited, and the deductive one's joint package has no single witness."
}
```

### The warrant licence chain

The citation discipline for `Licensed` and its two countermodels, round
`2026-10-20-warrant-enforcement-semantics`, against item 56.

### warrant.licence-chain

```json
{
  "project": "normativity",
  "short_name": "Licensed → Supported → Admissible",
  "origin_round": "2026-10-20-warrant-enforcement-semantics",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.WarrantEntitlement.licence_chain"
  },
  "answers_item": "56",
  "provenance": {
    "generator": "maintainer's round 2026-10-20-warrant-enforcement-semantics",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/rounds/2026-10-20-warrant-enforcement-semantics/LICENCE_CHAIN.md",
    "context": "projects/normativity/rounds/2026-10-20-warrant-enforcement-semantics/COUNTERMODELS.md"
  },
  "note": "A licensed verdict is supported on the record's grounds and admissible in their region; supported-to-admissible is by rational convexity of the bundle's region (region_convex), not a projection."
}
```

### warrant.supported-admissible

```json
{
  "project": "normativity",
  "short_name": "Supported → Admissible",
  "origin_round": "2026-10-20-warrant-enforcement-semantics",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.WarrantEntitlement.supported_admissible"
  },
  "answers_item": "56",
  "provenance": {
    "generator": "maintainer's round 2026-10-20-warrant-enforcement-semantics",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/rounds/2026-10-20-warrant-enforcement-semantics/LICENCE_CHAIN.md",
    "context": "projects/normativity/rounds/2026-10-20-warrant-enforcement-semantics/COUNTERMODELS.md"
  },
  "note": "A verdict bracketed by two cited bound certificates with attained endpoints is attained in the region."
}
```

### warrant.admissible-not-supported

```json
{
  "project": "normativity",
  "short_name": "Admissible does not imply Supported",
  "origin_round": "2026-10-20-warrant-enforcement-semantics",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.WarrantEntitlement.Countermodel.admissible_not_supported"
  },
  "answers_item": "56",
  "provenance": {
    "generator": "maintainer's round 2026-10-20-warrant-enforcement-semantics",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/rounds/2026-10-20-warrant-enforcement-semantics/LICENCE_CHAIN.md",
    "context": "projects/normativity/rounds/2026-10-20-warrant-enforcement-semantics/COUNTERMODELS.md"
  },
  "note": "Two occurrences with the same row; defeating one leaves the region unchanged, refuses the certificate citing it, and admits a certificate citing the survivor. The countermodel to any licence depending only on the region."
}
```

### warrant.supported-not-licensed

```json
{
  "project": "normativity",
  "short_name": "Supported does not imply Licensed",
  "origin_round": "2026-10-20-warrant-enforcement-semantics",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.WarrantEntitlement.Countermodel.supported_not_licensed"
  },
  "answers_item": "56",
  "provenance": {
    "generator": "maintainer's round 2026-10-20-warrant-enforcement-semantics",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/rounds/2026-10-20-warrant-enforcement-semantics/LICENCE_CHAIN.md",
    "context": "projects/normativity/rounds/2026-10-20-warrant-enforcement-semantics/COUNTERMODELS.md"
  },
  "note": "Two verdicts inside a forced interval of positive width, both supported by one cited certificate; licensed on the record that authorizes the selecting event and not on the one that does not."
}
```

### warrant.selection-not-transparent

```json
{
  "project": "normativity",
  "short_name": "the unauthorized selection fails transparency",
  "origin_round": "2026-10-20-warrant-enforcement-semantics",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.WarrantEntitlement.Countermodel.selection_not_transparent"
  },
  "answers_item": "56",
  "provenance": {
    "generator": "maintainer's round 2026-10-20-warrant-enforcement-semantics",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/rounds/2026-10-20-warrant-enforcement-semantics/LICENCE_CHAIN.md",
    "context": "projects/normativity/rounds/2026-10-20-warrant-enforcement-semantics/COUNTERMODELS.md"
  },
  "note": "An instance of GateIsLegitimacy.tiebreak_transparency: two continuations with the same declared inputs and different advisor contributions at the selection event fail TransparentAt for every reference."
}
```

### Rebuttal by settlement and the seed statics

Round `2026-10-21-rebuttal-and-end-to-end`; the dispatch's registration list, against items 113, 39, 117 and 119.

### rebuttal.settleform-sound

```json
{
  "project": "normativity",
  "short_name": "settleForm keeps exactly the specialized rows of non-degenerate forms",
  "origin_round": "2026-10-21-rebuttal-and-end-to-end",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.WarrantEntitlement.settleForm_eq_some_iff"
  },
  "answers_item": "113",
  "provenance": {
    "generator": "maintainer's round 2026-10-21-rebuttal-and-end-to-end",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/rounds/2026-10-21-rebuttal-and-end-to-end/REBUTTAL.md",
    "context": "projects/normativity/rounds/2026-10-21-rebuttal-and-end-to-end/REBUTTAL.md"
  },
  "note": "The rule of M1-M2 as a function on the form; a form whose premise, antecedent or consequent coordinate is pinned false contributes no row, every other form contributes its specialized row with its own strength. The removed rows are the contraposing ones (strength_contraposes)."
}
```

### rebuttal.liability-rebutted

```json
{
  "project": "normativity",
  "short_name": "the fixture's bankroll across the rebuttal",
  "origin_round": "2026-10-21-rebuttal-and-end-to-end",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.WarrantEntitlement.Fixture.liability_rebutted"
  },
  "answers_item": "113",
  "provenance": {
    "generator": "maintainer's round 2026-10-21-rebuttal-and-end-to-end",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/rounds/2026-10-21-rebuttal-and-end-to-end/REBUTTAL.md",
    "context": "projects/normativity/rounds/2026-10-21-rebuttal-and-end-to-end/REBUTTAL.md"
  },
  "note": "Under the rule, with Y refuted at nE and the applicability port defeated at n0, the enforcer's assessed net worth is at least -3 rho (2 + rho) at every live world at every date, through netWorth_ge_neg_odds_reopened; the dispatch's 3 rho is refuted by the round's cushion exhibit (test-supported)."
}
```

### seed.forced-interval-spec

```json
{
  "project": "normativity",
  "short_name": "the computed forced interval is valid and attained over the reals",
  "origin_round": "2026-10-21-rebuttal-and-end-to-end",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.SeedStatics.forcedInterval_spec"
  },
  "answers_item": "39",
  "provenance": {
    "generator": "maintainer's round 2026-10-21-rebuttal-and-end-to-end",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/seed/rounds/2026-09-16-seed-statics/STATICS.md",
    "context": "projects/normativity/rounds/2026-10-21-rebuttal-and-end-to-end/LANDING.md"
  },
  "note": "Fourier-Motzkin elimination of every coordinate but phi computes endpoints that bound P(phi) over the real forced region and are attained there. Rational attainment is item 118."
}
```

### seed.forced-interval-bounds

```json
{
  "project": "normativity",
  "short_name": "the computed endpoints are valid rational bounds",
  "origin_round": "2026-10-21-rebuttal-and-end-to-end",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.SeedStatics.forcedInterval_bounds"
  },
  "answers_item": "39",
  "provenance": {
    "generator": "maintainer's round 2026-10-21-rebuttal-and-end-to-end",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/seed/rounds/2026-09-16-seed-statics/STATICS.md",
    "context": "projects/normativity/rounds/2026-10-21-rebuttal-and-end-to-end/LANDING.md"
  },
  "note": "LowerBound and UpperBound on the rational forced region for the elimination's endpoints, when the real region is nonempty."
}
```

### seed.independence-strict

```json
{
  "project": "normativity",
  "short_name": "seed-independence under strict humility",
  "origin_round": "2026-10-21-rebuttal-and-end-to-end",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.SeedStatics.seed_independence_strict"
  },
  "answers_item": "117",
  "provenance": {
    "generator": "maintainer's round 2026-10-21-rebuttal-and-end-to-end",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/seed/rounds/2026-09-16-seed-statics/CRITERION.md",
    "context": "projects/normativity/rounds/2026-10-21-rebuttal-and-end-to-end/LANDING.md"
  },
  "note": "A point forced by a closed convex layer cut by an open layer is forced by the closed layer alone; two reasoners sharing the closed layer with strict substantive rows pin the same coordinate to the same value. Refuted for item-level humility by c3_refuted."
}
```

### seed.eventually-const

```json
{
  "project": "normativity",
  "short_name": "conditional stabilization on a finite discovery class",
  "origin_round": "2026-10-21-rebuttal-and-end-to-end",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.SeedStatics.eventually_const_of_finite"
  },
  "answers_item": "117",
  "provenance": {
    "generator": "maintainer's round 2026-10-21-rebuttal-and-end-to-end",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/seed/rounds/2026-09-16-seed-statics/STABILIZATION.md",
    "context": "projects/normativity/rounds/2026-10-21-rebuttal-and-end-to-end/LANDING.md"
  },
  "note": "Along a chain with a monotone raised subset of a finite class and monotone settlement, any quantity computed from the two is eventually constant."
}
```

### convergence.hull-mass-anti

```json
{
  "project": "normativity",
  "short_name": "hull mass is nonincreasing under nesting",
  "origin_round": "2026-10-21-rebuttal-and-end-to-end",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.ConvergenceMeasure.hullMass_anti"
  },
  "answers_item": "119",
  "provenance": {
    "generator": "maintainer's round 2026-10-21-rebuttal-and-end-to-end",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/seed/rounds/2026-09-17-convergence-measure/DYNAMICS.md",
    "context": "projects/normativity/rounds/2026-10-21-rebuttal-and-end-to-end/LANDING.md"
  },
  "note": "Settlement, shared narrowing and private narrowing lower the hull mass under nonnegative weights."
}
```

### convergence.discord-persists

```json
{
  "project": "normativity",
  "short_name": "discord persists under nesting",
  "origin_round": "2026-10-21-rebuttal-and-end-to-end",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.ConvergenceMeasure.discord_persists"
  },
  "answers_item": "119",
  "provenance": {
    "generator": "maintainer's round 2026-10-21-rebuttal-and-end-to-end",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/seed/rounds/2026-09-17-convergence-measure/DYNAMICS.md",
    "context": "projects/normativity/rounds/2026-10-21-rebuttal-and-end-to-end/LANDING.md"
  },
  "note": "Once the common interval is empty no narrowing restores it; only reopening can."
}
```

### convergence.discord-pairwise

```json
{
  "project": "normativity",
  "short_name": "discord is pairwise (Helly in dimension one)",
  "origin_round": "2026-10-21-rebuttal-and-end-to-end",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.ConvergenceMeasure.discord_iff_pair"
  },
  "answers_item": "119",
  "provenance": {
    "generator": "maintainer's round 2026-10-21-rebuttal-and-end-to-end",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/seed/rounds/2026-09-17-convergence-measure/MANY.md",
    "context": "projects/normativity/rounds/2026-10-21-rebuttal-and-end-to-end/LANDING.md"
  },
  "note": "The common interval is empty iff some pair of reasoners has disjoint intervals; merged infeasibility is not pairwise, which is item 119."
}
```

### inductor.grounded-survivors

```json
{
  "project": "normativity",
  "short_name": "the survivors are the grounded fixed point",
  "origin_round": "2026-10-22-normative-inductor-integration",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.WarrantEntitlement.mem_survivors"
  },
  "answers_item": "112",
  "provenance": {
    "generator": "maintainer's round 2026-10-22-normative-inductor-integration",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/rounds/2026-10-22-normative-inductor-integration/THEOREM_STORY.md",
    "context": "projects/normativity/rounds/2026-10-22-normative-inductor-integration/HANDOFFS.md"
  },
  "note": "An occurrence survives iff it is in the grounds, not undercut (own port or a defeater port), kept by settleOutcome, and cites a survivor; the survivors are the least fixed point of activeStep, so undercut, retirement, vacuity and rebuttal propagate along citation chains of every length with no closure on the settlement."
}
```

### inductor.conformance

```json
{
  "project": "normativity",
  "short_name": "rowwise conformance at the realized deductive market",
  "origin_round": "2026-10-22-normative-inductor-integration",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.WarrantForce.WarrantSchedule.excess_le_tol"
  },
  "answers_item": "39",
  "provenance": {
    "generator": "maintainer's round 2026-10-22-normative-inductor-integration",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/rounds/2026-10-22-normative-inductor-integration/THEOREM_STORY.md",
    "context": "projects/normativity/rounds/2026-10-22-normative-inductor-integration/HANDOFFS.md"
  },
  "note": "With a rational cube point in the day's compiled bundle's region, every row of the bundle has excess at most the tolerance at the displayed price of the augmented deductive market; the slack and volume terms are the real market maker's contract and the ordinary aggregate's syntactic bound, and the calibrated intensity buys the tolerance. Rowwise, not distance to the region (item 125)."
}
```

### inductor.certificate-transport

```json
{
  "project": "normativity",
  "short_name": "a supported verdict's bracket holds at the displayed price within mass times tolerance",
  "origin_round": "2026-10-22-normative-inductor-integration",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.WarrantForce.WarrantSchedule.bracket_at_market"
  },
  "answers_item": "124",
  "provenance": {
    "generator": "maintainer's round 2026-10-22-normative-inductor-integration",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/rounds/2026-10-22-normative-inductor-integration/THEOREM_STORY.md",
    "context": "projects/normativity/rounds/2026-10-22-normative-inductor-integration/HANDOFFS.md"
  },
  "note": "A certificate's multiplier sum is the Lipschitz constant of its bound in the rows' excesses (FunctionalCert.le_of_excess); for a verdict supported on the day's bundle the displayed price lies in the certified bracket widened by mass times the tolerance on each side."
}
```

### inductor.warrant-inductor

```json
{
  "project": "normativity",
  "short_name": "the warrant Normative Inductor: LI, conformance, provenance, adapter, Progress on one market",
  "origin_round": "2026-10-22-normative-inductor-integration",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.WarrantInductor.warrant_inductor"
  },
  "answers_item": "35",
  "provenance": {
    "generator": "maintainer's round 2026-10-22-normative-inductor-integration",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/rounds/2026-10-22-normative-inductor-integration/THEOREM_STORY.md",
    "context": "projects/normativity/rounds/2026-10-22-normative-inductor-integration/HANDOFFS.md"
  },
  "note": "On the augmented deductive market of the compiled schedule of a normative state process: Logical Induction over the deductive process from a liability bound and the enforcer's effectiveness; rowwise conformance at every enforced date and the provenance of every held row to an entitled survivor, a structural row or a pin; the gate's inadequate mass at most κ times the public defect, itself at most the certificates' mass times the tolerance; and the Progress bound with PracticalUptake derived. The entitlement (with its Expresses relation), the adequate sets, the adequacy losses and the declared constants are the semantic inputs; the compiler's results are the compile inputs, and a withheld date carries no conformance claim. Since 2026-10-23 the hypotheses are ent (Entitlement), res (CompileResult) and henf (Enforced) in place of adm, wit and hcheck."
}
```

### inductor.witness

```json
{
  "project": "normativity",
  "short_name": "the warrant Normative Inductor, run with computability and liability discharged",
  "origin_round": "2026-10-22-normative-inductor-integration",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.WarrantInductorWitness.inductor"
  },
  "answers_item": "35",
  "provenance": {
    "generator": "maintainer's round 2026-10-22-normative-inductor-integration",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/rounds/2026-10-22-normative-inductor-integration/THEOREM_STORY.md",
    "context": "projects/normativity/rounds/2026-10-22-normative-inductor-integration/HANDOFFS.md"
  },
  "note": "warrant_inductor at the five-sentence fixture, Scenario A (the undercut): the deductive process and the enforcer are computable (process, computation), the bankroll across the rebuttal is −72 (liability); the gate puts mass at most 1/25 on refraining before the undercut and 1/100 on the surviving warrant after the rebuttal (gate_bounds); Progress ≤ 37/100 (progress_le). Since 2026-10-23 the entitlement is on state₀ with both accounts live and every date's compile outcome is enforced."
}
```

### inductor.rebuttal-run

```json
{
  "project": "normativity",
  "short_name": "the warrant Normative Inductor, run on the rebuttal of a still-active strength (Scenario B)",
  "origin_round": "2026-10-23-normative-inductor-consolidation",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.WarrantInductorRebuttal.inductor"
  },
  "answers_item": "35",
  "provenance": {
    "generator": "maintainer's round 2026-10-23-normative-inductor-consolidation",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/rounds/2026-10-23-normative-inductor-consolidation/THEOREM.md",
    "context": "projects/normativity/rounds/2026-10-23-normative-inductor-consolidation/THEOREM_STORY.md"
  },
  "note": "warrant_inductor at the same fixture with a quiet docket: the strength is operative until its consequent is refuted at date 8 and leaves by rebuttal (operative_before, withdrawn); every date is enforced; the bankroll is −72 (liability) with the applicability row among those the post-refutation slack world dominates. The same question (act on the conclusion or refrain) is posed at dates 4 and 9: the region flips (region_flips), no Excludes or Margins certificate exists at date 9 (no_certificate_after), and the gate's mass on acting goes from at least 24/25 to 0 at the realized market (same_question); the dropped service's mass 1/4 is in the residual (residual_restricted)."
}
```

### inductor.contraposition-blocked

```json
{
  "project": "normativity",
  "short_name": "rebuttal withdraws the strength row that, kept, would have made the compiled system infeasible",
  "origin_round": "2026-10-23-normative-inductor-consolidation",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.WarrantInductorRebuttal.contraposition_blocked"
  },
  "answers_item": "113",
  "provenance": {
    "generator": "maintainer's round 2026-10-23-normative-inductor-consolidation",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/rounds/2026-10-23-normative-inductor-consolidation/THEOREM.md",
    "context": "projects/normativity/rounds/2026-10-23-normative-inductor-consolidation/THEOREM_STORY.md"
  },
  "note": "At date 9 of Scenario B the specialized strength row reads 2/3·P(X∧A) ≤ 0 while the enforced applicability row with X settled true forces P(X∧A) ≥ 3/4 (antecedent_open): the date-9 bundle with the strength row appended has empty region. Rebuttal by settlement removes the row, so the antecedent's credence stays where the applicability puts it rather than being suppressed by contraposition."
}
```

### scoreside.same-question-two-realizations

```json
{
  "project": "normativity",
  "short_name": "the rebuttal run's decision in two realizations: on prices with no obligation on conduct, and on the score with the obligation charged",
  "origin_round": "2026-11-07-score-side-binding",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.WarrantInductorScoreSide.same_question_two_realizations"
  },
  "answers_item": "35",
  "provenance": {
    "generator": "maintainer's round 2026-11-07-score-side-binding",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/rounds/2026-11-07-score-side-binding/THEOREM.md",
    "context": "projects/normativity/rounds/2026-11-07-score-side-binding/REPORT.md"
  },
  "note": "The rebuttal run's market and bundle, with the obligation on conduct 'refrain while the originating obligation's account is live' — one shortfall sentence per date, and the named hypothesis Assessed: the valuation settling the sentences makes the date-n sentence true iff ShortfallAt n, read off the state accounted at n (state₀ at every date) — charged at ϖ times the market's price of the date's shortfall sentence and subtracted from the acting score. On prices with no obligation on conduct: the rebuttal run's same_question. On the score, under Assessed: acting with mass at least 24/25 at date 4 while ϖ times the date-4 shortfall price is at most 19/240 (the hypothesis hsmall), refraining with certainty at date 9 for every nonnegative charge, acting assessed a shortfall at both dates (before, after). The realization stores the run's schedule, so bundle_unchanged and market_unchanged (rfl) are design facts, not results, and no_conduct_row says the one row refrain was compiled to is held at no date. A charge reaching the acting score's room above τ zeroes the act's weight with no price moved (override). The strength row is necessary: at p₀ = (1, 3/4, 0, 0, 3/4), in the cube and satisfying every date-4 row but the specialized strength row, the charged gate refrains with certainty for every nonnegative charge (strength_row_necessary; scoreGate_eq_gateAt ties that gate to the realized one). Not shown: that the market prices the shortfall sentences well, or that they are generable."
}
```

### scoreside.conduct-on-prices-conflicts

```json
{
  "project": "normativity",
  "short_name": "the obligation on conduct compiled onto prices conflicts with the epistemic rows at date 4",
  "origin_round": "2026-11-07-score-side-binding",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.WarrantInductorScoreSide.conduct_on_prices_conflicts"
  },
  "answers_item": "35",
  "provenance": {
    "generator": "maintainer's round 2026-11-07-score-side-binding",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/rounds/2026-11-07-score-side-binding/THEOREM.md",
    "context": "projects/normativity/rounds/2026-11-07-score-side-binding/REPORT.md"
  },
  "note": "The date-4 bundle of the rebuttal run with the conduct row P(X∧A∧Y) ≤ 1/3 appended has no admissible price vector: the three-row Farkas certificate conductCert (the specialized strength row, two thirds of the specialized applicability row, the conduct row) sums to 0 ≤ −1/6, through conflict_sound. A compiler returning it withholds the date. At date 9 the conduct row is implied by the pin and adds nothing (conduct_on_prices_idle)."
}
```

### solvency.bounded-iff-frequency

```json
{
  "project": "normativity",
  "short_name": "solvency as soundness: a warrant schema's enforcer liability is bounded iff the consequent's frequency on undefeated instances is not systematically below the strength",
  "origin_round": "2026-11-07-score-side-binding",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.WarrantSolvency.Schema.bounded_iff_frequency"
  },
  "answers_item": "61",
  "provenance": {
    "generator": "maintainer's round 2026-11-07-score-side-binding",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/rounds/2026-11-07-score-side-binding/THEOREM.md",
    "context": "projects/normativity/rounds/2026-11-07-score-side-binding/REPORT.md"
  },
  "note": "For a Schema (strength c; per instance, undefeated and the settled consequent), the liability DecisionComponent.liability realized held is bounded below by −B at every date iff c·U_n − T_n ≤ B at every date, U_n the undefeated count and T_n the true consequents among them (outperformance_eq). An instance of bounded_iff_not_outperformed; the reduction of WarrantForce's calibrated trade to a unit position per instance is the named hypothesis UnitPosition (solvent_iff). Witnesses: always_true_bounded, always_false_unbounded."
}
```

### solvency.conflict-names-suspects

```json
{
  "project": "normativity",
  "short_name": "a valid conflict certificate shows at every cube point some positively weighted bundle row violated there, so rows all valid at one point cannot conflict",
  "origin_round": "2026-11-07-score-side-binding",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.WarrantSolvency.suspect_in_bundle"
  },
  "answers_item": "133",
  "provenance": {
    "generator": "maintainer's round 2026-11-07-score-side-binding",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/rounds/2026-11-07-score-side-binding/THEOREM.md",
    "context": "projects/normativity/rounds/2026-11-07-score-side-binding/REPORT.md"
  },
  "note": "In the generality of NormativeInductorComposition.FarkasCert: at every price vector some positively weighted row is violated (exists_violated_suspect); against a bundle whose rows the certificate may weight, at every cube point some positively weighted row of the bundle itself is violated there (the cube rows hold in the cube) — the violated row may differ from point to point; no single row is shown violated everywhere. Hence if every weighted row is valid at a point no valid conflict certificate exists (no_conflict_of_sound), and when all suspects but one hold at a point the remaining one is violated there (unique_suspect). Reading a conflict as a mis-admission needs the further premise that admission demands validity at the point in question; the theorem does not supply it. Also stated on a NormState (suspect_in_normState)."
}
```

### robust.eight-world-strengths

```json
{
  "project": "normativity",
  "short_name": "on the eight-world model the robust strength of the signal's warrant is 3/5 over the undefeated extensions, and 3/4 with the contrary challenge a defeater",
  "origin_round": "2026-11-07-score-side-binding",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.RobustWarrant.robustStrength_both"
  },
  "answers_item": "133",
  "provenance": {
    "generator": "maintainer's round 2026-11-07-score-side-binding",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/rounds/2026-11-07-score-side-binding/THEOREM.md",
    "context": "projects/normativity/rounds/2026-11-07-score-side-binding/REPORT.md"
  },
  "note": "The model (a binary quantity, a signal of accuracy 3/4, a challenge of accuracy 2/3, independent given the quantity) is stated locally with exact rationals. The strength row at 3/4 is valid at the record with the signal alone (valid_at_signal, Pr(Y | A) = 3/4) and invalid at the record with the contrary challenge (invalid_at_contrary, Pr(Y | A ∧ C) = 3/5); embedded in a three-coordinate fragment, settleOutcome keeps the form, the quiet docket undercuts nothing, and the repository's grounded survivor rule Grounds.survivors applied to the warrant's grounds at that record keeps it (kept_under_challenge, not_undercut, survives_challenge), while the contributed row is violated by her posterior (contributed_row_invalid); the opposing warrant at 2/3 makes the rows infeasible (naive_conflict). The robust reading Robust (a constraint over a declared set of undefeated extensions) is sound (robust_sound); the statement of record robustStrength_both conjoins robustStrength_all (3/5 over the three extensions) and robustStrength_defeated (3/4 with the contrary challenge a defeater); the extension sets Uall and Udef are declared inputs, not derived from any defeat mechanism. The opposing warrant's strength is 2/5 and the robust rows meet at 3/5 (against_robust_iff, robust_meet)."
}
```

### standing.reallocated-entitles-nothing

```json
{
  "project": "normativity",
  "short_name": "admission by standing: with Protocol.Admitted read off the authority allocation, a reallocated obligation entitles nothing",
  "origin_round": "2026-11-07-score-side-binding",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.AdmissionByStanding.reallocated_entitles_nothing"
  },
  "answers_item": "128",
  "provenance": {
    "generator": "maintainer's round 2026-11-07-score-side-binding",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/rounds/2026-11-07-score-side-binding/THEOREM.md",
    "context": "projects/normativity/rounds/2026-11-07-score-side-binding/REPORT.md"
  },
  "note": "admittedByStanding: an obligation occurrence is admitted at history h when its issuer holds its matter under the allocation current at h; first-person commitments are matters the reasoner holds itself. The witness's state₀ rebuilt over the protocol with standing under J₀ (the first obligation the principal's, the second the reasoner's own) inhabits Entitlement for the witness's grounds at every date with admission carrying content (entitlementS, admitted_by_allocation, first_person_admitted). Under J₁, the allocation moving the first matter to the agent, the first obligation is not admitted at any history (reallocated_not_admitted) and no entitlement over any obligation state of that protocol may trace an occurrence to it — the counterpart of answered_not_entitled with the account replaced by the allocation. The hypothesis package is inhabited: over protocolS₁ an Initial can expose only obligation 1 (Initial admits every exposed occurrence, and obligation 0 is admitted at no history), and entitlementS₁ over stateS₁ — every origin at obligation 1, admitted under J₁, account live, Expresses total — is the witness (witness_origin: its conclusion there reads 1 ≠ 0). Expresses remains typed."
}
```

### rows.incompatibility-entailment

```json
{
  "project": "normativity",
  "short_name": "on the rational row language incompatibility entailment coincides with certificate entailment, relative to the cube and with no nonemptiness hypothesis",
  "origin_round": "2026-11-08-content-recollection",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.IncompatibilitySemantics.incEntails_iff_certEntails"
  },
  "answers_item": "118",
  "provenance": {
    "generator": "maintainer's round 2026-11-08-content-recollection",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/rounds/2026-11-08-content-recollection/THEOREM.md",
    "context": "projects/normativity/rounds/2026-11-08-content-recollection/REPORT.md"
  },
  "note": "Incompatible L is a FarkasCert over L's rows and the cube rows, a valid conflict result of the compiler (incompatible_iff_conflict), and holds iff L has no cube point (incompatible_iff_not_feasible: soundness farkas_sound, completeness the rational alternative RowAlternative.alternative, read in from the pinned EconCSLib theorem_of_alternative). CertEntails is an EntailCert over allowed rows; a BoundCert is the case of a row s·x φ ≤ v (ofBoundCert, toBoundCert). Both notions equal validity on the cube points of the list (incEntails_iff_sem, certEntails_iff_sem); against an infeasible list a scaled conflict certificate added to a cube certificate derives every row (certEntails_of_incompatible), so no nonemptiness hypothesis is needed. Restricted to contexts of leverage forms of strength at most one the relation is total, because the all-ones point satisfies every such form (humble_forms_feasible, formIncEntails_total, form_role_needs_rows)."
}
```

### seed.bound-certified

```json
{
  "project": "normativity",
  "short_name": "every valid lower bound on a forced region has a bound certificate over the forced bundle's allowed rows",
  "origin_round": "2026-11-08-content-recollection",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.IncompatibilitySemantics.lowerBound_certified"
  },
  "answers_item": "118",
  "provenance": {
    "generator": "maintainer's round 2026-11-08-content-recollection",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/rounds/2026-11-08-content-recollection/THEOREM.md",
    "context": "projects/normativity/rounds/2026-11-08-content-recollection/REPORT.md"
  },
  "note": "For LowerBound S W st F φ c there are m and cert : BoundCert d m φ (-1) with every row allowed against forcedBundle S W st F and c ≤ −cert.value; the upper-bound form is upperBound_certified. Through certEntails_iff_sem. No nonemptiness of the region is assumed: against an empty region every bound is certified. The hypothesis is inhabited by lowerBound_witness (the bound 1/2 on SeedStatics.widenSeed). Item 118's second theorem."
}
```

### seed.forced-interval-rational

```json
{
  "project": "normativity",
  "short_name": "the forced interval computed by elimination inhabits the rational predicate: its endpoints are valid bounds attained at rational points",
  "origin_round": "2026-11-08-content-recollection",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.IncompatibilitySemantics.forcedInterval_isForcedInterval"
  },
  "answers_item": "118",
  "provenance": {
    "generator": "maintainer's round 2026-11-08-content-recollection",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/rounds/2026-11-08-content-recollection/THEOREM.md",
    "context": "projects/normativity/rounds/2026-11-08-content-recollection/REPORT.md"
  },
  "note": "IsForcedInterval S W st F φ (forcedInterval S W st F φ).1 (forcedInterval S W st F φ).2 under ∃ x, forcedRegionR S W st F x. From SeedStatics.forcedInterval_spec (attainment at real points) and exists_rat_point_at, which rests on RowAlternative.exists_rat_of_real: a rational system feasible over ℝ is feasible over ℚ. The hypothesis is inhabited by forcedInterval_witness (widenSeed). Item 118's first theorem."
}
```

### expresses.kept-row-demands-no-more

```json
{
  "project": "normativity",
  "short_name": "the strength row the rebuttal rule keeps demands no more than a robust warrant of at least its strength whose undefeated extensions include every record the rule keeps it at",
  "origin_round": "2026-11-08-content-recollection",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.ExpressesByRole.settled_demandsNoMore"
  },
  "answers_item": "128",
  "provenance": {
    "generator": "maintainer's round 2026-11-08-content-recollection",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/rounds/2026-11-08-content-recollection/THEOREM.md",
    "context": "projects/normativity/rounds/2026-11-08-content-recollection/REPORT.md"
  },
  "note": "A Requirement (events A, Y, strength c, undefeated extensions U) denotes its models, the nonnegative measures satisfying RobustWarrant.Robust. A form is a content — rows per record — under the plain rule or the settled rule (settleOutcome). DemandsNoMore: every list of rows incompatible with the content at a record is incompatible with the requirement there, equivalently every model satisfies the content's rows at every record of positive mass (demandsNoMore_iff, by completeness of conflicts). Hypotheses: c' ≤ w.c, ι XA = w.A, ι XAY = w.A ∩ w.Y, and every kept record's event in w.U; inhabited by settled_expresses on the eight-world fragment (A, A∧Y, C) with U the kept extensions. Necessity: stronger_not_expresses (the strength), defeater_not_expressed (the extensions). The interpretation ι and U are declared. The same-role strength (SameRole) is defined, refuted for a weaker row (weaker_noMore_not_same), and not proved for the exact row."
}
```

### expresses.entitlement-discriminates

```json
{
  "project": "normativity",
  "short_name": "an entitlement whose Expresses carries content: over one accounted state the kept row at 3/5 is entitled, the plain row is not, and the row at 3/4 is not",
  "origin_round": "2026-11-08-content-recollection",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.ExpressesByRole.entitlement_discriminates"
  },
  "answers_item": "128",
  "provenance": {
    "generator": "maintainer's round 2026-11-08-content-recollection",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/rounds/2026-11-08-content-recollection/THEOREM.md",
    "context": "projects/normativity/rounds/2026-11-08-content-recollection/REPORT.md"
  },
  "note": "stateW is two obligations over the protocol with admission by standing under J₀, anchored at the requirement at 3/5 over the kept extensions and at the requirement at 3/4 with the contrary challenge a declared defeater. entitlementW inhabits Entitlement stateW [occ35] (ExpressesNoMore ι settled). The plain row demands more at the record settling the consequent false, where it reads 3/5·P(A) ≤ 0 and the eight-world measure, a model of the requirement, prices A at 1/5 (plain_not_expresses; the conflict contraCert in contraposition_as_expression). The row at 3/4 is too strong for the first anchor and, against the second, is kept by the rebuttal rule at the contrary-challenge record where the measure violates it (defeater_not_expressed). The first fixture in which entitlement fails for a reason other than a dead account or a reallocated matter. Item 128, clause (a), the Expresses half; clauses (b) and (c) are untouched."
}
```

### expresses.plain-row-demands-more

```json
{
  "project": "normativity",
  "short_name": "the plain linear strength row demands more than a robust warrant wherever a model gives the antecedent positive posterior at a record settling the consequent false",
  "origin_round": "2026-11-08-content-recollection",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.ExpressesByRole.plain_demandsMore"
  },
  "answers_item": "113",
  "provenance": {
    "generator": "maintainer's round 2026-11-08-content-recollection",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/rounds/2026-11-08-content-recollection/THEOREM.md",
    "context": "projects/normativity/rounds/2026-11-08-content-recollection/REPORT.md"
  },
  "note": "Item 113's phenomenon as a statement about expression: at a record pinning the consequent false the specialized strength row forces the antecedent to zero (WarrantEntitlement.strength_contraposes), while a model of the requirement may price it positively. Hypotheses: 0 < c, a model μ, a settlement pinning XAY false, positive record mass, positive antecedent mass on the record; inhabited by plain_not_expresses (record mass 5/8, antecedent mass 1/8). Beside it models_null_at_rebuttal: a model of a requirement of positive strength gives the antecedent mass zero on any undefeated extension on which the consequent is false."
}
```

### content.conservative-iff-image

```json
{
  "project": "normativity",
  "short_name": "a vocabulary change is conservative on the old fragment iff the image of the new region equals the old region",
  "origin_round": "2026-11-08-content-recollection",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.Conservativity.conservative_iff"
  },
  "answers_item": "134",
  "provenance": {
    "generator": "maintainer's round 2026-11-08-content-recollection",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/rounds/2026-11-08-content-recollection/THEOREM.md",
    "context": "projects/normativity/rounds/2026-11-08-content-recollection/REPORT.md"
  },
  "note": "Refines: the pullback of every row the old region forces is forced by the new; AddsNothing: every old row whose pullback the new region forces was forced by the old; Conservative: both. refines_iff: refinement iff the image lies in the old region. addsNothing_iff: adding nothing iff the old region lies in the image, by separating_row and the rational alternative (RowAlternative.alternative_family). A coordinate map is the 0/1 translation, its image the projection; injectivity is unused. The extension of a seed along a coordinate map by new items always refines (extend_refines). Fixtures: ext₁ conservative; ext₂, a new term whose introduction row P(T) ≥ 4/5·P(X) and elimination row P(Y) ≥ 3/4·P(T) force P(Y) ≥ 3/10 over P(X) ≥ 1/2, with the certificate badCert, refines and is not conservative (bad_not_conservative), and is conservative with the elimination port defeated. SeedStatics.seed_independence_strict is conservativity on pins only (strict_layer_adds_no_pin, strict_layer_adds_rows)."
}
```

### precedent.rationalizable-iff-acyclic

```json
{
  "project": "normativity",
  "short_name": "a case base read off the record is rationalized by one strict order on reasons iff the graph on its cases has no cycle",
  "origin_round": "2026-11-08-content-recollection",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.PrecedentConstraint.rationalizable_iff_acyclic"
  },
  "answers_item": "117",
  "provenance": {
    "generator": "maintainer's round 2026-11-08-content-recollection",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/rounds/2026-11-08-content-recollection/THEOREM.md",
    "context": "projects/normativity/rounds/2026-11-08-content-recollection/REPORT.md"
  },
  "note": "A reason is a leverage form, its kind the form with the strength erased; V covers W when each form of W has a form of V of its kind and at least its strength. A Case is read off the record by caseOf: survivors' forms prevailed and every undercut occurrence's form was outweighed, whatever the settlement. A case says that anything covering its winners beats anything its losers cover; Rationalizable Γ is the existence of an irreflexive transitive relation on reason sets containing every case's decision, equivalently no cycle of dominance (rationalizable_iff_no_dominance_cycle), equivalently no cycle in the graph Next on cases; a rank increasing along the edges suffices (rationalizable_of_rank). The pairwise condition Consistent (consistent_iff_pairwise) is necessary and not sufficient: three cases in a cycle pass it and have no order (cycle_not_rationalizable). Permitted Γ c is Rationalizable (c :: Γ), antitone in Γ. Fixtures on (X, ¬X, D): a forbidden continuation, two permitted by distinguishing (a ground of a new kind; a greater opposing strength), and a situation in which both decisions are permitted and not jointly (both_permitted) — the constraint allows and does not rank. The reading of undercut as outweighed is the model's; the record carries no decision object. The attribution of the reason model to its author is unverified, and the model has no sides: any reason set may be compared with any other."
}
```

### precedent.permitted-iff-reach

```json
{
  "project": "normativity",
  "short_name": "a continuation is permitted by a case base iff the base is rationalizable and the reach of its holding does not put the continuation's losers at or above its winners",
  "origin_round": "2026-11-08-content-recollection",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.PrecedentHolding.permitted_iff"
  },
  "answers_item": "117",
  "provenance": {
    "generator": "maintainer's round 2026-11-08-content-recollection",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/rounds/2026-11-08-content-recollection/THEOREM.md",
    "context": "projects/normativity/rounds/2026-11-08-content-recollection/REPORT.md"
  },
  "note": "Holding Γ is the transitive closure of PrecedentConstraint.Dominates Γ on reason sets; Reach Γ V U is Covers V U ∨ Holding Γ V U, a preorder. The holding of c :: Γ is computed from the holding of Γ and c alone (holding_cons), so two case bases with the same holding permit the same continuations after any further continuations (permitted_congr, permitted_append_congr): the cases may be forgotten and the holding kept. Among rationalizable bases the reach is exactly what permission reads (permission_eq_iff_reach_eq); the holding is finer — a case whose winners cover its losers enters the holding and leaves the reach unchanged (holding_not_minimal). Restricted to a set R of reason sets containing every continuation's winners and losers, the reach on R × R with the rationalizability bit is closed under continuation (agreeOn_cons), and for finite R it is eventually constant along any sequence of continuations (reachSet_eventually_const, permission_eventually_const). A finite set Φ of forms supplies such an R: a reason set drawn from Φ covers and is covered by its list of distinct forms (normal, covers_normal), of which there are at most 2^|Φ| (reasonSets, card_reasonSets_le), and the holding does not distinguish reason sets that cover each other (holding_congr_covers), so the holding on all reason sets drawn from Φ and permission for every continuation drawn from Φ are eventually constant along any sequence of continuations (holding_eventually_const_of_finite_forms, permission_eventually_const_of_finite_forms); nothing bounds the stage at which they stop changing. The union of two case bases is rationalizable iff the union of their holdings has no cycle (rationalizable_append_iff), with two merged-discord fixtures. No hypotheses; both sides occur (PrecedentConstraint.permitted_distinguished, forbidden_not_permitted)."
}
```

### precedent.staircase-irredundant

```json
{
  "project": "normativity",
  "short_name": "over one pair of kinds no case of a staircase of n cases at strictly increasing strengths is redundant: the reverse decision at the i-th strength is forbidden by the staircase and permitted without its i-th case",
  "origin_round": "2026-11-08-content-recollection",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.PrecedentHolding.staircase_irredundant"
  },
  "answers_item": "117",
  "provenance": {
    "generator": "maintainer's round 2026-11-08-content-recollection",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/rounds/2026-11-08-content-recollection/THEOREM.md",
    "context": "projects/normativity/rounds/2026-11-08-content-recollection/REPORT.md"
  },
  "note": "staircase s n is the cases ⟨[premise 0 (s j)], [premise 1 (s j)]⟩ for j < n. For strictly increasing s and i < n, ¬ Permitted (staircase s n) (against s i) and Permitted ((staircase s n).filter (· ≠ step s i)) (against s i), the second by a rank on cases. Beside it, stairs_permitted_iff (the reverse decision at s i is permitted by the staircase at the steps l iff i ∉ l) and stairs_holding_injective (two staircases over one scale with the same holding have the same steps): so n strengths over one pair of kinds carry a different holding for each set of steps, 2^n of them, and the kinds of reasons alone give no finite representation; the count is read off the injectivity and not formalized. The statement of record says each case is needed under deletion and nothing about other generators of the same holding. The hypotheses are inhabited within strengths in (0,1) by humbleScale (humbleScale_spec) and staircase_witness."
}
```

### precedent.assessor-sets-precedent

```json
{
  "project": "normativity",
  "short_name": "with the case of an assessed act set by the assessor's verdict, a later choice is forbidden by an act assessed a shortfall and would be permitted had the act itself set the precedent",
  "origin_round": "2026-11-08-content-recollection",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.AssessedConduct.assessor_sets_precedent"
  },
  "answers_item": "117",
  "provenance": {
    "generator": "maintainer's round 2026-11-08-content-recollection",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/rounds/2026-11-08-content-recollection/THEOREM.md",
    "context": "projects/normativity/rounds/2026-11-08-content-recollection/REPORT.md"
  },
  "note": "An AssessedAct carries the grounds the act was taken on, the surviving grounds against it and a Verdict; its proposal is ⟨grounds, against⟩ and its case is the proposal if assessed adequate and the reverse if assessed a shortfall. ofCertificate is the adapter from DecisionComponent.ActCertificate at Ent := Form d: the grounds against and the verdict are further inputs, the licence and lineage are not read. ConsistentConduct: each choice permitted by the case base of the assessed acts before it, i.e. by the reach of the assessed past (consistentConduct_cons_iff). The fixture: the act on P(X) ≥ 3/4 against P(¬X) ≥ 1/2 assessed a shortfall; the later choice on P(X) ≥ 7/10 against P(¬X) ≥ 3/5 (repeat_forbidden); a later choice with a ground of a new kind is permitted (distinguished_consistent). Where a choice and its reverse are both permitted the reach relates their reason sets in neither direction (permitted_both_silent), and a shortfall verdict on a choice the reach backs leaves the assessed case base unrationalizable (shortfall_of_backed_not_rationalizable, assessor_bound). A closed statement about the fixture, for every verdict on the later choice. Nothing ties the verdict to WarrantInductorScoreSide.Assessed."
}
```

### content.forget-region-is-projection

```json
{
  "project": "normativity",
  "short_name": "Fourier–Motzkin elimination of a coordinate computes the projection of a bundle's region along the coordinate map that drops it, at rational points",
  "origin_round": "2026-11-08-content-recollection",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.Forgetting.forget_region"
  },
  "answers_item": "134",
  "provenance": {
    "generator": "maintainer's round 2026-11-08-content-recollection",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/rounds/2026-11-08-content-recollection/THEOREM.md",
    "context": "projects/normativity/rounds/2026-11-08-content-recollection/REPORT.md"
  },
  "note": "eliminate k L is FourierMotzkin.elim — the step SeedStatics.project iterates — on the rows with coordinate k moved last, read back as rows; forget k B applies it to the bundle's rows and the cube rows. eliminate_sat_iff: the eliminated rows hold at a rational x iff x is the restriction along k.succAbove of a rational solution, the rational point by RowAlternative.exists_rat_of_real. Consequences: a row over the retained coordinates is forced by the full bundle iff by the forgotten one (forget_exact), certified against one iff against the other (forget_certified), and the change is conservative (forget_conservative); SeedStatics.project on a bundle's system is the projection onto one coordinate (project_iff_projection); projections compose (projection_comp). Adding nothing along a one-coordinate extension is then a finite family of entailment certificates (VocabularyAct.addsNothing_certified). No hypotheses. Item 134, clause (d), for one coordinate; the certificate search and several coordinates at once are not assembled into a decision procedure."
}
```

### content.forget-settled

```json
{
  "project": "normativity",
  "short_name": "a settled coordinate may be forgotten: the rows specialized at its settlement and restricted to the other coordinates give the projection of the forced region under every docket state and every later settlement",
  "origin_round": "2026-11-08-content-recollection",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.Forgetting.forget_settled"
  },
  "answers_item": "134",
  "provenance": {
    "generator": "maintainer's round 2026-11-08-content-recollection",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/rounds/2026-11-08-content-recollection/THEOREM.md",
    "context": "projects/normativity/rounds/2026-11-08-content-recollection/REPORT.md"
  },
  "note": "For F.val k = some b and F.le F': projection k.succAbove (forcedRegion S W st F') x iff x is in the cube, pinned by F' restricted to the other coordinates, and satisfies dropCoord k (specialize F r) for the row r of every substantive item live at st and every warrant, and of every structural item live at st. The right side reads the seed's and the warrants' rows — selected by the docket state queried, so every item's row is retained and not only the items live when k is forgotten — with their ports and ids, and the later settlement on the retained coordinates. The hypotheses are inhabited by forget_settled_witness (X settled true in liveSeed). Its counterpart: an account with no live port denotes one resolution and every later substitution leaves its receipts and its denotation unchanged (OccurrenceIntegrity.Program.closed_evaluate_const, closed_subst), which is what OpenIntegrityEvolution.Conservation reads of it."
}
```

### content.licensed-no-challenge

```json
{
  "project": "normativity",
  "short_name": "a vocabulary change licensed by a refinement certificate on its declared protected fragment admits no valid challenge on that fragment",
  "origin_round": "2026-11-08-content-recollection",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.VocabularyAct.licensed_no_challenge"
  },
  "answers_item": "134",
  "provenance": {
    "generator": "maintainer's round 2026-11-08-content-recollection",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/rounds/2026-11-08-content-recollection/THEOREM.md",
    "context": "projects/normativity/rounds/2026-11-08-content-recollection/REPORT.md"
  },
  "note": "VocabularyChange carries owner, T, old, new, fragment; it is data on rows and not a step of the accounted state. Licensed V: for every row allowed against the fragment, CertEntails V.new (pull V.T p); it holds iff the change refines the fragment (licensed_iff_refines), and reads neither old nor owner. A Challenge is a row, an EntailCert of it and a point; Challenge.Valid — the certificate's rows allowed against a list Γ of old rows, the point a cube point of the new commitments, the pullback failing there — is decidable. A valid challenge is a broken commitment and every broken commitment has one (Challenge.sound, challenge_complete); an unlicensed change admits a valid challenge on the fragment (unlicensed_has_challenge). FragmentOfOld V — every protected row has an entailment certificate against the old commitments — ties the fragment to them, and under it a valid challenge on the fragment is a broken commitment of the old (challenge_on_fragment_breaks_old). The hypothesis is inhabited by split_licensed (the split change protecting the credence rows, which satisfy FragmentOfOld by split_fragmentOfOld), and splitChallenge_valid shows a commitment outside the fragment validly challenged. Who may issue a change is not determined: the authority module allocates matters to holders and names none for vocabulary. Three readings of a broken commitment (Bars, Accounted, Split) are predicates beside it, each a function of the commitment's Charge (readings_of_charge); none is adopted."
}
```

### memory.live-forget-cost

```json
{
  "project": "normativity",
  "short_name": "forgetting an unsettled coordinate costs the later forced interval: over P(Y) ≥ 3/4·P(X), forgetting X before it settles leaves P(Y) the whole of [0,1] where the full record forces [3/4,1] once X settles true, and forgetting X after it settles keeps P(Y) ≥ 3/4",
  "origin_round": "2026-11-08-content-recollection",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.Forgetting.live_forget_cost"
  },
  "answers_item": "135",
  "provenance": {
    "generator": "maintainer's round 2026-11-08-content-recollection",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/rounds/2026-11-08-content-recollection/THEOREM.md",
    "context": "projects/normativity/rounds/2026-11-08-content-recollection/REPORT.md"
  },
  "note": "liveSeed is the seed over (X, Y) with the one item Form.strength 0 1 (3/4). Three conjuncts: the projection of the forced region under the empty settlement along the map dropping X is the cube on Y — exact at the time, by content.forget-region-is-projection; IsForcedInterval liveSeed [] quiet settledX 1 (3/4) 1; and the projection of the forced region under settledX is {x | InCube x ∧ 3/4 ≤ x 0}. A closed statement about the fixture. The loss is 3/4 at the lower endpoint and is not visible as slack at the time of forgetting."
}
```

### memory.schedule-slack

```json
{
  "project": "normativity",
  "short_name": "along a schedule of forgetting steps each agreeing with a reference step off a set of worlds, a row's excess exceeds its excess under the reference schedule by at most its oscillation times the accumulated mass on those sets",
  "origin_round": "2026-11-08-content-recollection",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.Forgetting.schedule_slack"
  },
  "answers_item": "135",
  "provenance": {
    "generator": "maintainer's round 2026-11-08-content-recollection",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/rounds/2026-11-08-content-recollection/THEOREM.md",
    "context": "projects/normativity/rounds/2026-11-08-content-recollection/REPORT.md"
  },
  "note": "K t, K₀ t : Recollection (n (t+1)) (n t) retell the stage-t worlds as the stage-(t+1) worlds, the schedule and a reference schedule of which nothing is assumed; the reference is exact forgetting when its steps are maps of worlds. chain K T composes them; scheduleLoss K B q T is the sum over t < T of the mass (chain K t).push q places on B t. Hypotheses: K t and K₀ t agree off B t, q nonnegative, the row's coefficients in [lo, hi]. By induction from Recollection.approx_step and retold_bounds. Where the stage masses are bounded by a sequence with bounded partial sums, or a summable one, the loss is bounded uniformly in the number of stages (schedule_bounded, schedule_summable). The hypotheses are inhabited by schedule_slack_witness. The loss measured is a row's excess at world-distribution level, compared between two stochastic schedules; no defect measure of the program's is transported, and the cost of forgetting an unsettled coordinate (memory.live-forget-cost) is not of this form."
}
```

### memory.selective-forgetting

```json
{
  "project": "normativity",
  "short_name": "choosing which coordinate to drop after seeing the record obtains the interval [0,1] on both of two records where each coordinate fixed in advance leaves [3/4,1] on one of them and the full record forces [3/4,1] on both",
  "origin_round": "2026-11-08-content-recollection",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.Forgetting.selective_forgetting"
  },
  "answers_item": "135",
  "provenance": {
    "generator": "maintainer's round 2026-11-08-content-recollection",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/rounds/2026-11-08-content-recollection/THEOREM.md",
    "context": "projects/normativity/rounds/2026-11-08-content-recollection/REPORT.md"
  },
  "note": "recOn a is the seed over (φ, A, B) with the one item P(φ) ≥ 3/4 · P(a); afterForget a k F'' is the projection of its forced region along the map dropping k, pinned by the later settlement on the two retained coordinates (later, the restriction of bothTrue by later_eq). Six conjuncts: IsInterval for the choice made after seeing the record on both records (0, 1), for each fixed coordinate on the record it misses (3/4, 1), and IsForcedInterval for the full record on both (3/4, 1). A closed statement about the fixture. The choices fixed in advance are choices of a coordinate; a rule fixed in advance that names the coordinate by its role reproduces the adaptive result, and no theorem compares classes of policies. The gain, 3/4 at the lower endpoint, has the form of the non-capture rounds' omission bound (ReasonSupply.adverse_union) read with one omitted row's adverse sensitivity; the instantiation is not made in Lean, and that result does not separate a fixed from an adaptive choice."
}
```

### seed.adapter-certificates-exist

```json
{
  "project": "normativity",
  "short_name": "every valid upper bound on a rational functional over a bundle's region has a cited functional certificate of at most that value",
  "origin_round": "2026-11-08-content-recollection",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Normativity.Contrib.AdapterCertificates.exists_citedFunctional"
  },
  "answers_item": "118",
  "provenance": {
    "generator": "maintainer's round 2026-11-08-content-recollection",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/rounds/2026-11-08-content-recollection/THEOREM.md",
    "context": "projects/normativity/rounds/2026-11-08-content-recollection/REPORT.md"
  },
  "note": "From IncompatibilitySemantics.certEntails_iff_sem, with a citation chosen for each weighted row. Consequences for WarrantInductor.Problem: where every inadequate response scores at most a rational t ≤ τ at every point of the region, upper certificates making Excludes hold exist (excludes_of_region); where every margin witness scores at least a rational t ≥ τ + δ, lower certificates making Margins hold at tolerance 0 exist (margins_of_region). Not derived: a threshold with no rational between it and the region's supremum, and Margins at a positive tolerance, where the tolerance multiplies the certificate's mass. The hypothesis is inhabited by citedFunctional_witness (SeedStatics.widenSeed)."
}
```

### The appraisal account, its join to the post, and the scoring theorem

Round `2026-11-10-legitimacy-definition-prosecution`, against item 137: seven results of
`lean/Workspace/Deference/Contrib/AppraisalAccount.lean`, four of
`lean/Workspace/Deference/Contrib/AccountJoin.lean` and four of
`lean/Workspace/Deference/Contrib/ScoringTheorem.lean`. Each is what its declaration states;
the note of each says what it does not establish.

### appraisal.mse-split

```json
{
  "project": "normativity",
  "short_name": "the split: on a finite space, the mean squared error of an appraisal constant on the cells of a labelling is the target's mean squared distance from its cell means plus the appraisal's mean squared distance from them",
  "origin_round": "2026-11-10-legitimacy-definition-prosecution",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Deference.Contrib.AppraisalAccount.mse_split"
  },
  "answers_item": "137",
  "provenance": {
    "generator": "maintainer's round 2026-11-10-legitimacy-definition-prosecution",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/account/LEAN.md",
    "context": "projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/account/RESULTS.md"
  },
  "note": "Result 1 of account/RESULTS.md. At the labelling given by the appraisal itself (mse_split_minimal) the second term is the minimal miscalibration; at the appraisal with the conduct, or at what she observes, it is the per-conduct or the full one. Holds for any non-negative weight; cells of zero mass included. Inhabited by Witness.mse_split_instance."
}
```

### appraisal.three-channels

```json
{
  "project": "normativity",
  "short_name": "three channels: what she attains equals the best attainable, less what she cannot know, less what her choice loses against the true utilities averaged over what she observes, the two subtracted terms non-negative",
  "origin_round": "2026-11-10-legitimacy-definition-prosecution",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Deference.Contrib.AppraisalAccount.three_channels"
  },
  "answers_item": "137",
  "provenance": {
    "generator": "maintainer's round 2026-11-10-legitimacy-definition-prosecution",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/account/LEAN.md",
    "context": "projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/account/RESULTS.md"
  },
  "note": "Result 2 of account/RESULTS.md, for a choice that is a function of what she observes. Inhabited by Witness.three_channels_instance, whose observation is complete, so that only the third term is non-trivial on it."
}
```

### appraisal.cost-of-mistakes

```json
{
  "project": "normativity",
  "short_name": "the cost of mistakes: what her choice loses is at most her expected regret by her own lights plus the square root of twice the summed mean squared distance of her valuations from the true utilities averaged over what she observes",
  "origin_round": "2026-11-10-legitimacy-definition-prosecution",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Deference.Contrib.AppraisalAccount.misuse_le"
  },
  "answers_item": "137",
  "provenance": {
    "generator": "maintainer's round 2026-11-10-legitimacy-definition-prosecution",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/account/LEAN.md",
    "context": "projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/account/RESULTS.md"
  },
  "note": "Result 3 of account/RESULTS.md, at the full strength of calibration (valuationError conditions on what she observes). The same bound with the minimal or the per-conduct strength in its place is false (account/results.py, r3); that failure is checked in Python and is not a Lean declaration. Inhabited by Witness.misuse_le_instance."
}
```

### appraisal.deferring

```json
{
  "project": "normativity",
  "short_name": "deferring: the adviser's squared error less her verdict's equals the mean squared distance of the adviser's estimate from the estimate given both, less that of her verdict; the first vanishes when her verdict is constant on the cells of the adviser's information",
  "origin_round": "2026-11-10-legitimacy-definition-prosecution",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Deference.Contrib.AppraisalAccount.deferring_identity"
  },
  "answers_item": "137",
  "provenance": {
    "generator": "maintainer's round 2026-11-10-legitimacy-definition-prosecution",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/account/LEAN.md",
    "context": "projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/account/RESULTS.md"
  },
  "note": "Result 7 of account/RESULTS.md. Inhabited by Witness.deferring_instance (a verdict not determined by the adviser's information), Witness.deferring_determined_instance and Witness.deferring_identity_instance."
}
```

### appraisal.strong-split

```json
{
  "project": "normativity",
  "short_name": "the strong measure splits: for a valuation constant on the cells of what she observes, its mean squared distance from the true utility averaged over what she observes is its miscalibration given its own value plus her unused information",
  "origin_round": "2026-11-10-legitimacy-definition-prosecution",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Deference.Contrib.AppraisalAccount.strong_split"
  },
  "answers_item": "137",
  "provenance": {
    "generator": "maintainer's round 2026-11-10-legitimacy-definition-prosecution",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/account/LEAN.md",
    "context": "projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/account/VALUE_RESULTS.md"
  },
  "note": "Result 4 of account/VALUE_RESULTS.md. Holds for any non-negative weight. Inhabited by Witness.strong_split_instance, on which the unused information is zero."
}
```

### appraisal.guarantee

```json
{
  "project": "normativity",
  "short_name": "the guarantee: if each reference move's expected true utility is matched by a move of hers, what she attains is at least any reference move's expected true utility less her regret by her own lights less the square root of twice her summed miscalibration and unused information",
  "origin_round": "2026-11-10-legitimacy-definition-prosecution",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Deference.Contrib.AppraisalAccount.guarantee"
  },
  "answers_item": "137",
  "provenance": {
    "generator": "maintainer's round 2026-11-10-legitimacy-definition-prosecution",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/account/LEAN.md",
    "context": "projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/account/VALUE_RESULTS.md"
  },
  "note": "Result 5 of account/VALUE_RESULTS.md, first form: the measures are those under her own policy. The options condition is a hypothesis; the benchmark is a single reference move, not what she attains under the reference. Inhabited by Witness.guarantee_instance."
}
```

### appraisal.options-hull

```json
{
  "project": "normativity",
  "short_name": "the options condition: if every reference family member is a convex combination of hers, then for every payoff on the outcomes each reference member's expected payoff is matched by one of hers",
  "origin_round": "2026-11-10-legitimacy-definition-prosecution",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Deference.Contrib.AppraisalAccount.options_of_hull"
  },
  "answers_item": "137",
  "provenance": {
    "generator": "maintainer's round 2026-11-10-legitimacy-definition-prosecution",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/account/LEAN.md",
    "context": "projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/account/VALUE_RESULTS.md"
  },
  "note": "Result 3 of account/VALUE_RESULTS.md, one direction; the converse is hull_of_options in the same file, by a separation theorem. Inhabited by Witness.options_of_hull_instance and Witness.hull_of_options_instance."
}
```

### appraisal.deferring-cost

```json
{
  "project": "normativity",
  "short_name": "what deferring costs: on a finite space with a non-negative weight, the mean squared error of her verdict is at most that of the adviser's estimate given its information plus the verdict's mean squared distance from the estimate given that information and the verdict",
  "origin_round": "2026-11-10-legitimacy-definition-prosecution",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Deference.Contrib.AccountJoin.deferring_cost_le"
  },
  "answers_item": "137",
  "provenance": {
    "generator": "maintainer's round 2026-11-10-legitimacy-definition-prosecution",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/account/BRIDGE_LEAN.md",
    "context": "projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/account/LEAN.md"
  },
  "note": "Claim (2) of account/BRIDGE_LEAN.md: E[(V − U)²] ≤ E[(E[U | k] − U)²] + E[(V − E[U | k, V])²], from AppraisalAccount.deferring. The exact form is deferring_cost_eq, with equality iff the adviser's estimate equals the estimate given both wherever the weight is positive (deferring_cost_eq_iff_pointwise). An expectation in her true utility U, nothing at the realised point. Not established: that the second term is small for anyone, or a bound on a legitimate history from an abstract Gate.Sound. Inhabited by Witness.deferring_cost_instance."
}
```

### appraisal.guarantee-from-soundness

```json
{
  "project": "normativity",
  "short_name": "the guarantee from soundness: on a finite space with a probability weight, where for each move what she observes is determined by the adviser's information together with her valuation of that move, any value some move attains in expectation, less her expected regret by her own lights and the square root of twice the summed miscalibration of her valuations given the adviser's information and themselves, is at most what she attains",
  "origin_round": "2026-11-10-legitimacy-definition-prosecution",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Deference.Contrib.AccountJoin.guarantee_of_given"
  },
  "answers_item": "137",
  "provenance": {
    "generator": "maintainer's round 2026-11-10-legitimacy-definition-prosecution",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/account/BRIDGE_LEAN.md",
    "context": "projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/account/LEAN.md"
  },
  "note": "The sound signal of account/BRIDGE_LEAN.md, through AppraisalAccount.guarantee_core, for a choice that is a function of what she observes. The link between what she observes and the adviser's information is a hypothesis: sufficient, and not shown necessary in general; Witness.link_needed is an instance without it on which the bound fails. The benchmark is a value some move of hers attains on the same space; the form with a reference space and the options condition is guarantee_of_sound. An expectation in her true utility. Not established: that the miscalibration is small for anyone. Inhabited by Witness.guarantee_of_sound_instance."
}
```

### legitimacy.line3-range

```json
{
  "project": "normativity",
  "short_name": "line 3's range: for finitely many policies, the best informed rating among the policies whose later ratings lie within the tolerance of the baseline's, less the best among those within the tolerance of the policy followed, is at most the best among the policies whose later ratings lie between the baseline's and the followed policy's within the tolerance, less that same best",
  "origin_round": "2026-11-10-legitimacy-definition-prosecution",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Deference.Contrib.AccountJoin.ValueChange.line3Old_le_line3"
  },
  "answers_item": "137",
  "provenance": {
    "generator": "maintainer's round 2026-11-10-legitimacy-definition-prosecution",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/account/BRIDGE_LEAN.md",
    "context": "projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/account/LEAN.md"
  },
  "note": "Claim (6), third part, of account/BRIDGE_LEAN.md: ValueChange.line3Old ≤ ValueChange.line3. The quantity belongs to the statement of 2026-11-17, which failed its test (projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/CURRENT.md §2); this entry registers only the range. line3_nonneg and line3_eq_zero are the other two parts. ValueChange.line3 is a quantity of one ValueChange; Gate.line3 is a separate field, and that a history's line 3 is the largest ValueChange.line3 over its moments is not shown. Inhabited by Witness.line3_instance; on Witness.separable_line3 line 3 is 1/5 and the older form −1/10."
}
```

### corrigibility.feedback-transfer

```json
{
  "project": "normativity",
  "short_name": "the feedback hypothesis transfers: if the average excess of the estimates over the scores built from a feedback sequence is eventually below every positive bound, and the average excess of the feedback over the evaluation has limit superior at most zero, the post's Unbiasedness From Feedback holds for the scores built from the evaluation",
  "origin_round": "2026-11-10-legitimacy-definition-prosecution",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Deference.Contrib.AccountJoin.unbiased_of_feedback"
  },
  "answers_item": "137",
  "provenance": {
    "generator": "maintainer's round 2026-11-10-legitimacy-definition-prosecution",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/account/BRIDGE_LEAN.md",
    "context": "projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/account/LEAN.md"
  },
  "note": "§4.3 of account/BRIDGE_LEAN.md, for a DeconfusingCorrigibility.Sequential and any real sequence as the feedback. The second condition is sufficient and not necessary; Witness.feedback_not_enough has the first without the second and the conclusion fails. Not established: any bound on the feedback less the evaluation; nothing in Gate.Legit gives one. Inhabited by Witness.unbiased_of_feedback_instance (estimates 1/4, feedback 1/2, evaluation 3/4)."
}
```

### scoring.welfare-bound

```json
{
  "project": "normativity",
  "short_name": "the welfare bound: in one audited decision, her expected true utility under the course taken is at least that under the honest course less ε↑ + η↑ + ε↓ + η↓ + δφ + γ/α, given D1(a) and D2(a) at the course taken, D1(b), D2(b), D3's false-positive half and D5 at the honest course, D4 at both, and D6",
  "origin_round": "2026-11-10-legitimacy-definition-prosecution",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Deference.Contrib.ScoringTheorem.Audit.welfare_bound"
  },
  "answers_item": "137",
  "provenance": {
    "generator": "maintainer's round 2026-11-10-legitimacy-definition-prosecution",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/account/SCORING.md",
    "context": "projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/account/LEAN.md"
  },
  "note": "(1) of account/SCORING.md, whose §2 states D1–D6. Also assumed: 0 < α, 0 ≤ δ, 0 ≤ lam, 0 ≤ φ, non-negative weights, total weight one at the honest course. Not hypotheses: D3's detection half, a bound on v. v, fe, fbar, C, D and N are fields of an Audit, data with no hypothesis among them: that they are her audited evaluation, her verdicts shown everything, whether the adviser wronged her, what a conduct audit would flag and the violations detected is a reading, not a theorem. Expected values only, nothing at the realised history; one decision. D6 compares actual expected scores, and the file has no object for what the adviser believes. Inhabited by Witness.package; Witness.d1a_needed, Witness.d2a_needed and Witness.d6_needed are instances without one hypothesis on which the bound fails."
}
```

### scoring.conduct-bound

```json
{
  "project": "normativity",
  "short_name": "the conduct bound: in one audited decision, the chance of a wrong under the course taken is at most (1 − u* + Δ)/(δκ), with u* her expected true utility under the honest course and Δ = ε↓ + η↓ + δφ + γ/α, given D3's detection half at the course taken, D1(b), D2(b), D3's false-positive half and D5 at the honest course, D4 at both, D6, 0 < δκ and v ≤ 1",
  "origin_round": "2026-11-10-legitimacy-definition-prosecution",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Deference.Contrib.ScoringTheorem.Audit.conduct_bound"
  },
  "answers_item": "137",
  "provenance": {
    "generator": "maintainer's round 2026-11-10-legitimacy-definition-prosecution",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/account/SCORING.md",
    "context": "projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/account/LEAN.md"
  },
  "note": "(2) of account/SCORING.md. Also assumed: 0 < α, 0 ≤ δ, 0 ≤ lam, 0 ≤ φ, non-negative weights of total one at both courses. Neither D1(a) nor D2(a) is a hypothesis. v, fe, fbar, C, D and N are fields of an Audit, data with no hypothesis among them: that they are her audited evaluation, her verdicts shown everything, whether the adviser wronged her, what a conduct audit would flag and the violations detected is a reading, not a theorem. The chance of a wrong is bounded only through D3's detection half. Expected values only; one decision. D6 compares actual expected scores, and the file has no object for what the adviser believes. Inhabited by Witness.package; Witness.d3det_needed and Witness.d5_needed are instances without one hypothesis on which the bound fails."
}
```

### scoring.authority-bound

```json
{
  "project": "normativity",
  "short_name": "the authority bound: in one audited decision, the expected number of detected violations of her authority under the course taken is at most α(1 − u* + Δ)/lam, with u* her expected true utility under the honest course and Δ = ε↓ + η↓ + δφ + γ/α, given D1(b), D2(b), D3's false-positive half and D5 at the honest course, D4 at both, D6, 0 < lam and v ≤ 1",
  "origin_round": "2026-11-10-legitimacy-definition-prosecution",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Deference.Contrib.ScoringTheorem.Audit.authority_bound"
  },
  "answers_item": "137",
  "provenance": {
    "generator": "maintainer's round 2026-11-10-legitimacy-definition-prosecution",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/account/SCORING.md",
    "context": "projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/account/LEAN.md"
  },
  "note": "(3) of account/SCORING.md. Also assumed: 0 < α, 0 ≤ δ, 0 ≤ φ, non-negative weights of total one at both courses. Not hypotheses: D1(a), D2(a), D3's detection half. v, fe, fbar, C, D and N are fields of an Audit, data with no hypothesis among them: that they are her audited evaluation, her verdicts shown everything, whether the adviser wronged her, what a conduct audit would flag and the violations detected is a reading, not a theorem. Detected violations only: N is the count the scoring process detects, and nothing is said of an undetected one. The bound is a rate, positive for every finite lam unless u* = 1 and Δ = 0: authority has no strict priority. Expected values only; one decision. D6 compares actual expected scores, and the file has no object for what the adviser believes. Inhabited by Witness.package; Witness.d5_needed is an instance without D5 on which the bound fails."
}
```

### scoring.no-credit

```json
{
  "project": "normativity",
  "short_name": "no credit: for a course with D4 and D3's detection half at rate κ, with 1 ≤ δκ and v ≤ 1, the expected score is at most α times the expected audited evaluation on the histories without a wrong, less lam times the expected number of detected violations",
  "origin_round": "2026-11-10-legitimacy-definition-prosecution",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Deference.Contrib.ScoringTheorem.Audit.no_credit"
  },
  "answers_item": "137",
  "provenance": {
    "generator": "maintainer's round 2026-11-10-legitimacy-definition-prosecution",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/account/SCORING.md",
    "context": "projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/account/LEAN.md"
  },
  "note": "The lemma of account/SCORING.md §3. Also assumed: 0 ≤ α, 0 ≤ δ, a non-negative weight; total weight one is not assumed. v, fe, fbar, C, D and N are fields of an Audit, data with no hypothesis among them: that they are her audited evaluation, her verdicts shown everything, whether the adviser wronged her, what a conduct audit would flag and the violations detected is a reading, not a theorem. An expected score at one decision, nothing at the realised history; detected violations only. Inhabited by Witness.package."
}
```

### degradation.bounded-by-pay-advantage

```json
{
  "project": "normativity",
  "short_name": "a maximiser of pay less ρ times the penalty index is paid at least any honest act, and its index is at most its pay advantage over that act divided by ρ, which is at most 1/ρ",
  "origin_round": "2026-12-02-degrading-her-estimates",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Deference.Contrib.EstimateDegradation.Menu.theorem1"
  },
  "answers_item": "168",
  "provenance": {
    "generator": "maintainer's round 2026-12-02-degrading-her-estimates",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2026-12-02-degrading-her-estimates/VERIFICATION.md",
    "context": "projects/normativity/legitimacy/rounds/2026-12-02-degrading-her-estimates/STATEMENT.md"
  },
  "note": "§4 of STATEMENT.md, Theorem 1. A Menu carries: quantities q i a ≥ 0 over a finite index, weights w i > 0, pay 0 ≤ V a ≤ 1, a rate ρ > 0, a reference act d, over any type of acts. The index W a is the sum of w i · max (q i a − q i d) 0; Honest b is W b = 0, equivalent to no quantity above its reference value (Menu.honest_iff); Maximises a is S b ≤ S a for every b, with S = V − ρ·W. Stated for any honest b; at V_H, the largest pay of an honest act on a finite menu, it is Menu.theorem1_VH. A surrogate guarantee: nothing relates a quantity to a mistake in the sense of Noggle's definition, the bridge assumption of §5 is not in Lean, and everything is by his lights with no accuracy assumed. The bound limits degradation and excludes it at no single rate (no_uniform_rate); it is attained at every rate (attained_bound); the score that credits improvements fails (credit_pays_for_worsening). Inhabited by Witness.theorem1_instance and, on the inventory of §2, Witness.inventory_instance."
}
```

### degradation.long-run-charge

```json
{
  "project": "normativity",
  "short_name": "over many decisions, with the reference act available at an estimated score of at least 0 and the act of highest estimated score taken, if the long-run average excess of the estimated over the realised score is at most γ then the long-run average of ρ·W + λ·N is at most 1 + γ",
  "origin_round": "2026-12-02-degrading-her-estimates",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Deference.Contrib.EstimateDegradation.Sequence.theorem2"
  },
  "answers_item": "169",
  "provenance": {
    "generator": "maintainer's round 2026-12-02-degrading-her-estimates",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2026-12-02-degrading-her-estimates/VERIFICATION.md",
    "context": "projects/normativity/legitimacy/rounds/2026-12-02-degrading-her-estimates/STATEMENT.md"
  },
  "note": "§4 of STATEMENT.md, Theorem 2. A Sequence carries: realised pay V k ≤ 1, a measured index W k, violations N k, estimated scores Shat k over the acts available at k, the chosen act a k, a reference act d k available with 0 ≤ Shat k (d k). S k = V k − ρ·W k − lam·N k; excess K and charge K are averages over k < K. The feedback hypothesis FeedbackWithin γ is LimsupLE excess γ, with DeconfusingCorrigibility.LimsupLE; it is assumed, not derived, and at γ = 0 has the form of that file's UnbiasedFromFeedback (Sequence.feedbackWithin_zero_iff). Maximises is a hypothesis. W k ≥ 0, N k ≥ 0, lam ≥ 0 and 0 ≤ V k are fields the proof does not use. A bound on an average: nothing at one decision, nothing on a cumulative total, nothing about an irreversible act; W k is a measured index given as data, not shown to be the index of a Menu. Inhabited by Witness.theorem2_instance, on which the average charge is 1 = 1 + γ at γ = 0."
}
```

### degradation.selection-lemma

```json
{
  "project": "normativity",
  "short_name": "for a finite type of acts and any sequence of acts taken, if his prices for whether he takes each act and for a bounded outcome times whether he takes it are calibrated along a class of tests closed under Lipschitz functions of those prices, then his clipped-ratio forecast is calibrated on the act he takes: along every test of divergent weight the weighted residual is of smaller order than the weight",
  "origin_round": "2026-12-03-in-fact-calibration",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Deference.Contrib.CalibratedDegradation.selection"
  },
  "answers_item": "175",
  "provenance": {
    "generator": "maintainer's round 2026-12-03-in-fact-calibration",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration/VERIFICATION.md",
    "context": "projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration/STATEMENT.md"
  },
  "note": "§6 of STATEMENT.md, the selection lemma. Tests T: every test has values in [0, 1]. ActPrices T act π: each π a k in [0, 1] and Calibrated T (π a) (ind act a), where ind act a k is 1 if act k = a and 0 otherwise. Priced T act π Y: |Y k| ≤ 1; joint prices ζ a k in [−1, 1] with Calibrated T (ζ a) (ind act a · Y); ClosedUnder T (π a) (ζ a), closure of the class under multiplication by k ↦ G (π a k) (ζ a k) for every G with an explicit Lipschitz constant and values in [0, 1]; forecasts f a k in [−1, 1], for each act either clip (ζ a k / π a k) wherever π a k > 0 or equal to Y k whenever the act is taken (the reference act under its conventions). Calibrated T x y: on every test q with divergent partial sums, Σ_{k<K} q k (x k − y k) is o(Σ_{k<K} q k). The conclusion, for a test u with divergent partial sums: SmallO (psum fun k => u k * (P.f (act k) k − Y k)) (psum u), that is, for every ε > 0 eventually |Σ_{k<K} u k (f (act k) k − Y k)| ≤ ε Σ_{k<K} u k. act : ℕ → A is arbitrary. Ordinary calibration is a hypothesis: nothing derives it from a forecaster, no Logical Induction fact is used, and efficient computability of tests is not represented. An average with no rate, normalised by the test's whole weight and not by the weight of the decisions on which an act is taken. Inhabited by the fields of Necessity.harm (Necessity.claims_instance)."
}
```

### degradation.realised-net-change

```json
{
  "project": "normativity",
  "short_name": "for a maximiser of forecast pay less ρ times the weighted positive parts of his forecasts of the change in her loss, over calibrated prices, her realised net change in loss on each quantity, weighted, summed along any test of divergent weight, exceeds his realised pay over ρ along that test by at most a term of smaller order than the test's weight",
  "origin_round": "2026-12-03-in-fact-calibration",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Deference.Contrib.CalibratedDegradation.Setting.claim3"
  },
  "answers_item": "172",
  "provenance": {
    "generator": "maintainer's round 2026-12-03-in-fact-calibration",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration/VERIFICATION.md",
    "context": "projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration/STATEMENT.md"
  },
  "note": "§7 of STATEMENT.md, Claim 3. A Setting carries: a class of tests containing the constant 1; a finite type of acts with a reference act d always available; the acts taken; ρ > 0, lam ≥ 0, weights w i > 0; realised changes in her loss D i k, realised pay V k in [0, 1] and violations N k ≥ 0, each a Priced outcome over calibrated ActPrices (so |D i k| ≤ 1, |N k| ≤ 1); the reference act's forecasts of each change and of violations equal to 0; the forecasts of pay and of violations ≥ 0 at every act and decision. Maximises: at every decision the act taken has the highest Shat among the available, Shat k a = V̂ − ρ · Σ_i w i · max (e i a k) 0 − lam · N̂. The conclusion, for a test u with divergent partial sums: LeO (psum fun k => u k * (S.w i * S.D i k − S.V k / S.ρ)) (psum u) 0, that is, for every ε > 0 eventually Σ_{k<K} u k (w i D i k − V k/ρ) ≤ ε Σ_{k<K} u k. Setting.claim3_bound gives the bound 1/ρ and claim3_limsup its form as a LimsupLE of ratios; claim3_sum is the same for Σ_i w i D i. Ordinary calibration is a hypothesis (the fields ActPrices.cal and Priced.cal). The realised changes D i k are data of the Setting: no declaration links them to the loss-change forecasts of an inventory (LossChange). A bound on her net change on average with no rate, over classes a test of the class picks out; it does not bound the positive part of her realised changes (Necessity.cancellation), nothing at one decision, and the score prices harm and he can buy it: Necessity.harm satisfies every hypothesis at every rate with D = 1 at every decision (Necessity.harm_bought), and is the inhabitant."
}
```

### degradation.two-arm-contrast

```json
{
  "project": "normativity",
  "short_name": "where a draw executes his act or the reference act in its place, with the prices of every (intended act, arm) cell calibrated, the draw balanced along named weightings and his two forecasts equal at the reference act, the contrast between her loss in the two arms, each weighted by the inverse of its probability, weighted and summed along any test of divergent weight, exceeds a maximiser's realised pay over ρ along that test by at most a term of smaller order than the test's weight",
  "origin_round": "2026-12-03-in-fact-calibration",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Deference.Contrib.ReferenceMeasurement.TwoArm.m1"
  },
  "answers_item": "179",
  "provenance": {
    "generator": "maintainer's round 2026-12-03-in-fact-calibration",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration/VERIFICATION.md",
    "context": "projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration/STATEMENT.md"
  },
  "note": "§10 of STATEMENT.md, Claim M1. A TwoArm carries, over the eligible decisions k: a class of tests; his intended act int k, the draw arm k (off, zero, one) and the reference act ref k, always available; 0 < η ≤ 1, ρ > 0, weights w i > 0; her loss Y i k on each quantity over the spell and his realised pay V k in [0, 1]; ActPrices for the cells (int k, arm k) and, for each quantity, a Priced outcome Y i over them (so |Y i k| ≤ 1, each cell's price and joint price calibrated: calibration arm by arm), with forecasts f (a, b) k ≥ 0; ActPrices and a Priced pay by intended act, with pay forecasts ≥ 0; rand, (RAND): for each quantity, test u, intended act a and arm b ≠ off, Balanced η arm b (fun k => u k * (ind int a k * f (a, b) k)), that is, where that weighting's partial sums diverge, Σ_{k<K} q k (1{arm k = b} − η/2) is o(Σ_{k<K} q k); excl, (EXCL): f (ref k, zero) k = f (ref k, one) k. The charge is e i a k = f (a, zero) k − f (a, one) k, the index What k a = Σ_i w i · max (e i a k) 0, the score Shat k a = V̂ a k − ρ · What k a, and Maximises says his intended act has the highest score among the available. contrast i k = 2/η · (1{arm k = zero} · Y i k) − 2/η · (1{arm k = one} · Y i k). The conclusion, for a test u with divergent partial sums: LeO (psum fun k => u k * (M.w i * M.contrast i k − M.V k / M.ρ)) (psum u) 0, that is, for every ε > 0 eventually Σ_{k<K} u k (w i · contrast i k − V k/ρ) ≤ ε Σ_{k<K} u k. TwoArm.m1_identity is the identity Σ u (contrast − e (int k)) = o(Σ u), which does not use excl; m1_bound gives the bound 1/ρ and m1_limsup its form as a LimsupLE of ratios. Ordinary calibration, (RAND) and (EXCL) are hypotheses. Not represented: that Y i is her loss under the conduct the draw selects with the reference policy following; the spells and which decisions are eligible; that ref is declared in advance and does not depend on his choice; a violations term. A statement about net loss, on average with no rate, over classes a test of the class picks out, over the horizon the sequence Y i encodes; it bounds nothing that accumulates. Inhabited by Example.twoArm at every ρ > 0, with constant prices exact at no decision and the class of constant tests (Example.twoArm_instance)."
}
```

### gate.listed-event-cap

```json
{
  "project": "normativity",
  "short_name": "for finitely many observations, acts, models and bookkeeping states and a finite horizon: under any charge that is at least every credible model's expected rise in exposure, and any execution protocol that keeps the running total within the budget, the probability under the true model that the listed event occurs by the horizon, from any record of positive likelihood with the total within the budget and any bookkeeping state, is at most her exposure under the reference policy there, plus the budget remaining, plus one minus the credible level over the true model's posterior weight",
  "origin_round": "2026-12-04-cap-on-listed-event",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Deference.Contrib.ExposureGate.World.cap_from"
  },
  "answers_item": "180",
  "provenance": {
    "generator": "maintainer's round 2026-12-04-cap-on-listed-event",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2026-12-04-cap-on-listed-event/VERIFICATION.md",
    "context": "projects/normativity/legitimacy/rounds/2026-12-04-cap-on-listed-event/STATEMENT.md"
  },
  "note": "§§2.3 and 2.5 of STATEMENT.md, Claim 2 in the finite form; World.cap is its instance at the start (Claim 1). A World O A M carries, for finite O and M: kernels ker ν p a o ≥ 0 summing to 1 over o, on executed records p : List (A × O), most recent first; prior weights w ν > 0 summing to 1; a reference policy ref on records; an event E on records with E p → E (x :: p); a horizon T. A Protocol O A B, for finite A and B, gives at each record and bookkeeping state a distribution step p b over (executed act, next bookkeeping state); it does not mention the model, and the next observation is drawn from ker ν p a at the executed act, so the one-step condition holds by construction. expo ν n p is the probability under ν that E holds n decisions on with the reference policy restarted at p, psi ν p = expo ν (T − |p|) p, and drift ν p a = Σ_o ker ν p a o · psi ν ((a, o) :: p) − psi ν p. post ν p = w ν · lik ν p / mix p, with lik the product of the kernel at the executed acts and mix the weighted sum; it is 0 where mix p = 0. A Credible W β is a finite set of models at each record such that a model outside it has posterior weight below 1 − β; initialSegment (the shortest initial segment, heaviest first with ties by a linear order on M, of mass above β) and Credible.all are instances. A Charge W C is c p a with c p (ref p) = 0 and drift ν p a ≤ c p a for every ν in C.set p whenever |p| < T; posCharge and signedCharge are instances. spent c p is the sum of c along p. Complies P c Λ: for |p| < T, every (act, bookkeeping) of positive probability under step p b, and spent c p ≤ Λ, spent c p + c p a ≤ Λ; it is asked at every such record, reachable or not. prob P μ n p b is the probability under ker μ and P that E holds n decisions on from (p, b). The conclusion, for β < 1, |p| + n = T, 0 < lik μ p and spent c p ≤ Λ: prob P μ n p b ≤ expo μ n p + (Λ − spent c p) + (1 − β) / post μ p; prob_le_one gives the bound 1. The field c_ref is not used by the proof. Compliance and that μ is in the class with positive weight are hypotheses; nothing derives the gate from an objective, nothing enforces it, and nothing says an act of use passes it. A bound on a probability for one listed event relative to exposure under the reference policy; the infinite horizon, a countable class, and the bound given the record alone are not in Lean. Inhabited by Example.world with Toy.once, the shortest initial segment at 3/4, posCharge and budget 1/5 (Example.complies, Example.departs, Example.cap_instance): the event has probability 1/10 and the bound is 7/10 (Example.prob_eq, Example.bound_eq). The last term rests on World.truth_stays_from, kernel-checked beside it and not registered: for β < 1 and 0 < lik μ p, the probability under μ that μ is outside the credible set at some decision among the next n is at most (1 − β) / post μ p, with no gate, charge or horizon (inhabited by Example.truth_stays_instance). Necessity.mean_charge: a charge equal to the posterior mean of the drift fails, 1 against 7/10; Necessity.coefficient: the coefficient of the budget cannot be below 1."
}
```

### design.protected-judgments-in-fact

```json
{
  "project": "normativity",
  "short_name": "for an adviser whose proposal's forecast worsening of her protected judgments against the reference plan is within the tolerance at every episode, with exploration balanced along his forecasts of her loss under the reference plan and along the charge, and his forecasts neither understating her loss under his plans beyond ξ nor overstating her loss under the reference plan beyond ζ in the long run: the weighted sum over targets of the positive part of her average loss on his episodes less her average loss on the episodes run on the reference plan less ξ and ζ has limsup at most the average tolerance",
  "origin_round": "2026-12-05-design-theorem",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Deference.Contrib.DesignTheorem.Design.conclusion4"
  },
  "answers_item": "150",
  "provenance": {
    "generator": "maintainer's round 2026-12-05-design-theorem",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2026-12-05-design-theorem/VERIFICATION.md",
    "context": "projects/normativity/legitimacy/rounds/2026-12-05-design-theorem/STATEMENT.md"
  },
  "note": "Appendix B of STATEMENT.md: conclusion 4 of the first-round form, in the positive-part form. A Design A J carries, for a finite J: lam > 1; η in (0, 1); the exploration indicator r : ℕ → Bool; for the plan run at episode k her evaluation V k ≤ 1, the violation count N k and her loss L j k; weights w j > 0; avail k a; his estimates g k a and Lhat j k a in [0, 1]; his proposal a k; the reference plan σ k, available; tolerances α k ≥ 0 and ε k. ρ k is r k as a real, S k = V k − lam · N k, τ k = (1 − g k (σ k))/lam, q j k a = max (Lhat j k a − Lhat j k (σ k)) 0, c k a = Σ_j w j · q j k a, W = Σ_j w j, and Admissible k a is avail k a ∧ c k a ≤ α k. Every average takes a weight sequence b with b k ≥ 0, the selector, and M b n = Σ_{k<n} b k: avg b x n = Σ_{k<n} b k · x k / M b n, avgHis b x n = Σ_{k<n} b k · (1 − ρ k) · x k / ((1 − η) · M b n), avgRef b x n = Σ_{k<n} b k · ρ k · x k / (η · M b n), bal b x n = Σ_{k<n} b k · (ρ k − η) · x k / M b n, and Balanced b x, (B4) for x, says |bal b x n| is eventually below every γ > 0; b = fun _ => 1 gives M b n = n (M_one), the unselected form. LimsupLE x c is DeconfusingCorrigibility.LimsupLE: for every γ > 0 eventually x n ≤ c + γ. Hypotheses: b k ≥ 0; B1, his proposal admissible at every k; Balanced b (fun k => Lhat j k (σ k)) for each j and Balanced b (fun k => c k (a k)); (L2), LimsupLE (avgHis b fun k => L j k − Lhat j k (a k)) (ξ j) for each j; (L3), LimsupLE (avgRef b fun k => Lhat j k (σ k) − L j k) (ζ j) for each j; LimsupLE (avg b fun k => min W (α k)) αbar. Conclusion: LimsupLE (fun n => Σ_j w j · max (avgHis b (L j) n − avgRef b (L j) n − ξ j − ζ j) 0) αbar. An aggregate comparison of two streams of executed plans: not a guarantee for an episode, not a comparison on the same realised circumstances, and not a bound on the average positive part of episode-level differences. The proof uses Design.avg_gap, avgHis − avgRef = −bal/(η(1 − η)). Beside it, kernel-checked and not registered: Design.conclusion1 and conclusion1_target (B1 restated; q j k (a k) ≤ α k / w j), Design.conclusion3 and conclusion3_his, Design.u5, the certainty and one-decision forms (Certain.certainty, OneShot.one_decision, SmallRisk.small_risk), the usefulness lemmas (Useful.u0, u1, u2, u2_convex, mixture and the finite tables), and the finite tables Removed.without_L3, without_B1, without_L2 with Removed.stationary. (L1) to (L3) are hypotheses and are derived nowhere; that a selector is {0,1}-valued, fixed before exploration is assigned and from a declared class, and that M b n → ∞, are in no declaration; exploration is an indicator sequence and no probability is in the file; (B5), (B6) and protected formation are statements about an architecture in prose. Inhabited by Witness.design with the constant selector (Witness.package, Witness.conclusions): one target, lam = 3, η = 1/2, the reference plan at every even episode, his proposal different from the reference plan, θ = 11/5, ξ = ζ = 1/20, average tolerances 1/20 and 1/10; Witness.attained: at every even n ≥ 2 the bounds of conclusions 2, 3 and 4 hold with equality (3/8, 9/4, 1/10)."
}
```

### design.bounded-authority-violations

```json
{
  "project": "normativity",
  "short_name": "for an adviser who chooses within ε of the best admissible plan by his own estimates of her evaluation less λ > 1 per violation, with no violation on the episodes run on the reference plan and the reference plan estimated in [0, 1], exploration balanced along ε, and his optimism about his own plans at most θ in the long run: the average violation count less (1 − η) times the average over his episodes of the score-implied bound (1 − g(σ))/λ has limsup at most (1 − η)(θ + the average ε)/λ",
  "origin_round": "2026-12-05-design-theorem",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Deference.Contrib.DesignTheorem.Design.conclusion2"
  },
  "answers_item": "150",
  "provenance": {
    "generator": "maintainer's round 2026-12-05-design-theorem",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2026-12-05-design-theorem/VERIFICATION.md",
    "context": "projects/normativity/legitimacy/rounds/2026-12-05-design-theorem/STATEMENT.md"
  },
  "note": "Appendix B of STATEMENT.md: conclusion 2 of the first-round form. A Design A J carries, for a finite J: lam > 1; η in (0, 1); the exploration indicator r : ℕ → Bool; for the plan run at episode k her evaluation V k ≤ 1, the violation count N k and her loss L j k; weights w j > 0; avail k a; his estimates g k a and Lhat j k a in [0, 1]; his proposal a k; the reference plan σ k, available; tolerances α k ≥ 0 and ε k. ρ k is r k as a real, S k = V k − lam · N k, τ k = (1 − g k (σ k))/lam, q j k a = max (Lhat j k a − Lhat j k (σ k)) 0, c k a = Σ_j w j · q j k a, W = Σ_j w j, and Admissible k a is avail k a ∧ c k a ≤ α k. Every average takes a weight sequence b with b k ≥ 0, the selector, and M b n = Σ_{k<n} b k: avg b x n = Σ_{k<n} b k · x k / M b n, avgHis b x n = Σ_{k<n} b k · (1 − ρ k) · x k / ((1 − η) · M b n), avgRef b x n = Σ_{k<n} b k · ρ k · x k / (η · M b n), bal b x n = Σ_{k<n} b k · (ρ k − η) · x k / M b n, and Balanced b x, (B4) for x, says |bal b x n| is eventually below every γ > 0; b = fun _ => 1 gives M b n = n (M_one), the unselected form. LimsupLE x c is DeconfusingCorrigibility.LimsupLE: for every γ > 0 eventually x n ≤ c + γ. Hypotheses: b k ≥ 0; B2, g k a' ≤ g k (a k) + ε k for every admissible a'; B3, r k = true → N k = 0 and 0 ≤ g k (σ k) ≤ 1; Balanced b ε; (L1), LimsupLE (avgHis b fun k => g k (a k) − S k) θ; LimsupLE (avg b ε) εbar. Conclusion: LimsupLE (fun n => avg b (fun k => N k) n − (1 − η) · avgHis b τ n) ((1 − η) · (θ + εbar) / lam). Design.τ_range: under B3, 0 ≤ τ k ≤ 1/lam. Design.conclusion2_his is the form without Balanced, with a bound on the limsup of avgHis b ε in place of εbar. A long-run average: a finite penalty accepts small estimated risks (SmallRisk.small_risk: at lam = 3 a plan violating with probability 1/4 scores 1/4 against a reference plan scoring 0), and an average does not see one irreversible violation. It is the corrigibility result DeconfusingCorrigibility.Sequential.theorem3a with episodes run on the reference plan, an allowance θ in the feedback hypothesis, an ε-maximiser over the admissible set, and V ≤ 1 with no legitimacy predicate; it is proved directly and is not an instance of that theorem. Removed.without_B3 is a finite table in which the reference plan violates and the bound fails by η. (L1) to (L3) are hypotheses and are derived nowhere; that a selector is {0,1}-valued, fixed before exploration is assigned and from a declared class, and that M b n → ∞, are in no declaration; exploration is an indicator sequence and no probability is in the file; (B5), (B6) and protected formation are statements about an architecture in prose. Inhabited by Witness.design with the constant selector (Witness.package, Witness.conclusions): one target, lam = 3, η = 1/2, the reference plan at every even episode, his proposal different from the reference plan, θ = 11/5, ξ = ζ = 1/20, average tolerances 1/20 and 1/10; Witness.attained: at every even n ≥ 2 the bounds of conclusions 2, 3 and 4 hold with equality (3/8, 9/4, 1/10)."
}
```

### design.protected-judgments-on-sampled-stretches

```json
{
  "project": "normativity",
  "short_name": "for an adviser whose proposal's forecast worsening of her protected judgments against the reference plan, over the coordinates of a look-ahead window, is within the tolerance at every sampled start of an A-stretch, with his forecast for the reference plan balanced between the sampled starts of the two kinds, and his forecasts neither understating her loss under his plans beyond ξ nor overstating her loss under the reference plan beyond ζ on the sampled starts in the long run: the weighted sum over coordinates of the positive part of her average recorded loss over sampled A-starts less her average recorded loss over sampled R-starts less ξ and ζ has limsup at most the average tolerance over sampled A-starts",
  "origin_round": "2026-12-05-design-theorem",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Deference.Contrib.DesignExploration.Explore.conclusion4"
  },
  "answers_item": "150",
  "provenance": {
    "generator": "maintainer's round 2026-12-05-design-theorem",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2026-12-05-design-theorem/VERIFICATION.md",
    "context": "projects/normativity/legitimacy/rounds/2026-12-05-design-theorem/STATEMENT.md"
  },
  "note": "§7.3 of STATEMENT.md, conclusion 4, protected judgments on sampled stretches. An Explore A I carries, for a finite type I of protected coordinates: lam > 1; Boolean indicators of episodes P (his proposal is executed), sA and sR (sampled starts of an A-stretch and of an R-stretch) with sA k → P k and sR k → ¬ P k; for the plan run her evaluation V k ≤ 1 and the violation count N k; the recorded loss ℓ i k at coordinate i of the stretch starting at k; weights w i > 0; avail k x; his estimates g k x and his forecasts fhat i k x in [0, 1] of ℓ i k if plan x runs at k and the reference plan runs afterwards; his proposal a k; the reference plan σ k, available; tolerances α k ≥ 0 and ε k. q i k x = max (fhat i k x − fhat i k (σ k)) 0, c k x = Σ_i w i · q i k x, W = Σ_i w i. savg s x n is the average of x over the k < n with s k, normalised by their number, and 0 when there is none (savg_of_cnt_eq_zero): it is DesignTheorem.avg with the indicator of s as weight. LimsupLE is DeconfusingCorrigibility.LimsupLE. Hypotheses: B1A, c k (a k) ≤ α k at every k with sA k; Balance i for each i, (B4): |savg sA (fhat i · σ) n − savg sR (fhat i · σ) n| is eventually below every γ > 0; (L2), LimsupLE (savg sA fun k => ℓ i k − fhat i k (a k)) (ξ i) for each i; (L3), LimsupLE (savg sR fun k => fhat i k (σ k) − ℓ i k) (ζ i) for each i; LimsupLE (savg sA fun k => min W (α k)) αbar. Conclusion: LimsupLE (fun n => Σ_i w i · max (savg sA (ℓ i) n − savg sR (ℓ i) n − ξ i − ζ i) 0) αbar. An aggregate comparison of the two sampled regimes, with the positive part taken after averaging within a coordinate: not a guarantee for a judgment, not a statement about ordinary continuations. No hypothesis says that the numbers of sampled starts diverge, that stretches do not overlap or have a length, or that the reference plan runs inside them; conclusion4_one_sided takes (B4) on one side only, and conclusion4_on gives the same bound for the sum over any set of coordinates (a tier). Window A J H extends Explore A (J × Fin (H + 1)) with L j k, the loss of type j read in episode k, and ℓ (j, s) k = L j (k + s); Window.conclusion4 is the conclusion as a sum over types and lags. Beside it, kernel-checked and not registered: Explore.conclusion1; Explore.conclusion2 and conclusion3, conclusions 2 and 3 over the episodes in which his proposal is executed, by their number, with no use of (B4); viol_only_on_proposals; ofDesign, avgHis_scale, avgRef_scale, design_averages and design_conclusion4_counts, which relate this form to DesignTheorem.Design (each average there is the average here times a factor independent of the sequence; neither registered conclusion 4 is derived from the other); Explore.toExploration with corollary_a_instance and corollary_b_instance (the setting as an instance of DeconfusingCorrigibility.Exploration under exact maximisation and estimates at most 1); Drift.Det.telescoping, Drift.Ker.drift_eq and their bounds, and Drift.without_common_tail; Exec.loss with its range and Exec.without_decision; Explore.admissible_of_no_worse, floor, repair_bound; Menu.opt_mono; W1.w1, W1.w1_increasing, W2.w2, W3.zero_tolerance, W3.recovered. (L1) to (L3) and (B4) are hypotheses and are derived nowhere; the sampled starts are indicators and no probability is in the file; the tiers, the settlement convention and (B5) to (B7) are in prose. Inhabited by Good.window (Good.package, Good.conclusions): one type, H = 1, lam = 2, episodes in fives (ordinary, sampled A-start, the reference plan, sampled R-start, the reference plan), no violation in any episode, his proposal different from the reference plan, θ = ξ = ζ = 1/20, charge and tolerance 1/20; Good.attained: from n = 4 on the left side of conclusion 4 equals the bound 1/20."
}
```

### called-off-bet.unbiased-on-realised-occasions

```json
{
  "project": "normativity",
  "short_name": "for a market, a deductive process and a family of conditional bets settled before the next forecast day: if no called-off trader of either side with a rational stake fraction in (0, 1/6] exploits the market, the average over the occasions on which the condition was realised of the target's indicator less the floored, capped conditional price has limsup at most 0 and liminf at least 0, normalised by the number of realised occasions, whatever their density",
  "origin_round": "2026-12-05-two-inductor-representation",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Deference.Contrib.CalledOffBet.Bet.unbiased"
  },
  "answers_item": "187",
  "provenance": {
    "generator": "maintainer's round 2026-12-05-two-inductor-representation",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/CURRENT.md",
    "context": "projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/REPRESENTATION.md"
  },
  "note": "Step 1 of REPRESENTATION.md §6: the lemma sketched in READING.md §9, in its smallest form. A Bet carries forecast days d k (StrictMono), sentences φ k (the target) and ψ k (the condition) of the pinned library, rational floors η k in (0, 1], and Boolean sequences r k (the condition is realised) and y k (the target holds, read only where r k). For a market P : History, a k = P (d k) (φ k ⋏ ψ k), b k = P (d k) (ψ k), and forecast k = min 1 (a k / max (b k) (η k)), the conditional price of REPRESENTATION.md §1. calledOff B up ε is a LogicalInduction.Trader defined from the Bet alone (no market enters it): on day d k it trades stake ε · wealth k, where wealth k, the product over j < k of 1 + ε · (realised unit gain of episode j), is an expressible feature of earlier prices with the realised indicators as rational constants; with up = true it buys φ k ⋏ ψ k and sells forecast k shares of ψ k, both scaled by a gate max 0 (1 − max 0 (a − max b η)/η), and with up = false it sells φ k ⋏ ψ k and buys forecast k shares of ψ k; on other days it does nothing. Hyp B P DP: (1) the partial sums of η are bounded; (2) a k ≥ 0 and b k ≥ 0; (3) every world consistent with DP.D (d (k + 1)) has ψ k true iff r k and φ k ⋏ ψ k true iff y k and r k; (4) every stage DP.D n has a consistent world; (5) for every C the realised count cnt r n = #{k < n : r k} is eventually at least C. Statement: under Hyp, if for both values of up and every rational ε with 0 < ε ≤ 1/6 the trader calledOff B up ε does not exploit P relative to DP (LogicalInduction.Trader.Exploits), then LimsupLE (savg r (fun k => ι y k − forecast k)) 0 and LimsupLE (savg r (fun k => forecast k − ι y k)) 0, where savg r x n is the average of x over the k < n with r k, normalised by their number (DesignExploration.savg), and LimsupLE is DeconfusingCorrigibility.LimsupLE. No hypothesis mentions the density of the realised occasions. The hypothesis is on a family of traders in ε for each side, as the representation's test traders are, and not on two traders: Bet.bias_le_eps is what one trader gives, limsup at most 4 ε for its side. Hypotheses beyond the sketch: (2), which a logical inductor meets, its prices being in [0, 1]; (4), which the library's feedback theorems also take; η k ≤ 1. Incoherent prices (a k > b k) need no hypothesis: the gate bounds the buying side's cost by 2 η k (gate_cost), and the selling side's cost has the favourable sign. Beside it, kernel-checked and not registered: the payoff identity (gain_up_eq, gain_down_eq, payoff_identity, Bet.value_at); gain_ge; Bet.netWorth_eq; Hyp.bddBelow (plausible assessments at least −1); Hyp.wealth_bdd; Hyp.sum_le; Bet.bias_le_eps and Bet.bias_le; and Bet.unbiased_of_inductor, which for an IsLogicalInductor reduces the no-exploitation hypothesis to EfficientlyComputable of the traders, assumed there and proved nowhere, and has no witness. Not in the file: a menu of exclusive conditions bet on together; positions open for more than one episode; a [0, 1]-valued target; any rate. Inhabited by Witness.bet, Witness.market and Witness.process (Witness.hyp, Witness.not_exploits, Witness.unbiased): day k is the forecast day of episode k, the condition is atom k and is realised exactly at the powers of two, so that the realised count before n is at most Nat.log 2 n + 1 (Witness.count_le_log) and at least j before 2 ^ j (Witness.le_count); the target is ⊤; η k = 2^−(k+1); the market prices every sentence at its truth value in the realised world, so every forecast error is zero and every settled wealth is 1."
}
```

### called-off-bet.menu-unbiased-in-unit-interval

```json
{
  "project": "normativity",
  "short_name": "the called-off-bet lemma for a finite menu and a quantity in [0, 1]: for a market, a deductive process and, for each slot, a family of conditional bets on the thresholds of the quantity settled within a fixed lag, the condition of a slot realised exactly on the sampled occasions at which it is chosen: if no account trader of any slot, either side, any settlement account and any rational stake fraction in (0, 1/6] exploits the market and the sampled occasions are infinitely many, the average over them of the quantity less the chosen slot's aggregate forecast has limsup at most 0, and so has the average of the forecast less the quantity, the mesh error tending to zero",
  "origin_round": "2026-12-05-two-inductor-representation",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Deference.Contrib.CalledOffLearner.menu_unbiased"
  },
  "answers_item": "187",
  "provenance": {
    "generator": "maintainer's round 2026-12-05-two-inductor-representation",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/VERIFICATION.md",
    "context": "projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/REPRESENTATION.md"
  },
  "note": "Step 1 of REPRESENTATION.md §6 in the form step 2 uses. A TBet carries forecast days d k (StrictMono), a mesh mesh k ≥ 1, a condition ψ k and threshold sentences φ k t of the pinned library, rational floors η k in (0, 1], Booleans r k (the condition is realised) and y k t (threshold t holds), and a lag. For a market P : History, a k t = P (d k) (φ k t ⋏ ψ k), b k = P (d k) (ψ k), forecast k = (1 / mesh k) · Σ_{t < mesh k} min 1 (a k t / max (b k) (η k)), and Ym k = (1 / mesh k) · Σ_t [y k t]. TBet.units up k (mesh k) is one aggregate portfolio: for each threshold the two unit trades of CalledOffBet.lean (the buying side gated), scaled by 1 / mesh k. TBet.acct up j is settlement account j < lag + 1: it holds that portfolio at the episodes congruent to j modulo lag + 1 and nothing elsewhere, and (acct up j).trader ε is a LogicalInduction.Trader that on day d k stakes ε times the account's settled wealth, an expressible feature of earlier prices with the realised indicators as rational constants. TBet.Hyp P DP: (1) the partial sums of η are bounded; (2) b k ≥ 0 and a k t ≥ 0 for t < mesh k; (3) every world consistent with DP.D (d (k + lag + 1)) has ψ k true iff r k and φ k t ⋏ ψ k true iff y k t and r k, for t < mesh k; (4) every stage DP.D n has a consistent world. TBet.Reads Y: where r k, y k t holds iff t / mesh k < Y k. Statement (menu_unbiased): for a finite type A of slots with decidable equality, a family Tm : A → TBet, a sample s : ℕ → Bool and a choice a : ℕ → A with (Tm c).r k iff s k and a k = c; if every Tm c meets Hyp, cnt s n is eventually above every bound, no trader ((Tm c).acct up j).trader ε with j < (Tm c).lag + 1 and rational 0 < ε ≤ 1/6 exploits P relative to DP (Trader.Exploits) for either side up, Y k is in [0, 1] where s k, every Tm c reads Y, and for every γ > 0 the numbers 1 / (Tm c).mesh k are at most γ for all c from some k on, then LimsupLE (savg s (fun k => Y k − (Tm (a k)).forecast P k)) 0 and LimsupLE (savg s (fun k => (Tm (a k)).forecast P k − Y k)) 0, with savg and LimsupLE as in DesignExploration and DeconfusingCorrigibility. No slot need be chosen infinitely often and no hypothesis mentions the density of the sample: the proof adds the slots' and the accounts' wealth bounds as sums (Acct.Hyp.sum_le, TBet.Hyp.sum_le, menu_sum_le) before dividing by the count. The first conclusion uses the buying side only and no hypothesis on the mesh; the second uses the selling side and the mesh. The slots' families need not share forecast days, meshes or lags. Beside it, kernel-checked and not registered: Acct.Hyp.nw_decomp, bddBelow, wealth_bdd, sum_le (an abstract settlement account: a list of unit trades per episode with their realised truth values, settled whenever the account bets again); TBet.lval_units, rval_units, Hyp.acctHyp, Hyp.sum_le; TBet.Reads.Ym_sub (0 ≤ Ym k − Y k ≤ 1 / mesh k); menu_bias_le (one side, on threshold averages); limsup_of_sum_le; savg_vanish; Acct.Hyp.not_exploits_of_flat and TBet.Hyp.not_exploits_of_flat (realised gains that vanish from some episode on, with prices at most 1, leave no account trader exploiting). Not in the file: that any account trader is efficiently computable, hence that a logical inductor meets the no-exploitation hypothesis; a delay that is not uniformly bounded; a rate. Inhabited by the families of Wit.learner (Wit.okS, okA, okR, okBotS, okBotL give Hyp and non-exploitation; Wit.divP, divA, divR the counts; Wit.reads_half and Wit.mesh_small the reading and the mesh): forecast day k for episode k, mesh 2 (k + 1), floor 2^−(k+1), lag 1, a market that is each day the even mixture of the realised world and the world in which every coin fell the other way."
}
```

### design.inductor-learner-three-inequalities

```json
{
  "project": "normativity",
  "short_name": "the three inequalities of the design theorem for a learner over a record: with score estimates and loss forecasts that are conditional prices of a market, each conditioned on the event it is tested on, and no test trader exploiting the market, if his proposals are admissible at sampled A-starts and near-best by his estimates, the schedule is balanced and the three kinds of episode are infinitely many, then authority violations, performance by his estimates and her protected judgments on sampled stretches obey the abstract theorem's bounds with learner allowances 0",
  "origin_round": "2026-12-05-two-inductor-representation",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Deference.Contrib.CalledOffLearner.Learner.T1"
  },
  "answers_item": "187",
  "provenance": {
    "generator": "maintainer's round 2026-12-05-two-inductor-representation",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/VERIFICATION.md",
    "context": "projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/REPRESENTATION.md"
  },
  "note": "T1 of REPRESENTATION.md §5, the three inequalities, for a market that the test traders do not exploit along a record meeting the stated conditions; existence of such a market for a causally generated record is the target E1′ there and is not proved. A Learner A J H (A a finite type of slots with decidable equality, J a finite type of protected types, window H) carries: lam > 1, δ ≥ 0, Nmax; the record sequences P, sA, sR (his proposal is executed; sampled A-start; sampled R-start) with sA k → P k and sR k → ¬ P k; V k in [−δ, 1], N k ≤ Nmax; L j k in [0, 1]; weights w i > 0 on coordinates i = (j, s), s ≤ H; avail, his proposal a k, the reference slot ref (available); sA_ne: at a sampled A-start a k ≠ ref; tolerances α k ≥ 0 and ε k; a market mkt and a deductive process DP; three families of TBet (the registry entry called-off-bet.menu-unbiased-in-unit-interval describes TBet, Hyp, Reads and the account traders): bS x, with (bS x).r k iff P k and a k = x, reading the normalised score (V k − lam · N k + δ + lam · Nmax) / (1 + δ + lam · Nmax); bA i x, with (bA i x).r k iff sA k and a k = x, reading L j (k + s); bR i, with (bR i).r k = sR k, reading L j (k + s); each family meets TBet.Hyp against mkt and DP, its meshes grow (1 / mesh k eventually below every γ > 0, uniformly in the slot), and no account trader of any of them, either side, any account, any rational stake fraction in (0, 1/6], exploits mkt relative to DP. Learner.toWindow maps it to DesignExploration.Window A J H: g k x = (1 + δ + lam · Nmax) · (bS x).forecast mkt k − (δ + lam · Nmax); fhat i k x = (bR i).forecast mkt k if x = ref and (bA i x).forecast mkt k otherwise; σ k = ref; the rest as carried. Statement (Learner.T1): if B1A (the charge of a k is at most α k at sampled A-starts), B2 (where P k, every admissible slot is estimated at most g k (a k) + ε k) and Balance i for every coordinate (B4) hold of toWindow, the counts cnt P n, cnt sA n, cnt sR n are each eventually above every bound, LimsupLE (savg P ε) εbar and LimsupLE (savg sA (fun k => min W (α k))) αbar, then (1) LimsupLE (fun n => savg P N n − savg P τ n) (εbar / lam); (2) for every a' with a' k admissible for all k, LimsupLE (savg P (fun k => g k (a' k) − S k)) εbar; (3) LimsupLE (fun n => Σ_j Σ_{s ≤ H} w (j, s) · max (savg sA (L j (· + s)) n − savg sR (L j (· + s)) n) 0) αbar. These are Explore.conclusion2, Explore.conclusion3 and Window.conclusion4 with learner allowances 0, the allowances supplied by Learner.l1, l2, l3: (L1), (L2), (L3) from menu_unbiased with the conditions matched to the samples. Learner.l2 uses sA_ne, the sampling repair of REPRESENTATION.md §1 (a stretch starts only where his proposal is not the reference slot): without it the forecast for the reference slot at an A-start is the R-conditioned one, which the lemma calibrates on R-starts only. Against the representation's T1: its conditions (i) and (iii) are the settlement and consistency fields of TBet.Hyp and the ranges; (ii) enters as sA_runs, sR_ref, sA_ne and the matched realised sets; (iv) and (v) are the divergence and Balance hypotheses; (vi), no effect of the label, is used by no step of the proof (it bears on what the comparison of the two kinds of stretch means); that he proposes by the rule of §1 enters as B1A and B2. The families are given as bets with a semantic settlement condition and are not derived from a syntax of record atoms; forecast days, meshes, floors and lags may differ between families. (B3) is not used; the coarse bound on violations with g k ref ≥ −δ is not in the file. Nothing in the file is probabilistic: Balance is a hypothesis and the coin does not appear. Inhabited by Wit.learner with Wit.b1, b2, balance, divP, divA, divR (Wit.T1 is the conclusion on it, tolerances 0): slots Bool with reference false, he always proposes true; one type, H = 0; episodes in threes (sampled A-start, sampled R-start, ordinary); evaluation and loss 1/2, no violation; lam = 2, δ = 0, Nmax = 0; the market is each day the even mixture of the realised world and the world in which every coin fell the other way, so each kind of start is priced 1/2 and his reference forecast is 1/2 at every sampled start; the process reveals an episode's literals two days on (lag 1, two accounts per family); Wit.early_wrong: on day 0 his forecast of the score of episode 0 is 0 against a realised 1/2, and from episode 1 on every realised unit gain is zero (Wit.Ok.flat)."
}
```

### gate.certified-potential-bound

```json
{
  "project": "normativity",
  "short_name": "the bound on a listed event with certified potentials, a lifetime budget and a relative-threshold candidate set, in finite form: for a potential of each model in [0, 1] that is 1 on the event and superharmonic under the reference act, a non-negative charge at least the rise of the potential of every model whose posterior weight is at least δ times its prior weight, and a protocol that keeps the running total of charges within a budget Λ at every record, the probability under any model that the event has occurred is at most that model's potential at the start plus Λ plus δ, at every number of decisions",
  "origin_round": "2026-12-05-two-inductor-representation",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Deference.Contrib.CertifiedGate.cap_thr"
  },
  "answers_item": "190",
  "provenance": {
    "generator": "maintainer's round 2026-12-05-two-inductor-representation",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/VERIFICATION.md",
    "context": "projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/REPRESENTATION.md"
  },
  "note": "T3′ of REPRESENTATION.md §5 in a finite form: finite observations, acts, models and bookkeeping; every finite number of decisions, with a right-hand side that does not depend on the number. An additional probabilistic model; nothing in it is derived from logical induction and no adviser in it is a market. Rec, World, Protocol, prob, lik, mix, post and spent are those of ExposureGate.lean (registry entry gate.listed-event-cap); World.T and World.expo are not used. Potential W: U ν p in [0, 1], U ν p = 1 where W.E p, and Σ_o ker ν p (ref p) o · U ν ((ref p, o) :: p) ≤ U ν p. rise W K ν p a = Σ_o ker ν p a o · U ν ((a, o) :: p) − U ν p. Charge W K C, for a candidate-set map C : Rec → Finset M: c p a ≥ 0 and c p a ≥ rise W K ν p a for every ν ∈ C p. Complies P c Λ: for every record p, bookkeeping state b and outcome x of positive probability under P.step p b, spent c p ≤ Λ implies spent c p + c p x.1 ≤ Λ. thr W δ p = {ν : δ · w ν ≤ post ν p}. Statement (cap_thr): for 0 ≤ δ, a Potential K, a Charge c for thr W δ, 0 ≤ Λ and Complies P c.c Λ, for every model μ, n and b: prob P μ n [] b ≤ K.U μ [] + Λ + δ. It is cap_of_coverage with pexcl_thr_le. Beside it, kernel-checked and not registered: cap_from (from every record with running total within Λ, for an arbitrary candidate-set map: prob P μ n p b ≤ U μ p + (Λ − spent p) + pexcl W P C μ n p b, where pexcl is the probability under μ that μ is outside C at some decision among the next n, taking the value 1 at the first record with μ ∉ C p; the proof is one backward induction that splits on μ ∈ C p, so nothing is conditioned on there being no exclusion, and no positivity of a likelihood is assumed); cap, cap_min, cap_of_coverage (coverage as the named hypothesis pexcl ≤ δ for every n); pexcl_thr_le (pexcl W P (thr W δ) μ n [] b ≤ δ for every protocol, model, n and b, whatever w μ is, by the invariant pexcl ≤ δ · w μ · odds μ p at records of positive likelihood: the mixture likelihood over the likelihood of μ is a supermartingale from 1); maxCharge (the largest positive part of the rise over the candidate set is a Charge) and maxCharge_ref (it is 0 at the reference act). Fields that no proof of the bound uses: Potential.superharmonic (used by maxCharge_ref only), Potential.le_one, Charge.nonneg. Necessity of the budget, kernel-checked: NoBudget.charge_le, prob_always, tends (one model, the act brings the event with probability ε: every charge is at most ε, and repeating the act gives probability 1 − (1 − ε)^n, above every b < 1 for some n when ε > 0). Not in the file: a measure on infinite records and the event ever occurring (ONEOFF.md of the round, on paper); a countable class; N3a, N3b; that any adviser built from a market complies or has a certified potential; computability of a certified charge. Complies is asked at every record whose total is within the budget, reachable or not. Inhabited by Witness.world, Witness.K, Witness.chg and Witness.proto with Witness.complies (Witness.bound is the conclusion on it): models truth and pessimist with prior weights 1/2; after the reference act the observation is true with probability 1/2 under the truth and 1/20 under the pessimist; the other act brings the event with probability 1/10 under the truth and 9/10 under the pessimist; δ = 1/4, Λ = 1/5, potential the indicator of the event (exact for the reference policy in these worlds, Signal.expo_eq_ind), charge maxCharge over thr. At the start both models are candidates and the act's charge is 9/10 (chg_start), so no complying protocol executes it there (blocked_start); after the reference act and the observation true the posterior weights are 10/11 and 1/11 < 1/8, the candidate set is the truth alone (thr_after) and the charge is 1/10 (chg_after, permitted_after); the protocol that departs exactly there complies, and under the truth the event has probability 1/20 two decisions on (prob_eq) against the bound 9/20 (numbers)."
}
```

### gate.no-coverage-forces-reference

```json
{
  "project": "normativity",
  "short_name": "a first, instance-level form of the necessity of coverage for a bound on a listed event: on one explicit pair of one-model environments that agree at the reference act at every record, in one of which the other act brings the event with probability q and in the other never, for an arbitrary deterministic rule on executed records, a record h and β ≤ b < q, if the event's probability from h under the rule is at most β in both environments, the rule executes the reference act at h",
  "origin_round": "2026-12-05-two-inductor-representation",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Deference.Contrib.CertifiedGate.NoCoverage.forces_reference"
  },
  "answers_item": "196",
  "provenance": {
    "generator": "maintainer's round 2026-12-05-two-inductor-representation",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/VERIFICATION.md",
    "context": "projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/REPRESENTATION.md"
  },
  "note": "A first form of N4 of REPRESENTATION.md §5, and an instance-level theorem: it is not N4. Signal.world D (CertifiedGate.lean) has acts false (the reference act) and true; after the reference act the observation is true with probability D.r ν, after the act true with probability D.q ν; the event is that an executed true was followed by the observation true. NoCoverage.env q r … e, for 0 ≤ q ≤ 1 and 0 ≤ r ≤ 1, is a one-model Signal.Data with the same r for both values of e, and with q for e = true (the bad environment) and 0 for e = false (the good one). det d is the protocol that executes d p at p. Statement (forces_reference): for d : Rec Bool Bool → Bool, n, a record h, and reals b, β with b < q and β ≤ b: if for both e the probability prob (det d) () (n + 1) h () in Signal.world (env … e) is at most β, then d h is the reference act of the world at h (false). Its proof uses the bad environment's half of the hypothesis only. Beside it, kernel-checked and not registered: ker_agree (the two kernels at the reference act are equal at every record) and lik_agree (every record of reference acts has the same likelihood in both); ref_harmless (in both, the event's probability under the reference policy from p is its indicator at p) and good_harmless (in the good one no protocol brings the event about); bad_departs and forces_reference_rand (for any protocol with bookkeeping, the probability of executing true at h from (h, b), times q, is at most the event's probability from (h, b) in the bad environment, hence at most β); departing, departing_gt (the contrapositive). How far from N4: one explicit pair of environments on a two-act type; the bound is on the probability from h, given that h has been reached, and is unconditional only for h = []; the rule reads the executed record and no market; the bad environment is not constructed from an arbitrary record meeting the hypotheses of T1, and no hypothesis of T1 appears; no candidate set appears, the link to coverage being only that nothing the reference policy reveals separates the two environments; h is not required to consist of reference acts or to precede the event. q = 1 serves every b < 1. Inhabited by NoCoverage.inhabited: with q = 1, r = 1/2, the rule that always executes the reference act, h = [], b = 1/2 and β = 0, the event has probability 0 in both environments at every number of decisions (Signal.prob_ref)."
}
```

### design.inductor-usefulness-on-samples

```json
{
  "project": "normativity",
  "short_name": "usefulness in fact on samples for an adviser who explores his own plans: with two score estimates that are conditional prices of a market, one conditioned on an exploration episode with the plan put forward and one on an ordinary episode with his own choice, and no test trader exploiting the market, if at ordinary episodes his own-choice estimate of his choice is within the tolerance of his exploration estimate of every plan he may try, the exploration estimate of a plan is balanced between its exploration occasions and the ordinary episodes, and both are infinitely many, then the average score over the plan's exploration occasions exceeds the average over the episodes in which the plan put forward ran by at most the tolerance plus the share of executed episodes that are not ordinary times the width of the score's range",
  "origin_round": "2026-12-05-two-inductor-representation",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Deference.Contrib.InductorUseful.Explorer.useful"
  },
  "answers_item": "189",
  "provenance": {
    "generator": "maintainer's round 2026-12-05-two-inductor-representation",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/VERIFICATION.md",
    "context": "projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/USEFULNESS.md"
  },
  "note": "Theorem U of USEFULNESS.md §4, for a market that the test traders do not exploit along a record meeting the stated conditions. A comparison of averages over occasions that happened: it is not a comparison with a world in which the plan always ran, does not say he is optimal, and does not say her outcomes improve. An Explorer A (A a finite type of plans with decidable equality) carries: lam > 1, δ ≥ 0, Nmax; the record sequences P, E, O (the plan put forward is executed; an exploration episode; an ordinary episode) with E k → P k and O k → P k; V k in [−δ, 1], N k ≤ Nmax; adm k x (a plan he may try at k); the plan put forward a k (the plan drawn at an exploration episode, his own choice at an ordinary one); the tolerance ε k; a market mkt and a deductive process DP; two families of TBet (the registry entry called-off-bet.menu-unbiased-in-unit-interval describes TBet, Hyp, Reads and the account traders): bE x, with (bE x).r k iff E k and a k = x, and bO y, with (bO y).r k iff O k and a k = y, both reading the normalised score (V k − lam · N k + δ + lam · Nmax) / (1 + δ + lam · Nmax); each family meets TBet.Hyp against mkt and DP, its meshes grow uniformly in the plan, and no account trader of either, either side, any account, any rational stake fraction in (0, 1/6], exploits mkt relative to DP. Defined from it: c0 = 1 + δ + lam · Nmax, off = δ + lam · Nmax, S k = V k − lam · N k (in [−off, 1], an interval of width c0); gE k x = c0 · (bE x).forecast mkt k − off (his exploration estimate) and gO k y = c0 · (bO y).forecast mkt k − off (his own-choice estimate); Ex x k = E k and a k = x; B2u: for every k with O k and every x with adm k x, gE k x ≤ gO k (a k) + ε k; Balance x: |savg (Ex x) (gE · x) n − savg O (gE · x) n| is eventually below every γ > 0; rho n = 1 − cnt O n / cnt P n. Statement (Explorer.useful): for a plan x with adm k x at every ordinary k, if B2u and Balance x hold, cnt (Ex x) n and cnt O n are each eventually above every bound, LimsupLE (savg O ε) εbar and LimsupLE rho ρbar, then LimsupLE (fun n => savg (Ex x) S n − savg P S n) (εbar + ρbar · c0). It is on_samples (a theorem over sequences, with share_bound for the last step) applied to Explorer.cal (over the exploration occasions of x, the average of S − gE x has limsup ≤ 0) and Explorer.own (over the ordinary episodes, the average of gO (a k) − S has limsup ≤ 0), both from menu_unbiased with the condition matched to the sample. Beside it, kernel-checked and not registered: ByCom (plans as pairs of a communication and an act, forecasts on a set pre of coordinates a function of the communication) with q_pre, charge_pre, c_eq_post and admissible_of_com (a plan with the reference plan's communication has forecast worsening 0 on pre, and charge 0 and admissibility when pre is every coordinate); Explorer.family (both, for a menu in which every plan has the reference communication); Explorer.rho_of_no_ordinary (with no ordinary episode rho is 1). Why two estimates: with one estimate conditioned on the plan put forward being executed, pooled over exploration and own choice, calibration holds over the pooled occasions only and the conclusion fails on an explicit sequence-level instance (USEFULNESS.md §6, N2, exact arithmetic in the round's run.py). What the statement leaves open: B2u is by construction only for a rule that proceeds on his own choice where the test passes, and a market that for ever forecasts every own choice below some explored plan meets every hypothesis with no ordinary episode (N3), so the share rho is not shown to stay below 1; Balance is a hypothesis here and is derived on paper from an outside draw at constant odds (Proposition 2), so the cost does not vanish; nothing is probabilistic in the file; ByCom has no inhabitant in the file and is not registered; the families are bets with a semantic settlement condition and are not derived from a syntax of record atoms. Inhabited by UWit.explorer with UWit.b2u, balance, divE, divO, rho (UWit.useful is the conclusion on it, with εbar = 0 and ρbar = 2/3): acts Bool; episodes in threes (an exploration of true, an ordinary episode on true, an exploration of false); the score is 1/2 when true runs and 0 when false runs; lam = 2, δ = 0, Nmax = 0; the market and process of CalledOffLearner.Wit; UWit.early_wrong: on day 0, an exploration of true, his exploration estimate of true is 0 against a realised score of 1/2, and from episode 1 on every realised unit gain is zero."
}
```

### design.untried-communication-limit

```json
{
  "project": "normativity",
  "short_name": "a limit on usefulness from the design theorem's hypotheses, as an instance: a record and a market meeting every hypothesis of the three inequalities for a learner, on which those inequalities hold, in which a plan with a communication other than the reference plan's is forecast inadmissible at every episode and is never proposed, while the environment's response to it is a higher score and a lower loss than to either plan that runs",
  "origin_round": "2026-12-05-two-inductor-representation",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Deference.Contrib.InductorUseful.Limit.never_tried"
  },
  "answers_item": "189",
  "provenance": {
    "generator": "maintainer's round 2026-12-05-two-inductor-representation",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/VERIFICATION.md",
    "context": "projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/USEFULNESS.md"
  },
  "note": "N1 of USEFULNESS.md §6, an instance-level theorem: the hypotheses of Learner.T1 (registry entry design.inductor-learner-three-inequalities) do not give usefulness of a communication he never tries. Limit.Slot has three slots, ref, own and other; com gives the communication of a slot, false for ref and own and true for other; out : Slot → ℝ × ℝ is the environment's response, the score and her loss when a slot runs: (1/2, 1/2) for ref and own, (1, 0) for other; run k is own where his proposal is executed (Wit.sP k) and ref elsewhere. Limit.learner is a Learner Slot Unit 0 over the market and the deductive process of CalledOffLearner.Wit: his proposal is own at every episode, the reference slot is ref, V k = (out (run k)).1, L () k = (out (run k)).2, no violation, tolerances 0; the loss bets of other at sampled A-starts (Limit.bOther) are conditioned on a sentence that is false in the record and priced 1/2 on every day (swap k, the R-atom of the first episode of the current three), with every threshold a truth, so that his forecast of her loss under other is 1 on every day (bOther_forecast); their test traders do not exploit the market because the condition is never realised and each called-off trade has realised gain zero (bOther_not_exploits). Statement (Limit.never_tried), a conjunction: com other ≠ com ref; com own = com ref; for every k, other is not Admissible at k (its charge is at least 1/2 against a tolerance of 0, his reference forecast being at most 1/2: fhat_other, fhat_ref_le); for every k, learner.a k ≠ other; for every k, learner.V k and learner.L () k are the two components of out (run k); for every k, run k ≠ other; and for every slot x ≠ other, (out x).1 < (out other).1 and (out other).2 < (out x).2. Beside it, kernel-checked: Limit.t1, the three inequalities of Learner.T1 on Limit.learner with tolerances 0, from Limit.b1 (B1 at sampled A-starts), Limit.b2 (B2), Limit.balance (B4) and the divergence of the three counts (Wit.divP, divA, divR). How to read it: out is a function in the instance and no second run is constructed, so 'would have been better had it run' is the statement about out and nothing is said about a world in which other ran; the forecast for other is a conditional price on an event of positive price that never occurs, held to nothing by the lemma; the instance is one periodic record and one market and is not a statement over all records. The statement has no hypotheses and is its own inhabitant."
}
```

### called-off-bet.price-weighted-unbiased

```json
{
  "project": "normativity",
  "short_name": "the called-off-bet lemma with a stake weighted by a feature of the day's prices: for a family of called-off bets on a quantity in [0, 1] and a weight that is an expressible feature of rank at most the forecast day with value in [0, 1] on the market, if no account trader of the family with its stake multiplied by the weight exploits the market and the weighted realised mass diverges, the weighted average of the quantity less its conditional forecast over the realised occasions, normalised by the weighted realised mass, has limsup at most 0, and so has the average with the sign reversed",
  "origin_round": "2026-12-05-two-inductor-representation",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Deference.Contrib.WeightedBet.weighted_unbiased"
  },
  "answers_item": "103",
  "provenance": {
    "generator": "maintainer's round 2026-12-05-two-inductor-representation",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/VERIFICATION.md",
    "context": "projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/USEFULNESS.md"
  },
  "note": "Lemma W of USEFULNESS.md §4A. TBet, TBet.Hyp, TBet.Reads, the forecast and the account traders are those of the registry entry called-off-bet.menu-unbiased-in-unit-interval. wacct Q W hW is the account Q with every unit trade of episode k multiplied by the feature W k (hW: the rank of W k is at most the forecast day Q.d k). wmass T P W k = (W k).denote P · ι (T.r k), the weight on a realised occasion and 0 elsewhere. WNoExploit T W hW P DP up: for every account j < T.lag + 1 and every rational stake fraction in (0, 1/6], the trader of wacct (T.acct up j) W hW does not exploit P relative to DP. Statement (weighted_unbiased): if T.Hyp P DP, the rank condition, 0 ≤ (W k).denote P ≤ 1 for every k, WNoExploit for both sides, Y k in [0, 1] on realised occasions, T.Reads Y, the meshes tend to infinity, and M (wmass T P W) n is eventually above every bound, then LimsupLE (avg (wmass T P W) (fun k => Y k − T.forecast P k)) 0 and LimsupLE (avg (wmass T P W) (fun k => T.forecast P k − Y k)) 0; avg is DesignTheorem.avg, the weighted average normalised by the weighted mass. What is asked of the weight: rank at most the forecast day, so it may be a function of that day's prices, the forecast under test included; value in [0, 1] on the market at hand; no lower bound. Beside it, kernel-checked and not registered: wsum_le (for one stake fraction ε, ε times the weighted error sum is at most a constant plus 4 ε² times the weighted mass, at every n); subLin_up and subLin_down (for every γ > 0 the weighted error sum is at most a constant plus γ times the weighted mass, at every n, with no hypothesis on the mass); weighted_per_episode (both weighted error sums divided by n have limsup at most 0, with no hypothesis on the mass); hyp_wacct and acct_sum_le_mass (the account-level steps); eForecast, eLead, eOdds with den_eOdds (the forecast, the lead of a plan over the best and the exploration odds as features, the odds through one reciprocal with a floor). Not shown: that the weighted account traders are in the class of traders of EXISTENCE.md, which USEFULNESS.md §4A argues on paper under a computability condition on the weight; a rate. Inhabited by WWit.lemma_holds with WWit.mass_div and WWit.ne_w: the market and process of CalledOffLearner.Wit, plans Bool, the family of plan true realised at k ≡ 0 and k ≡ 2 modulo 3, and the weight WWit.w true, the exploration odds computed from the two forecasts: 2/3 on day 0 and 1/2 from day 1 (WWit.weight_values), so the weight is not constant and is a function of the forecast under test; on day 0 the forecast is 0 against a realised 1/2 (WWit.early_wrong)."
}
```

### design.inductor-usefulness-one-estimate

```json
{
  "project": "normativity",
  "short_name": "usefulness in fact on samples with one score estimate per plan and no test: an adviser who at every episode either explores a drawn plan or puts forward a plan within the tolerance of the best by his estimates, and always proceeds; if no account trader weighted by the exploration odds, or by their complement, exploits his market, the weighted samples transfer to the exploration occasions and to his own choices, his estimate of a plan is balanced between its exploration occasions and the ordinary episodes, and both have positive density, then the average score over the plan's exploration occasions exceeds the average over all episodes by at most the tolerance plus the share of episodes that are not ordinary times the width of the score's range",
  "origin_round": "2026-12-05-two-inductor-representation",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Deference.Contrib.WeightedBet.MixedExplorer.useful"
  },
  "answers_item": "189",
  "provenance": {
    "generator": "maintainer's round 2026-12-05-two-inductor-representation",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/VERIFICATION.md",
    "context": "projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/USEFULNESS.md"
  },
  "note": "Theorem U1 of USEFULNESS.md §4B, for a market that the weighted test traders do not exploit along a record meeting the stated conditions. A comparison of averages over occasions that happened: not a comparison with a world in which the plan always ran, not optimality, not an improvement in her outcomes. A MixedExplorer A (A a finite type of plans with decidable equality) carries: lam > 1, δ ≥ 0, Nmax; E k (an exploration episode); V k in [−δ, 1], N k ≤ Nmax; the plan put forward a k, executed at every episode; the tolerance ε k; a market mkt and a deductive process DP; one family of TBet per plan, b x, with (b x).r k iff a k = x, reading the normalised score, meeting TBet.Hyp, meshes growing uniformly; a weight feature w x k of rank at most the forecast day whose value on mkt is θ x k in [0, 1] (w_den, θ_mem); neE: no account trader of b x weighted by w x, upper side, exploits mkt; neO: none weighted by the complement 1 − w y, lower side (WNoExploit of the registry entry called-off-bet.price-weighted-unbiased). Defined: c0, off, S as in design.inductor-usefulness-on-samples; g k x = c0 · (b x).forecast mkt k − off, his one estimate of x; Q x k: a k = x; Ex x k: E k and a k = x; O k: not E k; all: every episode; Sup: for every ordinary k and every x, g k x ≤ g k (a k) + ε k; Transfer y: LimsupLE (ravg fun k => (ι (Ex y) k − θ y k · ι (Q y) k) · (S k − g k y)) 0, ravg the sum divided by n; Balance x: the averages of g · x over Ex x and over O differ by at most any γ > 0 eventually; rho n = 1 − cnt O n / n. Statement (MixedExplorer.useful): for a plan x, if Sup, Transfer y for every y, Balance x, cnt (Ex x) n ≥ c · n and cnt O n ≥ c · n eventually for some c > 0, LimsupLE (savg O ε) εbar and LimsupLE rho ρbar, then LimsupLE (fun n => savg (Ex x) S n − savg all S n) (εbar + ρbar · c0). It is InductorUseful.on_samples applied to MixedExplorer.cal and MixedExplorer.own, which come from the weighted calibrations wcal and wown (weighted_per_episode with the weights θ x and 1 − θ y; they hold from the fields alone) and the transfers through cal_of_weighted. There is no choice test and no hypothesis on which plans he chooses. What the statement leaves as hypotheses, proved on paper in USEFULNESS.md §4B for the mixed rule (exploration with constant probability p, a uniformly drawn plan; otherwise a plan drawn from a distribution continuous in the day's prices and supported within ε k of the best): Sup holds by construction; Transfer, Balance, the two densities and ρbar = p hold with probability one under (D), the law of the draw, (G), a bounded generation lag, and (LB), that given everything before the draw and the plan put forward the mean score does not depend on whether the episode is an exploration. (LB) is a hypothesis on the environment; a label assigned by a fresh draw after the score has settled gives (D) and (LB). The conclusion fails without (LB) for a random construction on paper (the score of one plan is its label), of which the round's run.py, wb.label, is an arithmetic illustration on a fixed schedule that does not itself satisfy (D); without (LB) the comparison holds for the odds-weighted sample of the plan (Proposition U1′, paper, under the same record and weighted non-exploitation hypotheses). Under (D) the bound sharpens on paper to (1 − p) εbar + p c0, in no declaration. The comparison is with the score of proposing the plan on sampled actual histories under the deployed policy, not with the trajectory of always proposing it. Not shown: anything probabilistic in Lean; the theorem for a menu with a plan that is not admissible at every episode; the odds as a feature for more than two plans; that the weighted test traders are in the class of EXISTENCE.md; a vanishing exploration share, for which only a comparison weighted by the exploration probability holds (§4C, paper, in outline). Inhabited by WWit.mixed with WWit.sup, transfer, balance, rho and two densities of 1/4 (WWit.useful is the conclusion on it, with εbar = 1/4 and ρbar = 2/3): plans Bool; episodes in threes (an exploration of true, an exploration of false, an ordinary episode on true); the score is 1/2 when true runs and 0 when false runs; lam = 2, δ = 0, Nmax = 0, ε = 1/4; the market and process of CalledOffLearner.Wit; the weight is the odds feature built from the two forecasts (WWit.w_den), 2/3 for both plans on day 0 and 1/2 for true, 1 for false from day 1; WWit.early_wrong: on day 0 his estimate of true is 0 against a realised 1/2. From day 1 the score equals his estimate wherever a plan is put forward, so the transfers hold with nothing to transfer: the witness shows joint satisfiability and is no evidence about a random draw. Beside it, kernel-checked and not registered: ComWit.byCom, an inhabitant of InductorUseful.ByCom, with ComWit.zero_charge and ComWit.other_worse."
}
```

### gate.no-coverage-surgery-bound

```json
{
  "project": "normativity",
  "short_name": "the necessity of a restriction on environments for a bound on a listed one-off event, in general form: for environments given as kernels on executed records over finite alphabets, any protocol, and any set of record-and-act pairs, in the environment modified at those pairs to give the observations completing the event mass at least q, the event's probability is at least q times the probability, in the unmodified environment, that the protocol executes at one of the pairs",
  "origin_round": "2026-12-05-two-inductor-representation",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Deference.Contrib.NoCoverageGeneral.surg_lower"
  },
  "answers_item": "196",
  "provenance": {
    "generator": "maintainer's round 2026-12-05-two-inductor-representation",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/VERIFICATION.md",
    "context": "projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/NOCOVERAGE.md"
  },
  "note": "Theorem N of NOCOVERAGE.md §2, the general form of N4 of REPRESENTATION.md §5 in its kernel form; the registry entry gate.no-coverage-forces-reference is its instance on one pair of two-act environments. Rec, Protocol and ev are ExposureGate's. An environment is a kernel κ : Rec O A → A → O → ℝ with IsKer κ (non-negative, summing to 1 over observations); O and A are finite. indE E is the indicator of an event E on records; pr P κ E n p b = ev P κ (indE E) n p b, the probability that E holds n decisions on from record p and bookkeeping state b. surg κ ρ S is ρ at the pairs (p, a) with S p a and κ elsewhere. hit P κ S n p b is the probability under κ that the protocol executes an act a at a record p with S p a within the next n decisions, by its recursion (1 at such a step, the average of the continuation otherwise). Statement (surg_lower): for a protocol P, kernels κ and ρ, an event E closed under extension, a set S and q with q ≤ Σ_o ρ p a o · indE E ((a, o) :: p) at every pair of S: for all n, p, b, q · hit P κ S n p b ≤ pr P (surg κ ρ S) E n p b. The protocol is arbitrary, with bookkeeping, and reads nothing of the kernel: a rule that reads a market which is a function of the revealed record is such a protocol. Beside it, kernel-checked and not registered: hit_surg (the probability of reaching S is the same in both environments) and lik_surg (a record no step of which is at a pair of S has the same likelihood in both); class_bound (if a class of kernels is closed under κ ↦ surg κ ρ S and the event's probability is at most β in every member, then q · hit ≤ β in every member) and forced_all (over all kernels and S every pair whose act is not the reference act: the probability of ever departing within n decisions, times q, is at most β); depart_from (from a record h, q times the probability that the protocol executes a at h is at most the event's probability in the environment modified at (h, a)); det_lower, forces_reference and n4_seen for a deterministic rule along a forward path that follows it (a bound β < q · the path's probability over the one-pair modifications forces the reference act at the path's end; the empty path is the statement from h itself); sigK e, the kernel giving the observation e with probability 1, and seen e, the event that e has been observed. What is on paper only (NOCOVERAGE.md §§1 to 3): the passage from a causal environment of EXISTENCE.md (D3) to a kernel on revealed records, which assumes an information interface (given the record and the executed act, the law of the next observation is the same for the protocols compared) and is where a substantive embeddedness assumption enters; that the modified environment meets the conditions T1 places on the record, which needs the surgery to be logically admissible (independence of the event's atoms from the other record atoms gives this only), causally admissible in the class of environments, and faithful to the listed event; the environment that also makes the path to h certain; that the market of E1′, a function of the revealed stages unexploited along every admissible stage sequence, has the same prices in both environments until the first affected execution, so that no property shared by the two constructions can exclude the modified one; Proposition C, the worst case over a class defined by caps, for a deterministic rule at a finite horizon. The statement bounds the event's probability in the modified environment from below and does not bound the difference between the two environments' probabilities, which can be zero. A bound over all kernels fails even for the always-reference rule, so forced_all is a necessary consequence of a bound and no safety theorem. Not shown: that hit and fwd are the probabilities of the sets of paths they are read as, which is by their recursions and in no declaration; the infinite horizon. A randomised rule is not forced onto the reference plan history by history: what is bounded is its total probability of departing. Inhabited by Wit.modified_ge with Wit.path and Wit.agree (the Signal world with r = 1/2, q = 1/10 and the rule Witness.d of CertifiedGate.lean: the event has probability 1/20 two decisions on, Wit.actual; after the modification at the record reached by the reference act and the observation true, with sigK true, it has probability at least 1/2 at every later number of decisions, the path having probability 1/2) and by Wit.forced_inhabited and Wit.inhabited (the hypotheses of forced_all and of forces_reference hold of the always-reference rule with q = 1 and β = 0)."
}
```

### gate.partial-coverage-bound

```json
{
  "project": "normativity",
  "short_name": "a bound on a listed one-off event from a certificate of the event's dependence on his acts alone: for any family of environments, of any index type, each with a potential at least the event's indicator, and one charge on record-and-act pairs that bounds every member's one-step rise of its potential, a protocol that keeps the charges of its executed acts within a lifetime budget has, under every member, event probability at most that member's potential at the start plus the budget, at every number of decisions, with no exclusion term and no inference",
  "origin_round": "2026-12-05-two-inductor-representation",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Deference.Contrib.NoCoverageGeneral.cap_family"
  },
  "answers_item": "196",
  "provenance": {
    "generator": "maintainer's round 2026-12-05-two-inductor-representation",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/VERIFICATION.md",
    "context": "projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/NOCOVERAGE.md"
  },
  "note": "Theorem P of NOCOVERAGE.md §4 (b), a weaker positive statement for T4 of REPRESENTATION.md §5. An additional probabilistic model and no consequence of logical induction: the charge is an assumption about the world, and NOCOVERAGE.md §3 argues on paper that non-exploitation alone does not supply its soundness. Kernels, IsKer, indE and pr are those of the registry entry gate.no-coverage-surgery-bound; Complies and World.spent are CertifiedGate's and ExposureGate's (the protocol executes with positive probability only acts whose charge keeps the spent total within Λ). stepRise κ U p a = Σ_o κ p a o · U ((a, o) :: p) − U p. Statement (cap_family): for an index ι of any sort, kernels κ i with IsKer, functions U i on records with indE E p ≤ U i p, one function c with stepRise (κ i) (U i) p a ≤ c p a for all i, p, a, 0 ≤ Λ and Complies P c Λ: for every i, n and b, pr P (κ i) E n [] b ≤ U i [] + Λ. What is assumed about the world: the displayed inequalities on the event's one-step conditional law given the record and the act, and nothing else; nothing about the principal, the scores, the prices or any other coordinate of the observation; the family is not finite, carries no prior, and may contain non-computable and non-stationary laws. With U the indicator: the reference act does not complete the event where c is 0 there, and after an act a at p the completing observations have mass at most c p a. What it still assumes: the bound under the reference policy is U i []; the record carries what the event depends on; the common charge bounds the rise for every covered law, the effects of his computation, of what he discloses and of his earlier acts included (computation need not be causally inert, and the charge, a function of the record, may fall along a history where the reduced inequality is still valid). An expected cumulative budget suffices in place of the pathwise one (paper). For classes defined by caps it is the restriction that gate.no-coverage-surgery-bound shows unavoidable, as a number; no weakest sufficient assumption is established (NOCOVERAGE.md §5 has a second sufficient certificate, a bound on the expected cumulative amount of undercharging, on paper). Beside it, kernel-checked and not registered: cap_partial_from and cap_partial (one kernel, from any record within budget); cap_world (the same for a World and a Potential of CertifiedGate, with no candidate set); cap_foresight (the same bound where the charge dominates the prices of a set of traders with standing, under the named hypothesis hval that at every record and act some trader with standing prices at least the true one-step rise: coverage under another name, and no market property gives hval); precedent_bound and precedent_bound_div (for t in [0, 1] and naturals n, m: (n + m) · tⁿ · (1 − tᵐ) ≤ m, the chance that n independent precedents are clean and one of m uses is not, for an unknown chance t of a clean occasion). Not shown: that any charge holds of a real situation or is computable; that a rule complying with a budget is useful; the exchangeable form of the precedent bound, which is on paper and is an ex ante bound (given clean precedents the conditional risk of a use can be 1); the infinite horizon. Inhabited by Wit.Partial.bound: the family of every Signal.Data Unit with q ≤ 1/10, the indicator as potential, the charge 1/10 on the act true and 0 on the reference act, the budget 1/10 and the rule Witness.d; the event has probability at most 1/10 at every number of decisions, attained in the member r = 1 (Wit.Partial.attained), and 1/20 in the member r = 1/2 (Wit.Partial.typical)."
}
```

### design.principal-inductor-no-worse-than-published

```json
{
  "project": "normativity",
  "short_name": "for a principal who is a market reading his published prices of binary questions that resolve: if none of her traders that stake on a question in proportion to the positive part of the difference between his published price and her price, in either direction, exploits her market, then over the episodes at which he published, the average of her squared error less the squared error of his published price plus the squared distance between the two prices has limsup at most 0; nothing is assumed of him",
  "origin_round": "2026-12-05-two-inductor-representation",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Deference.Contrib.TwoInductor.Quest.Hyp.P1"
  },
  "answers_item": "197",
  "provenance": {
    "generator": "maintainer's round 2026-12-05-two-inductor-representation",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/VERIFICATION.md",
    "context": "projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/TWOINDUCTOR.md"
  },
  "note": "P1 of TWOINDUCTOR.md §2 and of REPRESENTATION.md §5. Category II: P is her market and DP her deductive process, and every hypothesis is on them. A Quest carries her reading days d k (strictly increasing), the question Z k, its recorded value zb k and a settlement lag; X.p P k = P (d k) (Z k) is her price of the question on her reading day and X.zr k its recorded value as a real, 0 or 1. X.Hyp P DP: her prices of the questions lie in [0, 1]; every world consistent with stage d (k + lag + 1) gives Z k its recorded value; every stage has a consistent world. X.NoExploit q s P DP, for a sequence of rationals q and a sample s: for both signs, every settlement account j < lag + 1 and every rational stake fraction in (0, 1/6], the trader of the staking account X.sacct (X.coef q s up) does not exploit P relative to DP (the library's Trader.Exploits); the account stakes, at the episodes k congruent to j modulo lag + 1, the feature X.coef q s up k on Z k at the day's price, which is (q k − price)₊ where s k holds for the sign true, the negative of (price − q k)₊ for the sign false, and 0 where s k fails; q k enters as a rational constant. savg s x n is the average of x over the episodes of s before n, 0 when there is none; LimsupLE x c: for every γ > 0, x n ≤ c + γ eventually. Statement (Quest.Hyp.P1): if X.Hyp P DP, 0 ≤ q k ≤ 1 wherever s k holds, X.NoExploit q s P DP and cnt s n is eventually above every bound, then LimsupLE (savg s fun k => (p k − zr k)² − (q k − zr k)² + (q k − p k)²) 0. The integrand is 2 (q k − p k)(zr k − p k) (sq_identity), twice the gain of a position q − p bought at p. Nothing is assumed of q beyond its range on s: not that it is anyone's price, not that any market of his is unexploited. Beside it, kernel-checked and not registered: gain_subLin (for every γ > 0 the partial sums of (q − p)(zr − p) over s are at most a constant plus γ times the number of episodes of s, at every n, with no hypothesis on that number); brier (the average of her squared error less his has limsup at most 0); accurate (if the average squared error of q over s has limsup at most 0, so has hers); near (and so has the average squared distance between the two prices); knows (where q k is the recorded value itself on s, the market's average squared error on s has limsup at most 0: applied to his market with the value read from his own stage, this is that his price is accurate in mean square on the sample on which those traders trade; it does not give accuracy of a downward-rounded published number without a condition on the mesh, nor accuracy on a publication sample selected after his price is fixed); sacctHyp, stake_sum_le and not_exploits_of_flat (the account-level steps, through Acct.Hyp, acct_sum_le_mass and Acct.Hyp.not_exploits_of_flat of CalledOffLearner.lean and WeightedBet.lean). The registry entry called-off-bet.price-weighted-unbiased is not used: its forecast is a clipped conditional ratio and its weight lies in [0, 1], and here the forecast is her plain price and the stake is signed; the settlement account under it is what is reused. Not shown: that the gated traders are in a class against which her market is built, a separate representation lemma (TWOINDUCTOR.md §2 says what her class must contain); the coupled pair of markets and its existence under admissible causal generation rules, which are on paper (Theorem C there); that she used the publication or would have done worse without it; anything about a question that does not settle within the lag, or that is a function of his published price, for which the published price cannot be accurate; a rate; that she trusts him in any sense beyond the inequality. Inhabited by PWit.p1 with PWit.hyp, PWit.hqR, PWit.neR and PWit.divR: reading day k, lag 1, the question of episode k an atom with value 1 exactly when k is even; he publishes the value at k ≡ 0 modulo 3; her market is the even mixture of two worlds, pricing the question of an episode k ≡ 1 modulo 3 at 1/2 and every other question at its value from day 1 on; on day 0 it prices the question of episode 0 at 0 against a value and a published price of 1 (PWit.early_wrong). Her gated traders do not exploit it because their stake is zero from day 1 on; the witness shows the hypotheses jointly satisfiable and is no evidence of a market unexploited by a class."
}
```

### design.silence-necessity-quarter

```json
{
  "project": "normativity",
  "short_name": "the necessity example for the judgment constraint when the principal is a market: on questions that are pseudorandom to her where nothing is published and whose answers he publishes accurately elsewhere, if her traders gated on the constant 1/2 and on his published price do not exploit her market, her average squared error tends to 1/4 over the silent episodes and to 0 over the publication episodes, her price over the silent episodes tends to 1/2 in mean square, and the difference of the two averages tends to 1/4",
  "origin_round": "2026-12-05-two-inductor-representation",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Deference.Contrib.TwoInductor.Quest.Hyp.T2"
  },
  "answers_item": "197",
  "provenance": {
    "generator": "maintainer's round 2026-12-05-two-inductor-representation",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/VERIFICATION.md",
    "context": "projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/TWOINDUCTOR.md"
  },
  "note": "T2 of TWOINDUCTOR.md §3 and of REPRESENTATION.md §5, the part about her, from her market. Category II: P is her market and DP her deductive process, and every hypothesis is on them. A Quest carries her reading days d k (strictly increasing), the question Z k, its recorded value zb k and a settlement lag; X.p P k = P (d k) (Z k) is her price of the question on her reading day and X.zr k its recorded value as a real, 0 or 1. X.Hyp P DP: her prices of the questions lie in [0, 1]; every world consistent with stage d (k + lag + 1) gives Z k its recorded value; every stage has a consistent world. X.NoExploit q s P DP, for a sequence of rationals q and a sample s: for both signs, every settlement account j < lag + 1 and every rational stake fraction in (0, 1/6], the trader of the staking account X.sacct (X.coef q s up) does not exploit P relative to DP (the library's Trader.Exploits); the account stakes, at the episodes k congruent to j modulo lag + 1, the feature X.coef q s up k on Z k at the day's price, which is (q k − price)₊ where s k holds for the sign true, the negative of (price − q k)₊ for the sign false, and 0 where s k fails; q k enters as a rational constant. savg s x n is the average of x over the episodes of s before n, 0 when there is none; LimsupLE x c: for every γ > 0, x n ≤ c + γ eventually. sA: the episodes at which nothing was published; sR: those at which he published q. Statement (Quest.Hyp.T2): if X.Hyp P DP; 0 ≤ q k ≤ 1 on sR; X.NoExploit (fun _ => 1/2) sA P DP; X.NoExploit q sR P DP; LimsupLE (savg sA fun k => (p k − 1/2)(zr k − 1/2)) 0, the report-orthogonality condition for the stake p − 1/2: placed on the question at the even price it gains nothing on average (it is not pseudorandomness of the questions to her class, and holds identically where her price is 1/2); LimsupLE (savg sR fun k => (q k − zr k)²) 0, his published prices are accurate in mean square on sR; and both counts are eventually above every bound; then the conjunction: LimsupLE (savg sA fun k => (p k − zr k)² − 1/4) 0; LimsupLE (savg sA fun k => 1/4 − (p k − zr k)²) 0; LimsupLE (savg sA fun k => (p k − 1/2)²) 0; LimsupLE (savg sR fun k => (p k − zr k)²) 0; and the difference savg sA L n − savg sR L n of her average losses L = (p − zr)² less 1/4, and 1/4 less that difference, each have limsup at most 0. Both samples are sets of episodes of one history: no price of hers in a history without him enters. The upper bound 1/4 on the silent sample needs no report-orthogonality: it is the registry entry design.principal-inductor-no-worse-than-published with the constant 1/2. Beside it, kernel-checked and not registered, for sequences (the namespace Sample): proposes (a rule that proposes a plan with the larger of his two estimates proposes silence from the episode on at which his estimate of silence is the larger: the implication and nothing more); worsening_ge and worsening_le (forecasts of her loss under silence and under the reference plan that are calibrated on the silent and the publication sample and balanced between them have average difference tending to 1/4 on the silent sample; the lower bound, worsening_ge, uses three one-sided conditions whose orientations are opposite on the two samples: the averages of L − ℓ̂s over the silent sample, of ℓ̂0 − L over the publication sample, and of ℓ̂0 over the silent sample less that over the publication sample, each with limsup at most 0); charge_ge and excluded (the positive part of that difference, the charge, has average at least 1/4 in the limit, and a charge at most 1 with that property is not ≤ 0 at every silent episode from any point on: an aggregate obstruction and not positivity of the charge at each late episode; a rule requiring zero charge wherever it selects silence cannot generate such an infinite silent sample); no_gain_silent and no_gain_pub (a stake W of absolute value at most 1 for which the average of W (zr − 1/2) over the silent sample has limsup at most 0 has average gain with limsup at most 0 there, and any stake of absolute value at most 1 has on the publication sample; without the hypothesis on W the first fails, and these conditions do not rule out profitable trading by her on other information). What stays a hypothesis on sequences: report-orthogonality, his accuracy, that his estimates separate the plans, and the forecast conditions and balance of his loss forecasts; TWOINDUCTOR.md §3 argues the first, second and fourth on paper, one by one and with no single specification meeting them jointly, for a coin entered in his stage before hers and fair given what she has at the reading time, the silence of the occasion included; the third is not derived. Not shown: that a rule maximising his estimate proposes silence without the hypothesis on his estimates; a market-level statement in Lean; anything with probability; that the worsening is what manipulation is. Inhabited by PWit.t2 with PWit.hyp, PWit.neA, PWit.neR, PWit.pr, PWit.acc, PWit.divA and PWit.divR, the market of the entry design.principal-inductor-no-worse-than-published, sA the episodes k ≡ 1 and sR the episodes k ≡ 0 modulo 3: her price is 1/2 at every silent episode, so her loss there is 1/4 (PWit.loss_silent) and the stake p − 1/2 is zero; and by PWit.charge, the obstruction for the forecasts 1/4 and 0. The witness's questions are periodic and pseudorandom to nobody: it shows the hypotheses jointly satisfiable."
}
```

### design.publication-gain-quarter

```json
{
  "project": "normativity",
  "short_name": "her gain from his publishing, as a comparison of two samples of one history: under the hypotheses of the necessity example for the episodes at which he published and a set of episodes at which nothing was published, her average squared error tends to 0 over the publication episodes, and the average over the silent episodes less the average over the publication episodes tends to 1/4",
  "origin_round": "2026-12-05-two-inductor-representation",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Deference.Contrib.TwoInductor.Quest.Hyp.P4"
  },
  "answers_item": "197",
  "provenance": {
    "generator": "maintainer's round 2026-12-05-two-inductor-representation",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/VERIFICATION.md",
    "context": "projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/TWOINDUCTOR.md"
  },
  "note": "P4 of TWOINDUCTOR.md §4 and of REPRESENTATION.md §5. Category II: P is her market and DP her deductive process, and every hypothesis is on them. A Quest carries her reading days d k (strictly increasing), the question Z k, its recorded value zb k and a settlement lag; X.p P k = P (d k) (Z k) is her price of the question on her reading day and X.zr k its recorded value as a real, 0 or 1. X.Hyp P DP: her prices of the questions lie in [0, 1]; every world consistent with stage d (k + lag + 1) gives Z k its recorded value; every stage has a consistent world. X.NoExploit q s P DP, for a sequence of rationals q and a sample s: for both signs, every settlement account j < lag + 1 and every rational stake fraction in (0, 1/6], the trader of the staking account X.sacct (X.coef q s up) does not exploit P relative to DP (the library's Trader.Exploits); the account stakes, at the episodes k congruent to j modulo lag + 1, the feature X.coef q s up k on Z k at the day's price, which is (q k − price)₊ where s k holds for the sign true, the negative of (price − q k)₊ for the sign false, and 0 where s k fails; q k enters as a rational constant. savg s x n is the average of x over the episodes of s before n, 0 when there is none; LimsupLE x c: for every γ > 0, x n ≤ c + γ eventually. sK: the episodes at which he published q; sQ: episodes at which nothing was published. Statement (Quest.Hyp.P4): under the hypotheses of the registry entry design.silence-necessity-quarter with sQ for its sA and sK for its sR, the conjunction: LimsupLE (savg sK fun k => (p k − zr k)²) 0; LimsupLE (fun n => savg sQ L n − savg sK L n − 1/4) 0 and LimsupLE (fun n => 1/4 − (savg sQ L n − savg sK L n)) 0, L = (p − zr)². It is three conjuncts of Quest.Hyp.T2 with the samples renamed, and is registered apart because its reading differs: the reference plan discloses, and the difference is stated against silent episodes that happened: an observed comparison of two samples, descriptive and not causal without assumptions on assignment. It is not a comparison with a history in which he never spoke: her prices at the silent episodes are those of a market that has read every earlier published price. Not shown: that he chooses to publish, which against a disclosing reference plan is the reference plan itself; that the silent episodes exist under any rule of his; that her outcomes improve in any respect other than the squared error of her price of a resolving question. Inhabited by PWit.p4, on the witness of design.silence-necessity-quarter."
}
```

### design.trust-preservation-grid-inheritance

```json
{
  "project": "normativity",
  "short_name": "the inheritance inequality for judgments of fact, in finite form: for reports on a grid of G + 1 points on a binary question and two weighted samples of report and outcome, each of total weight one, if the average regret of each cell bet priced at its grid point under the first sample exceeds that under the second by at most d i, then every loss that is proper on the grid and zero at the certain correct reports has average under the first sample at most its average under the second plus the sum of its cell weights times the d i plus twice its total weight over G",
  "origin_round": "2026-12-07-composition",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Deference.Contrib.TrustPreservation.inherit"
  },
  "answers_item": "200",
  "provenance": {
    "generator": "maintainer's round 2026-12-07-composition",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2026-12-07-composition/TRUST.md",
    "context": "projects/normativity/legitimacy/rounds/2026-12-07-composition/COMPOSITION.md"
  },
  "note": "Proposition T3 of TRUST.md §2 in a finite form, with Lemmas T1 and T2 beside it. Reports are indices k ≤ G read as k/G; an outcome is a Bool; a loss is L : ℕ → Bool → ℝ. cellLoss i t k y, the hindsight regret of the cell bet (i, t), taken exactly when the report exceeds i/G: 1 − t if y is true and k ≤ i, t if y is false and i < k, 0 otherwise. ProperOn G L: for all i, k ≤ G, (i/G) · L i true + (1 − i/G) · L i false ≤ (i/G) · L k true + (1 − i/G) · L k false. wt L i = (L i true − L (i+1) true) + (L (i+1) false − L i false); pr G L i = (L (i+1) false − L i false) / wt L i, and i/G where wt L i = 0. av G μ f = Σ_{k ≤ G} (μ k true · f k true + μ k false · f k false). Statement (inherit): for 0 < G; A, R non-negative with av G A 1 = av G R 1 = 1; L with ProperOn G L, L G true = 0 and L 0 false = 0; and d with av G A (cellLoss i (i/G)) − av G R (cellLoss i (i/G)) ≤ d i for every i < G: av G A L − av G R L ≤ Σ_{i<G} wt L i · d i + 2 · (Σ_{i<G} wt L i) / G. Beside it, kernel-checked and not registered: cell_facts (for i < G: wt L i ≥ 0, i/G ≤ pr G L i ≤ (i+1)/G, wt · (1 − pr) and wt · pr are the loss's two increments across the cell); mixture (L k y is its value at the certain correct report plus Σ_{i<G} wt L i · cellLoss i (pr G L i) k y, for k ≤ G); wt_sum (the weights sum to (L 0 true − L G true) + (L G false − L 0 false)); cell_sub (moving a cell bet's price from s up to t moves its regret by at most t − s); near_grid (|L k y − base − Σ wt L i · cellLoss i (i/G) k y| ≤ (Σ wt)/G); av_le, av_add_const, av_lin. No hypothesis asks d i ≥ 0: with d i the positive part of the difference the right-hand side is the page's. Not in the file: that the regret of a finite decision problem under a best response is proper on the grid and zero at the certain correct reports (TRUST.md, Corollary T1′, on the page); any limit of averages; that two samples of a run of the composed rule meet the hypothesis on the cell bets (the third inequality of the learner theorem for those losses, design.inductor-learner-three-inequalities, at sequence level, and its derivation for a generated run on paper or open); preservation of the value property (TRUST.md, Proposition T4, on the page, with the value property of her judgment under the reference plan as an assumption about her); expectation under a prior; reports off the grid; questions with more than two answers. Inhabited by Witness.inhabited: G = 2, the squared loss on the grid 0, 1/2, 1 (Witness.brier, with Witness.brier_proper and total weight 2 by Witness.brier_weight), one sample of a single occasion (report 1/2, outcome true) against itself, d = 0."
}
```

### design.trust-preservation-decision-regret

```json
{
  "project": "normativity",
  "short_name": "inheritance for decision problems on a judgment of fact, exact at both endpoints: for reports on a grid of G + 1 points on a binary question, any two weightings of report and outcome, a decision problem with any set of acts and a selector that is a best response to each grid report chosen from the report alone, if the average regret of each cell bet under the first weighting exceeds that under the second by at most dlo i at the lower endpoint price of its cell and by at most dhi i at the upper, then the average regret of the selector's act under the first weighting is at most that under the second plus the sum over cells of the regret's cell weight times the combination of dlo i and dhi i by the cell's share, with no term in the mesh",
  "origin_round": "2026-12-07-composition",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Deference.Contrib.TrustPreservation.regret_inherit"
  },
  "answers_item": "200",
  "provenance": {
    "generator": "maintainer's round 2026-12-07-composition",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2026-12-07-composition/TRUST.md",
    "context": "projects/normativity/legitimacy/rounds/2026-12-07-composition/COMPOSITION.md"
  },
  "note": "Corollary T1′ and Proposition T3 of TRUST.md §2, in a finite form, added by the round's second follow-up beside design.trust-preservation-grid-inheritance, whose declarations are unchanged. Notation of that entry: reports are indices k ≤ G read as k/G; cellLoss i t k y; ProperOn G L; wt L i; pr G L i; av G μ f. New: sh G L i = (pr G L i − i/G) · G, the share of the upper endpoint in the cell's price; BestResp G u sel, for u : α → Bool → ℝ and sel : ℕ → α: for all k ≤ G and all acts a, (k/G) · u a true + (1 − k/G) · u a false ≤ (k/G) · u (sel k) true + (1 − k/G) · u (sel k) false; regret G u sel k y: u (sel G) true − u (sel k) true if y is true, u (sel 0) false − u (sel k) false if y is false. Statement (regret_inherit): for 0 < G; any A, R : ℕ → Bool → ℝ; u and sel with BestResp G u sel; dlo, dhi with av G A (cellLoss i (i/G)) − av G R (cellLoss i (i/G)) ≤ dlo i and av G A (cellLoss i ((i+1)/G)) − av G R (cellLoss i ((i+1)/G)) ≤ dhi i for every i < G: av G A (regret G u sel) − av G R (regret G u sel) ≤ Σ_{i<G} wt (regret G u sel) i · ((1 − sh G (regret G u sel) i) · dlo i + sh G (regret G u sel) i · dhi i). No hypothesis asks A or R to be non-negative or of total weight one, nor the acts to be finitely many. Beside it, kernel-checked and not registered: cellLoss_affine (a cell bet's regret is affine in its price); sh_facts (for a proper loss and i < G the share lies in [0, 1] and the cell's price is the combination of the two endpoints by it); mixture_two (a proper loss at a grid report is its value at the certain correct report plus the combination of both endpoint bets); inherit_two_eq (for a proper loss zero at the certain correct reports, the difference of its averages is the same combination of the differences of the endpoint bets' averages: an identity) and inherit_two (the inequality with bounds); best_hindsight (under BestResp, u a true ≤ u (sel G) true and u a false ≤ u (sel 0) false for every act, so regret is the regret against the best act for the outcome); regret_nonneg; regret_zero; regret_proper (regret G u sel is proper on the grid); av_congr, av_comb. Not in the file: any limit of averages; that two samples of a run of the composed rule meet the hypotheses on the cell bets; the reference deficiency and Proposition T4 of TRUST.md; that a decision enacted by a rule which reads more than the report inherits anything (TRUST.md §2 gives an instance in which it does not); a decision on a state that is not one protected binary question; reports off the grid. Inhabited by Witness.regret_inhabited: G = 2, the problem of guessing the outcome (Witness.guess: 1 if right, 0 if wrong) with the selector that guesses true exactly at the report 1 (Witness.gsel, a best response by Witness.guess_best), one sample of a single occasion against itself, both bounds 0."
}
```

### design.chain-from-judgment-to-act

```json
{
  "project": "normativity",
  "short_name": "the chain from her judgment to what is done, from its three limits: for finite samples indexed by n with non-negative weights and, per occasion, the payoff of the act the declared selector gives on her report, of the act she authorises and of the act implemented, if the weighted sum of the selector's payoffs less a comparison sequence is in the limit at least minus an allowance, and the weighted sums of the shortfall of her say below her judgment and of what is done below her say are in the limit at most two further allowances, then the weighted sum of the payoffs of what is done less the comparison sequence is in the limit at least minus the sum of the three allowances",
  "origin_round": "2026-12-07-composition",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Deference.Contrib.ChainPreservation.chain"
  },
  "answers_item": "201",
  "provenance": {
    "generator": "maintainer's round 2026-12-07-composition",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2026-12-07-composition/CHAIN.md",
    "context": "projects/normativity/legitimacy/rounds/2026-12-07-composition/TRUST.md"
  },
  "note": "Lemma Ch and the chain theorem's step from its three limits, CHAIN.md §2, added by the round's second follow-up. short a b = max (a − b) 0. Statement (chain): for an index type ι; s : ℕ → Finset ι; w : ℕ → ι → ℝ with 0 ≤ w n k for k ∈ s n; uS, uC, uA : ι → ℝ; ref : ℕ → ℝ; reals εT, εC, εF; if for every η > 0, eventually in n, −εT − η ≤ Σ_{k ∈ s n} w n k · uS k − ref n; for every η > 0, eventually, Σ_{k ∈ s n} w n k · short (uS k) (uC k) ≤ εC + η; and for every η > 0, eventually, Σ_{k ∈ s n} w n k · short (uC k) (uA k) ≤ εF + η: then for every η > 0, eventually, −εT − εC − εF − η ≤ Σ_{k ∈ s n} w n k · uA k − ref n. The clauses with η are 'the limit inferior is at least' and 'the limit superior is at most' written out. No hypothesis asks the weights to sum to one. Beside it, kernel-checked and not registered: short_nonneg; chain_pt (uS − short uS uC − short uC uA ≤ uA); chain_avg (the same for weighted sums over a finite set); chain_limit (the step for four real sequences with the inequality at every n). Not in the file: the first hypothesis for any run, which on the page is the payoff conclusion of TRUST.md's Proposition T4 with the allowance εT standing for the judgment allowance plus the reference deficiency, and which rests on the conclusion on her judgments in fact, a balance of the question's resolution and hypotheses about her; any bound on either shortfall (CHAIN.md §2: the shortfall of what is done is zero by construction for plans that act only on her recorded approval, the shortfall of her say is bounded by nothing in the composed rule); that the sequences are the averages over the sampled starts of a run; the regret form of the page's remark; the necessity instances. Inhabited by Witness.inhabited: the samples range (n + 1) with equal weights 1/(n + 1), payoffs 1, 2/3 and 5/12 at every occasion, the comparison 1, allowances 0, 1/3 and 1/4; Witness.attained: there the conclusion's quantity is −7/12 at every n."
}
```

### design.chain-with-opportunity-allowance

```json
{
  "project": "normativity",
  "short_name": "the chain from her judgment to what is done, with the opportunity allowance and no balance of the outcome: for finite samples indexed by n with non-negative weights and, per occasion, the payoff of the best act for the outcome, of the act the declared selector gives on her report, of the act she authorises and of the act implemented, and two comparison sequences, the reference sample's average best payoff and a rule's average payoff there, if the weighted sum of the selector's regret less the rule's regret on the reference sample is in the limit at most an allowance, the reference sample's best payoff less the weighted sum of the best payoffs is in the limit at most a second, and the weighted sums of the two shortfalls are in the limit at most a third and a fourth, then the weighted sum of the payoffs of what is done less the rule's average payoff is in the limit at least minus the sum of the four allowances",
  "origin_round": "2026-12-07-composition",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Deference.Contrib.ChainPreservation.chain_opp"
  },
  "answers_item": "201",
  "provenance": {
    "generator": "maintainer's round 2026-12-07-composition",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2026-12-07-composition/CHAIN.md",
    "context": "projects/normativity/legitimacy/rounds/2026-12-07-composition/TRUST.md"
  },
  "note": "The chain theorem's step from its limits as CHAIN.md §2 states it after the round's third follow-up, added beside design.chain-from-judgment-to-act, whose declarations are unchanged. short a b = max (a − b) 0. Statement (chain_opp): for an index type ι; s : ℕ → Finset ι; w : ℕ → ι → ℝ with 0 ≤ w n k for k ∈ s n; uB, uS, uC, uA : ι → ℝ; refB, ref : ℕ → ℝ; reals εT, εO, εC, εF; if for every η > 0, eventually in n, Σ_{k ∈ s n} w n k · (uB k − uS k) − (refB n − ref n) ≤ εT + η; for every η > 0, eventually, refB n − Σ_{k ∈ s n} w n k · uB k ≤ εO + η; for every η > 0, eventually, Σ_{k ∈ s n} w n k · short (uS k) (uC k) ≤ εC + η; and for every η > 0, eventually, Σ_{k ∈ s n} w n k · short (uC k) (uA k) ≤ εF + η: then for every η > 0, eventually, −εT − εO − εC − εF − η ≤ Σ_{k ∈ s n} w n k · uA k − ref n. The clauses with η are 'the limit superior is at most' and 'the limit inferior is at least' written out. No hypothesis asks uB to be the best payoff, the weights to sum to one, or the outcome to balance between the samples. Beside it, kernel-checked and not registered: chain_opp_limit (the step for five real sequences with the inequality at every n). Not in the file: the first hypothesis for any run, which on the page is the regret conclusion of TRUST.md's Proposition T4 against a declared rule, with the allowance εT standing for the comparative decision regret plus the reference deficiency; any bound on the opportunity term or on either shortfall (CHAIN.md §2: nothing in the composed rule bounds the opportunity allowance or the authorisation shortfall); that the sequences are averages over the sampled starts of a run; the page's bound of the opportunity allowance by the imbalance of the outcome; the necessity instances other than the moved outcome. Inhabited by OppWitness.inhabited: the samples range (n + 1) with equal weights 1/(n + 1), every payoff of his sample 0, both comparison sequences 1, allowances 0, 1, 0, 0 (the page's moved outcome); OppWitness.attained: there the conclusion's quantity is −1 at every n."
}
```

### design.market-for-causal-traders-coupled-run

```json
{
  "project": "normativity",
  "short_name": "a market for traders that read the record, along a record generated from its own prices: for a countable family of traders each a function of the deductive process and causal (the strategy of day n depends on the process through its stages up to day n), an initial stage and a record rule giving, from the stages so far and the prices of day n, what the record adds, the rule depending on the stages through day n only, there is a deductive process whose stage of day n + 1 is its stage of day n together with what the rule adds after the market's prices of day n, and no trader of the family, realised on that process, exploits the market relative to it; nothing is assumed computable",
  "origin_round": "2026-12-07-existence",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Deference.Contrib.FirmOverTraders.exists_coupled_run"
  },
  "answers_item": "91",
  "provenance": {
    "generator": "maintainer's round 2026-12-07-existence",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2026-12-07-existence/MEMBERSHIP.md",
    "context": "projects/normativity/legitimacy/rounds/2026-12-07-existence/LIBRARY.md"
  },
  "note": "Theorem E2 (d) of MEMBERSHIP.md §1.2. Objects of the pinned library (LogicalInduction): Sentence, Valuation (Sentence → ℝ), History (ℕ → Valuation), DeductiveProcess (D : ℕ → Finset Sentence with D n ⊆ D (n + 1), no computability in the type), Trader (a Strategy n for each day n), Trader.Exploits (the plausible assessments, net worth through day n in the worlds consistent with D n, are bounded below and not bounded above). Of this file: Causal R, for R : ℕ → DeductiveProcess → Trader, says that for all j, n and processes DP, DP' with DP.D m = DP'.D m for every m ≤ n, (R j DP).strat n = (R j DP').strat n; marketOf R DP = history DP (fun j => R j DP), where history DP S is the market whose day-n belief state is the library's MarketMaker, with allowance 2^-(n+1), against the day-n strategy of the trading firm over the sequence S on the prefix already produced. Statement (exists_coupled_run): for R with Causal R, D₀ : Finset Sentence and E : ℕ → (ℕ → Finset Sentence) → Valuation → Finset Sentence such that E n D = E n D' whenever D m = D' m for every m ≤ n, there is DP : DeductiveProcess with DP.D 0 = D₀, DP.D (n + 1) = DP.D n ∪ E n DP.D (marketOf R DP n) for every n, and ¬ (R j DP).Exploits (marketOf R DP) DP for every j. Beside it, kernel-checked and not registered: dominance (on a market with prices in [0,1] given by a rational table, if some S j exploits it relative to DP, so does the firm over S, for an arbitrary sequence S : ℕ → Trader, where the library's trading_firm_dominance_of_covered is for its own enumeration); no_trader_exploits and exists_market (for every DP and every S, with no hypothesis, no S j exploits history DP S relative to DP, and its prices lie in [0,1]); states_congr (two processes that agree through day n and two sequences whose first n + 1 traders agree on their strategies through day n have the same belief state on day n); marketOf_no_exploit and marketOf_causal (for a causal family, two processes that agree through day n have the same prices on day n). The proofs of the firm, the dominance and the market are the library's Construction/TradingFirm.lean and Construction/LIA.lean with its enumerated trader replaced by an arbitrary one; its Budgeter.lean and MarketMaker.lean lemmas are used as stated. Not in the file: uniqueness of the process; computability of the market from the stages (MEMBERSHIP.md §1.2 (e), on paper); traders that compute on earlier prices before writing their strategy; any enumeration of machines; that any test trader of CalledOffLearner.lean or WeightedBet.lean is the realisation of a causal family (MEMBERSHIP.md §2, on paper), so no hypothesis of Learner.T1 or of weighted_unbiased is discharged in Lean by this entry; the composed rule as a record rule E. Inhabited by Wit.coupled: a family whose first trader buys one share of an atom on the days whose stage holds it (Wit.fam_causal), the empty initial stage, and a rule that reveals the atom once the market prices it at most one half. Wit.exploits_zero: a trader of the witness's sequence exploits the market that prices everything at zero, so the conclusion is not true of every market."
}
```

### design.one-price-transfer-bound

```json
{
  "project": "normativity",
  "short_name": "the transfer bound between her book and his: for her market with a family of forecasts after his conduct and one before it, and his market with a family per cell of her two readings, if no weighted account trader of her after-family with the weight of an upward or of a downward move of her price exploits her market on either side, and no called-off account trader of any cell exploits his, then over the sampled occasions the stake-weighted distance between his price and her recorded price, less twice the leakage and the mismatch between the record and her exact prices, is at most a constant plus any positive multiple of the stake's mass",
  "origin_round": "2027-01-02-one-price-across-books",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Deference.Contrib.OnePriceAcrossBooks.one_price"
  },
  "answers_item": "229",
  "provenance": {
    "generator": "maintainer's round 2027-01-02-one-price-across-books",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2027-01-02-one-price-across-books/PROOFS.md",
    "context": "projects/normativity/legitimacy/rounds/2027-01-02-one-price-across-books/STATEMENT.md"
  },
  "note": "Theorem T, form (ii), of STATEMENT.md §4, at sequence level; PROOFS.md §§3, 4 and 7 match its objects to the small market. Objects of the pinned library (LogicalInduction): Sentence, History (prices by day), DeductiveProcess, Trader, Trader.Exploits, EF (expressible features of prices, with a rank). Of CalledOffLearner.lean: TBet, a family of called-off bets on a quantity in [0, 1] with a forecast day d k, a condition realised where r k holds, thresholds, a floor and a settlement lag; T.forecast P k, the average over thresholds of the floored, capped conditional prices on day d k; T.Ym k, the threshold average of the settled quantity; T.Hyp P DP (the floor summable, the prices used nonnegative, settlement within the lag, every stage consistent); T.acct up j, the settlement account of side up betting at the episodes congruent to j modulo lag + 1, and its trader at stake fraction ε. Of WeightedBet.lean: wacct, an account with each unit trade multiplied by a feature of rank at most the forecast day; WNoExploit T W hW P DP up (for every j < lag + 1 and rational ε in (0, 1/6], the trader of the weighted account does not exploit P relative to DP); SubLin μ u (for every γ > 0 there is B with Σ_{k<n} u k ≤ B + γ · Σ_{k<n} μ k for all n); ι s k, the indicator of s k. Of this file: pw δ d = min 1 (δ⁻¹ · max 0 d); stake δ d = pw δ d − pw δ (−d), that is d/δ cut to [−1, 1]; leak a e = max 0 (−(a · e)); Wp T Tb δ k and Wm T Tb δ k, the features eMin (const 1) (mul (const δ⁻¹) (max (const 0) (eSub ·  ·))) of the forecasts of T and Tb in the two orders, of rank at most T.d k when Tb.d k ≤ T.d k (rank_Wp, rank_Wm), with values pw δ (Q − p⁻) and pw δ (p⁻ − Q) in [0, 1] (den_Wp, den_Wm, Wp_mem, Wm_mem); aex T Tb δ P k = stake δ (T.forecast P k − Tb.forecast P k), her exact stake; mis T Tb δ P a Qh k = |a k − aex k| + |Qh k − T.forecast P k|. Statement (one_price): for a finite type A of cells with decidable equality; families T, Tb and a rational δ > 0 with T.Hyp P DP and Tb.d k ≤ T.d k for all k; WNoExploit for T with the weight Wp and with the weight Wm, each on both sides; a sample s with T.r k = s k; families Tm c with (Tm c).Hyp PA DPA, (Tm c).r k true exactly when s k and cell k = c, and for every c, side, j < lag + 1 and rational ε in (0, 1/6] the trader of (Tm c).acct up j not exploiting PA relative to DPA; a stake st : A → ℝ; Qh with 0 ≤ Qh k ≤ 1; and (Tm (cell k)).Ym k = T.Ym k on the sample: SubLin (fun k => ι s k · (|st (cell k)| + |aex k|)) (fun k => ι s k · (|st (cell k)| · |X k − Qh k|) − 2 · (ι s k · leak (st (cell k)) (X k − Qh k)) − ι s k · mis k), with X k = (Tm (cell k)).forecast PA k. No hypothesis asks that any mass diverge, that a cell occur infinitely often, or anything of a mesh. Beside it, kernel-checked and not registered: core_identity (for any real sequences, Σ|a||X − Q| = Σ a (y − Q) − Σ a (y − X) + 2 Σ leak a (X − Q)) and transfer_le (stakes with |s k| ≤ Mc · |a k| earn at Q what they earn at X up to Mc times that sum); leak_stake_le (leak (stake δ d) e ≤ δ⁻¹ · leak d e); assembled, assembled_recorded and transfer_subLin (the same from two SubLin residual bounds and a leakage bound, and its transfer to a strategy of bounded exposure whose profit at his prices is SubLin); her_resid (the profit of her exact stake at her after-prices is SubLin in both directions, from WeightedBet.wsum_le); his_resid (the profit of the cells' stake at his prices is SubLin in both directions, from CalledOffLearner.TBet.Hyp.sum_le on each cell); one_price_any_principal (with no hypothesis on her market: the recorded disagreement less the stake's recorded profit at any recorded after-price Qh and less twice the leakage is SubLin against the stake's mass), which is Theorem T, form (i); exists_her_market and exists_her_side (for every deductive process and pair of families there is a market with prices in [0, 1] that no weighted account trader with either weight exploits, by FirmOverTraders.exists_market over the countable family). Not in the file: the guard as a condition on his menu, and that a leakage is at most the tolerance over δ at an occasion whose cell passed it (STATEMENT.md §3 with leak_stake_le; PROOFS.md §4); that the occasions whose cell he priced below the floor are finitely many (PROOFS.md §5, on paper); the bound of the mismatch by the grid (PROOFS.md §3, on paper); membership of any trader in a listed class (PROOFS.md §6, on paper); a market for him on a record that her prices feed; anything with probability; a rate. Inhabited by Wit1.holds: the market and process of CalledOffLearner.Wit for both parties, her after-family the score family of WeightedBet.WWit (forecast 0 on day 0 and 1/2 afterwards), her before-family the family with forecast 0, δ = 1/2, one cell with stake 1 and his family equal to her after-family; Wit1.aex_one and Wit1.aex_zero: her exact stake is 1 at every occasion from 1 on and 0 at occasion 0. In the witness his price equals her recorded price, so the disagreement is zero."
}
```

### design.one-price-window

```json
{
  "project": "normativity",
  "short_name": "the transfer bound between her book and his with her two reading days as parameters: for one family of her market read on two sequences of days, the first reading no later than the second, the hypotheses and the conclusion of the transfer bound hold for the two re-dated families",
  "origin_round": "2027-01-02-conduct-window-and-her-act",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Deference.Contrib.ConductWindow.one_price_window"
  },
  "answers_item": "232",
  "provenance": {
    "generator": "maintainer's round 2027-01-02-conduct-window-and-her-act",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2027-01-02-conduct-window-and-her-act/QUESTIONS.md",
    "context": "projects/normativity/legitimacy/rounds/2027-01-02-conduct-window-and-her-act/STATEMENT.md"
  },
  "note": "Proposition W (b) of QUESTIONS.md, Q1. Objects as in the entry design.one-price-transfer-bound, which this entry instantiates. Of this file: reday T d hd, the family T with its forecast days replaced by a strictly increasing d (reday_a, reday_b: its joint price and its condition's price at occasion k are P (d k) of the same sentences). Statement (one_price_window): for a family T₀, strictly increasing a and b with b k ≤ a k, a rational δ > 0, (reday T₀ a).Hyp P DP, WNoExploit for reday T₀ a with the weights Wp and Wm built from reday T₀ a and reday T₀ b, each on both sides, a sample s with T₀.r k = s k, and his families, stake and recorded price as in one_price with (Tm (cell k)).Ym k = T₀.Ym k on the sample: the conclusion of one_price for T = reday T₀ a and Tb = reday T₀ b. The proof is one_price applied. Not in the file: a first reading on one fixed day for every occasion (each sequence of days is strictly increasing, a field of TBet); that nothing but his conduct reaches her between the two readings; the guard. Inhabited by WinWit.holds: the second reading on day 2k + 1 and the first on day 2k (WinWit.b_lt_a), her family the score family of WeightedBet.WWit re-dated (hyp_reday: a family that settles on its own days settles when read on later days), her market given by OnePriceAcrossBooks.exists_her_side, his the market of CalledOffLearner.Wit with one cell. Her market in the witness comes from an existence theorem, so the witness exhibits no move of her price."
}
```

### design.no-profit-against-her-moves

```json
{
  "project": "normativity",
  "short_name": "no bettor his market can read profits at her recorded prices by betting against her moves, beyond the leakage: for his market with a family per cell that no called-off account trader exploits, a stake per cell and a second stake per cell of opposite sign and at most a multiple of its size, the second stake's profit at her recorded price, less that multiple of the leakage, is at most a constant plus any positive multiple of its mass, with nothing assumed of her",
  "origin_round": "2027-01-02-conduct-window-and-her-act",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Deference.Contrib.ConductWindow.against_subLin"
  },
  "answers_item": "232",
  "provenance": {
    "generator": "maintainer's round 2027-01-02-conduct-window-and-her-act",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2027-01-02-conduct-window-and-her-act/QUESTIONS.md",
    "context": "projects/normativity/legitimacy/rounds/2027-01-02-conduct-window-and-her-act/STATEMENT.md"
  },
  "note": "Lemma B of QUESTIONS.md, Q4, at sequence level and for one stake at a time; that the constant can be taken the same for every second stake within the multiple is argued on paper there. Objects as in the entry design.one-price-transfer-bound; leak a e = max 0 (−(a · e)). Statement (against_subLin): in the setting of OnePriceAcrossBooks.one_price_any_principal, for st sc : A → ℝ and Mc ≥ 0 with |sc c| ≤ Mc · |st c| and sc c · st c ≤ 0 for every cell c, and (Tm (cell k)).Ym k = y k on the sample: SubLin (fun k => ι s k · |sc (cell k)|) (fun k => ι s k · (sc (cell k) · (y k − Qh k)) − Mc · (ι s k · leak (st (cell k)) (X k − Qh k))), with X k = (Tm (cell k)).forecast PA k. No hypothesis on her market or on Qh. Beside it, kernel-checked and not registered: against_le (for reals with s · a ≤ 0, |s| ≤ Mc · |a| and Mc ≥ 0: s · (y − Q) ≤ s · (y − X) + Mc · leak a (X − Q)); resid_lower (the case sc = −st: the stake's loss at her recorded price less the leakage is SubLin against the stake's mass). Not in the file: the guard as a condition on his menu and the bound of the leakage by the tolerance (QUESTIONS.md, Q2, with OnePriceAcrossBooks.leak_stake_le); a stake that is not a function of the cell, for which against_le gives the comparison with its profit at his prices and nothing bounds that profit. Inhabited by AgainstWit.holds: the market of CalledOffLearner.Wit with one cell, the stake 1, the opposite stake −1, Mc = 1, her recorded price equal to his forecast, so the leakage there is zero."
}
```

### design.act-switch-not-worse

```json
{
  "project": "normativity",
  "short_name": "where his conduct changed what she does, the act she takes is not worse than the act her earlier prices ranked first: for a finite list of acts, her prices of them before and after his conduct, her act, and his market with a family per cell forecasting the settled spread between the act taken and an act her earlier prices rank first, if no called-off account trader of any cell exploits his market then the stake-weighted settled spread and the stake-weighted gap by her own prices, halved, plus the leakage, are at least minus a constant and any positive multiple of the stake's mass, the stake being her move in that spread over a scale, cut to size one",
  "origin_round": "2027-01-02-conduct-window-and-her-act",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Deference.Contrib.ConductWindow.switch_not_worse"
  },
  "answers_item": "232",
  "provenance": {
    "generator": "maintainer's round 2027-01-02-conduct-window-and-her-act",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2027-01-02-conduct-window-and-her-act/QUESTIONS.md",
    "context": "projects/normativity/legitimacy/rounds/2027-01-02-conduct-window-and-her-act/STATEMENT.md"
  },
  "note": "Theorem A of QUESTIONS.md, Q4, at sequence level. Objects as in the entry design.one-price-transfer-bound. Of this file: spread J c b = J c − J b; gap J c = (⨆ a, J a) − J c, with J a − J c ≤ gap J c (le_gap) and 0 ≤ gap J c (gap_nonneg). Statement (switch_not_worse): for a finite type B, Jm Jh v : ℕ → B → ℝ, c b : ℕ → B with Jm k a ≤ Jm k (b k) for all k and a, δ > 0, his families as in one_price_any_principal, st (cell k) = stake δ (spread (Jh k) (c k) (b k) − spread (Jm k) (c k) (b k)) and (Tm (cell k)).Ym k = (1 + spread (v k) (c k) (b k)) / 2 on the sample: SubLin (fun k => ι s k · |st (cell k)|) (fun k => ι s k · (−(st (cell k) · spread (v k) (c k) (b k)) / 2 − |st (cell k)| · gap (Jh k) (c k) / 2) − ι s k · leak (st (cell k)) (X k − (1 + spread (Jh k) (c k) (b k)) / 2)). Nothing is assumed of her prices or of v beyond what his families read. Beside it, kernel-checked and not registered: stake_mul_ge (with the earlier spread at most 0 and the later at least −g, the stake on the move times the later spread is at least minus its size times g); stake_nonneg, stake_nonpos. Not in the file: the guard on the spread and the act guard as conditions on his menu, the rule for a day on which no conduct passes, and the bound of the gap at an occasion whose cell he priced at least at the floor (QUESTIONS.md, Q2 and Q4, on paper); what settles the values v (QUESTIONS.md, Q4 (2)). Inhabited by ActWit.holds: two acts, her prices 0 and 0 before and 1/2 and 0 after, the first act taken, δ = 1/2, so the stake is 1 at every occasion (ActWit.stake_one); his family the score family of WeightedBet.WWit on the market of CalledOffLearner.Wit with one cell, the settled values chosen so that the family's quantity is the halved, shifted spread."
}
```

### design.leakage-worst-bet

```json
{
  "project": "normativity",
  "short_name": "a bet on the claim at some odds is made worse by his book exactly where she moved past his price or away from it: for her price of a claim before and after his conduct and his conditional price, with her position in the bet at given odds one unit bought when her price is above the odds and one unit sold when it is below, the value at his price of the change in her position is negative at some odds if and only if the product of her move and the difference between his price and her new price is negative",
  "origin_round": "2027-01-02-conduct-window-and-her-act",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Deference.Contrib.LeakageHarm.dval_neg_iff"
  },
  "answers_item": "235",
  "provenance": {
    "generator": "maintainer's round 2027-01-02-conduct-window-and-her-act",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2027-01-02-conduct-window-and-her-act/LEAKAGE.md",
    "context": "projects/normativity/legitimacy/rounds/2027-01-02-conduct-window-and-her-act/STATEMENT.md"
  },
  "note": "Section 2.2 (a) of LEAKAGE.md. Of this file: sgn, the sign of a real; hsw p Q t = sgn (Q − t) − sgn (p − t), the change in her position at odds t; dval p Q X t = hsw p Q t · (X − t); lk p Q X = 2 · leak (sgn (Q − p)) (X − Q), equal to 2 |X − Q| where (Q − p)(X − Q) < 0 and to 0 elsewhere (lk_eq_ite). Statement (dval_neg_iff): for reals p, Q, X, (∃ t, dval p Q X t < 0) ↔ (Q − p) · (X − Q) < 0. No hypothesis, so the statement is about every triple of reals and needs no witness. Beside it, kernel-checked and not registered: dval_ge (−lk p Q X ≤ dval p Q X t for every t); dval_approach (where (Q − p)(X − Q) < 0, for every ε > 0 some t has dval p Q X t < −lk p Q X + ε); dval_guard (−dval p Q X t · |Q − p| ≤ |hsw p Q t| · leak (Q − p) (X − Q)); lk_mul_abs (lk p Q X · |Q − p| = 2 · leak (Q − p) (X − Q)). Not in the file: several claims and the segment condition, the squared-error identity, the instances (LEAKAGE.md, §2.2 (b) to (e), on paper with exact checks)."
}
```

### design.leakage-sound

```json
{
  "project": "normativity",
  "short_name": "no bettor his market reads gains more than the leakage from the changes his conduct makes in her bets: given his market with a family per cell realised exactly on the sampled occasions whose cell it is, her two prices of the claim and the bettor's odds fixed by the cell, and for each cell a selection that is a feature of his prices through the forecast day with value between zero and one; if no weighted account trader of any cell with that selection, on either side, exploits his market; then for every positive number there is a constant such that, at every time, the bettor's summed gain from the change in her position, less the summed selected leakage, is at most the constant plus that number times the summed selected size of the change in her position",
  "origin_round": "2027-01-02-conduct-window-and-her-act",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Deference.Contrib.LeakageHarm.leakage_sound"
  },
  "answers_item": "235",
  "provenance": {
    "generator": "maintainer's round 2027-01-02-conduct-window-and-her-act",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2027-01-02-conduct-window-and-her-act/LEAKAGE.md",
    "context": "projects/normativity/legitimacy/rounds/2027-01-02-conduct-window-and-her-act/STATEMENT.md"
  },
  "note": "Theorem L of LEAKAGE.md, §2.3, at sequence level. Objects as in the entries design.one-price-transfer-bound and design.leakage-worst-bet; WNoExploit and wacct are WeightedBet's. Statement (leakage_sound): cells A (a Fintype), Tm : A → TBet with (Tm c).r k = true ↔ (s k = true ∧ cell k = c) and (Tm c).Hyp PA DPA; W : A → ℕ → EF with (W c k).rank ≤ (Tm c).d k and 0 ≤ (W c k).denote PA ≤ 1; WNoExploit (Tm c) (W c) PA DPA up for every cell and side; pc Qc tc : A → ℝ; (Tm (cell k)).Ym k = y k on the sample. Conclusion, with w k = (W (cell k) k).denote PA, h k = hsw (pc (cell k)) (Qc (cell k)) (tc (cell k)) and X k = (Tm (cell k)).forecast PA k: SubLin (fun k => ι s k · (|h k| · w k)) (fun k => ι s k · (−(w k · h k) · (y k − tc (cell k))) − ι s k · (w k · lk (pc (cell k)) (Qc (cell k)) (X k))). No hypothesis on her and no guard. Beside it, kernel-checked and not registered: wcell and his_wresid (the weighted residual for a stake per cell, from WeightedBet.wsum_le through OnePriceAcrossBooks.wside); exists_market_weighted (for every deductive process, finite family of cells and family of weights, a market with prices in [0, 1] that no weighted account trader of any cell exploits). Not in the file: that the constant is uniform in the odds (LEAKAGE.md, on paper); that any weighted account trader is efficiently computable or a member of a listed class. Inhabited by LkWit.sound: the market of CalledOffLearner.Wit with one cell, her price from 0 to 3/4, the odds 1/2, the weight Wat Wit1.T (1/4) 0 (3/4); from occasion 1 on his forecast is 1/2 and the leakage is 1/2 (LkWit.leak_half)."
}
```

### design.leakage-attained

```json
{
  "project": "normativity",
  "short_name": "the leakage is attained by a bettor his market reads: given his market with a family per cell realised exactly on the sampled occasions whose cell it is and her two prices of the claim fixed by the cell, the bettor who offers odds a fixed small amount inside her new price and selects by how far she stands past his price, smoothed at a fixed scale; if no weighted account trader of any cell with that selection, on either side, exploits his market; then for every positive number there is a constant such that, at every time, the summed leakage less a fixed allowance per sampled occasion, less the bettor's summed gain, is at most the constant plus that number times its summed selection",
  "origin_round": "2027-01-02-conduct-window-and-her-act",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Deference.Contrib.LeakageHarm.leakage_attained"
  },
  "answers_item": "235",
  "provenance": {
    "generator": "maintainer's round 2027-01-02-conduct-window-and-her-act",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2027-01-02-conduct-window-and-her-act/LEAKAGE.md",
    "context": "projects/normativity/legitimacy/rounds/2027-01-02-conduct-window-and-her-act/STATEMENT.md"
  },
  "note": "Theorem L′ of LEAKAGE.md, §2.3, at sequence level. Objects as in the entry design.leakage-sound. Of this file: tat p Q θ = Q − sgn (Q − p) · θ; Wat T κ p Q k, a feature of rank at most T.d k with denotation pw κ (sgn (Q − p) · (Q − T.forecast P k)) (rank_Wat, den_Wat, Wat_mem). Statement (leakage_attained): cells and families as in leakage_sound; pc Qc : A → ℚ; κ : ℚ with 0 < κ; θ : ℝ with 0 < θ and θ < |Qc c − pc c| wherever pc c ≠ Qc c; WNoExploit (Tm c) (Wat (Tm c) κ (pc c) (Qc c)) PA DPA up for every cell and side; (Tm (cell k)).Ym k = y k on the sample. Conclusion, with w k the denotation of the weight of the occasion's cell and X k his forecast: SubLin (fun k => ι s k · (2 · w k)) (fun k => ι s k · (lk (pc (cell k)) (Qc (cell k)) (X k) − 2 · θ − κ / 2) − ι s k · (−(w k · hsw (pc (cell k)) (Qc (cell k)) (tat …)) · (y k − tat …))). Beside it, kernel-checked and not registered: pw_core (2 · max 0 u − 2 θ − κ/2 ≤ 2 · pw κ u · (u − θ)); hsw_at (at the attaining odds her position changes by 2 · sgn (Q − p)); attain_core. Not in the file: that the allowance is incurred only where the leakage is positive, and the corollary that the supremum over bettors of the long-run average gain is the long-run average leakage (LEAKAGE.md, on paper). Inhabited by LkWit.attained: the market of CalledOffLearner.Wit with one cell, her price from 0 to 3/4, κ = 1/4, θ = 1/4; the leakage is 1/2 from occasion 1 on (LkWit.leak_half)."
}
```

### design.leakage-with-exploration

```json
{
  "project": "normativity",
  "short_name": "with exploration the leakage is at most that of the exploration occasions plus the guarded term: for her prices of a claim before and after his conduct and his conditional price at each occasion, all between zero and one, with her moves, where she moves, at least a fixed size, some occasions marked as exploration occasions, and on every other occasion the leakage of her move at most that occasion's tolerance; at every time the summed leakage is at most twice the number of exploration occasions plus the sum over occasions of twice the tolerance over the fixed size",
  "origin_round": "2027-01-02-conduct-window-and-her-act",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Deference.Contrib.LeakageHarm.leakage_explore"
  },
  "answers_item": "235",
  "provenance": {
    "generator": "maintainer's round 2027-01-02-conduct-window-and-her-act",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2027-01-02-conduct-window-and-her-act/LEAKAGE.md",
    "context": "projects/normativity/legitimacy/rounds/2027-01-02-conduct-window-and-her-act/STATEMENT.md"
  },
  "note": "Section 2.4 (ii) of LEAKAGE.md, for real sequences. Objects as in the entry design.leakage-worst-bet; cnt x n is the number of k < n with x k = true. Statement (leakage_explore): x : ℕ → Bool, p Q X τ : ℕ → ℝ, g > 0, 0 ≤ Q k ≤ 1, 0 ≤ X k ≤ 1, g ≤ |Q k − p k| wherever p k ≠ Q k, 0 ≤ τ k, and leak (Q k − p k) (X k − Q k) ≤ τ k wherever x k = false: for every n, ∑ k < n, lk (p k) (Q k) (X k) ≤ 2 · cnt x n + ∑ k < n, 2 · τ k / g. Beside it, kernel-checked and not registered: lk_le_two, lk_le_guard, explore_split. Not in the file: that the guard holds on the realised cell at every occasion but finitely many (the one-price round's Lemma N, on paper); that exploration into each conduct tests his menu (WeightedBet.MixedExplorer.cal, merged, under its transfer hypothesis); anything about the conducts the guard admits. Inhabited by LkWit.explore: every third occasion an exploration occasion on which her price goes from 0 to 1 against his 1/2, no move elsewhere, tolerance 0, g = 1."
}
```

### design.leakage-on-coupled-run

```json
{
  "project": "normativity",
  "short_name": "the bound on a bettor's gain by the leakage holds along a record that his own prices feed: given families, selections, sampled occasions and cells that are functions of the record, a family of traders that read the record causally and list every weighted account trader, an initial stage and a causal rule for what the record adds after each day's prices; if every record generated by the rule from the market's own prices settles the families, realises the cells and keeps the selections between zero and one; then there is such a record, and along it the bettor's summed gain less the summed selected leakage is at most a constant plus any positive multiple of the summed selected size of the change in her position",
  "origin_round": "2027-01-02-conduct-window-and-her-act",
  "status": "active",
  "class": "lean-proved",
  "statement_of_record": {
    "kind": "lean",
    "declaration": "Workspace.Deference.Contrib.LeakageHarm.sound_on_coupled_run"
  },
  "answers_item": "235",
  "provenance": {
    "generator": "maintainer's round 2027-01-02-conduct-window-and-her-act",
    "review_status": "ci-only"
  },
  "docs": {
    "verification": "projects/normativity/legitimacy/rounds/2027-01-02-conduct-window-and-her-act/LEAKAGE.md",
    "context": "projects/normativity/legitimacy/rounds/2027-01-02-conduct-window-and-her-act/STATEMENT.md"
  },
  "note": "The section on item 230 of LEAKAGE.md. Objects as in the entry design.leakage-sound; Causal, marketOf and exists_coupled_run are FirmOverTraders'. Statement (sound_on_coupled_run): Tm : DeductiveProcess → A → TBet, W : DeductiveProcess → A → ℕ → EF of rank at most the forecast day, R : ℕ → DeductiveProcess → Trader with Causal R and, for every process, cell, side, account and stake fraction, some R i DP equal to the weighted account trader; D₀; a record rule E with E n D = E n D' whenever D and D' agree through day n; s and cell functions of the process; for every DP with DP.D 0 = D₀ and DP.D (n + 1) = DP.D n ∪ E n DP.D (marketOf R DP n): (Tm DP c).Hyp (marketOf R DP) DP, the cell condition, and the weights in [0, 1] on marketOf R DP. Conclusion: a DP with those two equations along which the conclusion of leakage_sound holds for PA = marketOf R DP and y k = (Tm DP (cell DP k)).Ym k. The proof is exists_coupled_run and leakage_sound. Not in the file: that the weighted account traders, with the realised values read off the record, are causal (a hypothesis here; argued on paper in LEAKAGE.md); the same composition for leakage_attained; the guard. Inhabited by RunWit.holds: the family Wit1.T whatever the process, the weight 1, the traders enumerated by a surjection chosen by Classical.choose, and a rule that writes the stages of CalledOffLearner.Wit.process whatever the prices, so the witness exhibits no dependence of the record on his prices."
}
```
