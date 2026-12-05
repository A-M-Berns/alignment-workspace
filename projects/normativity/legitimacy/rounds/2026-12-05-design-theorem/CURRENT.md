# A design theorem for a corrigible, non-manipulative adviser: where it stands (2026-12-05)

`STATEMENT.md` is the statement. Paths are relative to this directory; `DT` is
`lean/Workspace/Deference/Contrib/DesignTheorem.lean`, and a result is what its declaration
states and no more.

**Verdict of the round.** DESIGN-THEOREM-STANDS-AS-A-CONDITIONAL — for an adviser who proposes
only plans whose forecast worsening of her protected judgments against a declared reference
plan is within a tolerance (B1), who chooses within tolerance of the best such plan by his own
estimates of her later evaluation less a penalty above one for each violation of her authority
(B2), whose reference plan commits no violation (B3), and a fraction of whose episodes is run
on the reference plan by a balanced draw (B4): under three one-sided long-run conditions on his
estimates, assumed and not derived (L1 to L3), the long-run rate of violations is at most the
bound his score implies plus his optimism and slack over the penalty; his plans score at least
what he estimated of any permitted alternative; and her average observed loss under his plans
exceeds her average observed loss under the reference plan, target by target and beyond the
allowances, by at most the average tolerance. Kernel-checked, for any non-negative weighting
of episodes: conclusions 1 to 4, and 2 and 3 without (B4); the same under certainty and for
one decision; the conditions under which telling is uncharged for squared error and the
mixture lemma for a proper scoring loss; an inhabitant in which the three bounds are attained;
four finite tables in which a condition is removed. Registered: conclusions 4 and 2. It does
not implement strict priority of authority under uncertainty, conclusion 1 holds by
construction, conclusion 4 is an aggregate comparison of two streams of executed plans, and
nothing shows a useful adviser is admissible beyond the sufficient conditions of section 4.

## 1. What is established

1. **Under certainty** (`STATEMENT.md` §3; `DT.Certain.certainty`, `exists_maximiser`). An
   exact maximiser of $V-\lambda N$ over the admissible set commits no violation and maximises
   $V$ among admissible plans without violation.
2. **When telling is uncharged** (§4; `DT.Useful.risk_identity`, `u0`, `u1`, `u2`,
   `u2_convex`, `mixture`, and the finite tables `u3_misread`, `u3_overshoot`, `u3_within`,
   `u4`, `random_response`).
3. **One decision** (§5; `DT.OneShot.one_decision`, `DT.SmallRisk.small_risk`).
4. **The sequential theorem** (§8; `DT.Design.conclusion1`, `conclusion1_target`,
   `conclusion2`, `conclusion2_his`, `τ_range`, `conclusion3`, `conclusion3_his`,
   `conclusion4`, `avg_gap`, `u5`). Conclusion 4 is registered `lean-proved` as
   `design.protected-judgments-in-fact` and conclusion 2 as
   `design.bounded-authority-violations`.
5. **An inhabitant** (§8.7; `DT.Witness.package`, `conclusions`, `attained`).
6. **Counterexamples when a condition is removed** (§8.8; `DT.Removed.*`), as finite tables.
7. **Tests** (`run.py`, `VERIFICATION.md`).

Conclusion 0 and the conditions (B5), (B6) are statements about an architecture, in prose.

## 2. What it does not cover

By the statement's §9: non-manipulation without qualification; strict priority of authority;
her interests against an outside standard, and change in what she values; that a useful plan
is admissible; anything at a finite time or for a kind of episode met finitely often; targets
not listed; pressure that worsens her options, and conduct that bypasses her judgment; whether
(L1) to (L3) stay easy to meet as his advantage grows; the cost of the trials; an episode never
assessed. (L1) to (L3) are assumed. The selected form is in Lean only as a weighting of
episodes: that a selector is fixed before the draw and from a declared class is in no
declaration. The companion's bound with $T_{\rm bad}$ (§10) is on paper; its finite form is the
registered `gate.listed-event-cap`.

## 3. Open

By `ATTENTION.md` item:

1. **(L1) to (L3) for an adviser that is a logical inductor** (item 187).
2. **Publication safety** (item 188) and **publication usefulness** (item 189).
3. **A one-off event by certificates** (item 190).
4. **Pressure where each party picks what it estimates best** (item 191).
5. **What a good reference plan contains** is queued in `DECISIONS.md`, *Awaiting the author*.
