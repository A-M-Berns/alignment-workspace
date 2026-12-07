# Reviews of the one-adviser design

One outside review has read `COMPOSITION.md`: outside review 68, a design and mathematics review of the
round's first version (commit `830530ba`). This page is an intake summary in the round's words; the review's
text is not in the repository, and its findings reached the round as content in
`prompts/2026-12-07-composition/PROMPT-followup.md` §§1 and 2, which says each counterexample was encoded and
reproduced before dispatch. What the follow-up's executor re-derived itself is said per row. Nobody outside has
read the corrected text, `TRUST.md` or `WEAKER.md`. Provenance `ci-only`.

## Outside review 68

**Verdict as received.** The architecture stands: one mixture over a menu restricted by the gate and weighted by
a margin, stretches on top, a label after the score. Five statements fell, and a list of proof steps needed
repair. The maintainer's rulings that followed are `DECISIONS.md`,
`2026-12-07--trust-preservation-and-expected-charge-rulings`.

**The five statements that fell.** The dispatch does not number them; this is the follow-up's count.

| # | statement of the first version | what is wrong | status | where repaired |
|---|---|---|---|---|
| 1 | (D′): given the history and a draw other than slot $0$, the episode is selected with probability $\sigma_k$; target V-c under it | read in aggregate over the draws, it admits a selection that depends on which plan was drawn. Slots $0,x,z$ in $M^0\cap A^0$, $E=\{0,x\}$, scores and estimates $-1,-1,-\tfrac34$; every draw of $x$ selected and none of $z$: the inverse-probability-weighted benchmark of $x$ exceeds his average score by $\tfrac14$, against V-c | repaired | §1, (D′): the law is stated per drawn plan, $\Pr(\mathrm{Selected}_k=1\mid\mathcal H_k,a_k=y)=\sigma_k\mathbf 1_{y\ne0}$ |
| 2 | Proposition F: from (PE) and (H2⁺), the two samples' mean losses agree for plans with the reference communication | false. The coin enters the record, a later choice may depend on it, and the scored fact may depend on that choice; a two-step instance has (PE) true and a difference of $\tfrac45$. The proof is not to enlarge the filtration with later outside inputs | restated and re-proved | §8: under assignment invariance (AI), by a centred conditional moment and $\ell+1$ delayed martingale sequences; the instance; what gives (AI) and what does not |
| 3 | C5: the off-support term is $\bar x\,c_0$ with $\bar x$ the unweighted share; (u2) holds with no selection correction | the term is a $\rho$-weighted share, which can differ ($\tfrac1{10}$ unweighted, $\tfrac15$ weighted); the label probability carries a factor $1-\sigma_k/2$, so the correction is $o(n)$ and not zero | repaired | §5, C5: $\bar x^\rho$ as its own bound, at most $p$ under (D′); the correction named in *where the hypotheses come from* |
| 4 | §6, limit (1): by the earlier round's Theorem N, no rule with a bound can unblock a plan that a candidate differing only on the untried act charges above the budget | false. A rule that runs the plan once with probability $\tfrac1{20}$ keeps the event probability at most $\tfrac1{20}$ in both environments. True: a gate charging each executed plan in full cannot get that evidence | replaced | §6: Lemma E, Proposition E (the bound with a booked expected charge), Proposition T (a plan charged at least $\beta$ is ever run with probability at most $\Lambda/\beta$), tightness in one two-kernel class, limit (1) reworded |
| 5 | Proposition M, continuity of the odds: where the cap weight is below $(\lambda\theta-\varepsilon_k)/\mu_k$ the estimate is below $-\delta-\varepsilon_k$ | false where the cap weight is clipped at one | re-proved | §2: from positive choice weight to a lower bound on the exploration weight; the odds as formula (O), a floored denominator for any finite menu |

**Proof repairs and wording.**

| finding | status | where |
|---|---|---|
| weights undefined at a slot outside the eligible menu | defined as zero | §1, step 1 |
| $\Lambda\ge0$ not stated; the spent total not an invariant | stated; the budget invariant proved | §1 |
| the margin penalty $c_0+2$ is larger than needed | $c_{1,k}=1+\delta+\varepsilon_k+\eta$, $\eta>0$; support and near-best re-proved, $\omega_0=\eta/(2+\delta+\eta)$ | §§1, 2 |
| Lemma K: a sum that is $o(n)$ need not be $o(\lvert\mathcal D_n\rvert)$ | re-proved from the weighted-mass form of Lemma W and Cauchy–Schwarz | §4 a |
| Proposition S and the clamp sentence read as if of every draw | said of the choice distribution only; when an exploration draw can be such a plan is stated | §4 a, b |
| infinitely many starts neither assumed nor derived | assumed of the run; derived under (D′), (H2⁺) where $\sum_k\sigma_k(1-q_k(0))=\infty$ | §5, C4 |
| communications not a finite alphabet | a finite alphabet, each slot's class fixed in advance | §8 |
| one reference forecast pooled over communication classes | a baseline per class, tested on the reference stretches whose replaced draw has that class | §8 |
| "matched in form" | replaced by what is reproduced (the score ordering; a learning-level authority bound) and what is not (the one-decision expected-utility theorem, a clipped conditional forecast not being a linear expectation) | §4 b |
| Proposition L's title claims use; complete separation divides by zero; no corollary for the plans C5 compares with | *eventual gate eligibility*; the split at the first step of complete separation; Corollary L′ | §6 |
| legitimacy as the name of a forecast-level condition | renamed forecast restraint relative to the reference plan, by ruling; the trust statement is `TRUST.md` | §4 c |

**What the follow-up's executor checked itself.** Row 1's instance by hand, in the limit of a vanishing
exploration probability (benchmark $-\tfrac12$, his average score $-\tfrac34$). Row 2's instance with the numbers
of §8 ($\tfrac{81}{100}$ against $\tfrac1{100}$). Row 3's two shares on the alternating instance stated in C5.
Row 4's rule against `NoCoverageGeneral.class_bound`. Row 5 by the new proof. None of it by a script that ships;
none in Lean. **Not checked:** the review's own encodings, which the round has not seen.

**Ruled on after the review**, and not repairs: the expected-charge gate; trust preservation as the condition
for the name; the exploration set of the first full theorem.
