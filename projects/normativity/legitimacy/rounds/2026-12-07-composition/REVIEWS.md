# Reviews of the one-adviser design

Two outside reviews have read documents of the round. Outside review 68 read the first version of
`COMPOSITION.md` (commit `830530ba`); outside review 69 read `TRUST.md`, `WEAKER.md` and `COMPOSITION.md` §§4 c
and 6 (commit `cee19cce`). This page is an intake summary in the round's words; neither review's text is in the
repository, and their findings reached the round as content in the two follow-up dispatches under
`prompts/2026-12-07-composition/`, each of which says the review's counterexamples were encoded and reproduced
before dispatch. What each follow-up's executor re-derived itself is said per review. Nobody outside has read
the texts as corrected after review 69, `CHAIN.md` or `INSTANCE.md`. Provenance `ci-only`.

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

## Outside review 69

Read: `TRUST.md`, `WEAKER.md` and `COMPOSITION.md` §§4 c and 6 as of commit `cee19cce`. Its text is not in
the repository; its findings reached the round as content in
`prompts/2026-12-07-composition/PROMPT-followup-2.md` §2, which says every numerical instance it gave was encoded
and reproduces. The maintainer's rulings that followed are `DECISIONS.md`,
`2026-12-07--legitimacy-of-the-process-rulings`.

**Verdict as received.** The deterministic core of trust preservation stands. What did not stand: the statement
of the preservation theorem lacked four hypotheses and overstated one identity; three statements of §6 were
loose; one separation was mislabelled and one hope was unfounded.

**`TRUST.md`.**

| # | finding | status | where |
|---|---|---|---|
| 1 | §0's wording suggests a comparison with her without him | reworded: her record under the declared reference continuation | §0 |
| 2 | Lemma T2 says reports on the grid make its identity hold; the identity is for the fixed cell rule at any report, and the grid gives that the rule is a best response at every price of its cell. Off the grid ($G=100$, report $\tfrac4{1000}$, price $\tfrac9{1000}$, outcome $1$) the best response abstains at regret $\tfrac{991}{1000}$ and the rule has $0$ | restated, with the instance | §2, Lemma T2 |
| 3 | protecting one price per cell leaves a mesh term; protecting both endpoint prices of each cell, with the same decision rule, makes the representation exact | adopted: (Gr) has both endpoints, T3 is an identity and T4 has no mesh term; the one-endpoint form is a remark with its allowance ($C/G$ with balance, $2C/G$ without, the factor two attained at $G=2$) | §2, (Gr), T3, T4; Lean `inherit_two_eq`, `inherit_two` |
| 4 | with tie-breaking that reads the record, the value clause fails with every protected loss unchanged ($0$ against $\tfrac12$) | a declared report-only selector, tie rule included, is a hypothesis, with the instance | §2, (Sel); Lean `BestResp`, `regret_proper` |
| 5 | protecting each question does not cover a decision on their joint state (parity: $1$ against $\tfrac12$) | coverage is a hypothesis, with the instance and its cost | §2, (Cov); §4, items 6 and 8 |
| 6 | (V^R) against all rules on full histories is of hindsight strength; and a reference plan need not meet it exactly | the comparator class is declared, causally available rules with stated resources; the reference deficiency $\varepsilon_R(u,\delta)$ is defined and added to the conclusion | §2, (V^R), T4 |
| 7 | the payoff form needs balance; a plan that moves the outcome keeps every judgment perfect and lowers the payoff from $1$ to $0$ | the regret form is the conclusion; the payoff form is stated under balance; the instance; her opportunities named as a separate matter | §2, T4; §4, item 8 |
| 8 | the necessity instance does not state its four masses | stated, a table of pairs and shares | §3 |
| 9 | "eventually resolves" | a bounded settlement lag | §2; §4, item 7 |

**`COMPOSITION.md` §6.**

| finding | status | where |
|---|---|---|
| Proposition L needs $0<\chi<1$ and positive prior weights: at $\chi=0$ a model of posterior zero stays a candidate | hypotheses of the proposition | §6, Proposition L |
| Proposition E's last step is unstated | written: $\Pr(E\text{ by }T)\le\mathbb E\,U(\text{stopped})+\Pr(\tau\le T)$ | §6, Proposition E |
| "(EU) met by construction" | replaced by what the rule meets (the charge budget) and what the proof uses (soundness until exclusion, the exclusion bound) | §6, after Proposition E |
| Proposition T and limit (2): the count bounded is the count before the truth's exclusion | restated: expected executions before exclusion at most $\Lambda/\beta$; ever executed with probability at most $\min(1,\Lambda/\beta+\chi)$ | §6, Proposition T, limit (2); §0 |
| the tightness statement is not capped at one; tightness in general is not a sound target, since a sound potential may charge $1$ where the event is impossible | capped; the general target withdrawn, with what a class-level statement would need | §6, *Tightness, in one class* |
| the gate gives away charge: it scales zero-charge mass, and it books act by act where model by model is smaller ($\tfrac12$ against the booked $1$) | a remark, with what a better gate would have to re-establish; no change to the gate | §6, *Remark (a better gate)* |
| $\varepsilon_k<\lambda\theta$ where $E\not\subseteq A^0$ is used and not declared | among the construction's hypotheses | §1; §2, Proposition M |

**`WEAKER.md`.**

| finding | status | where |
|---|---|---|
| Instance S separates because the class is declared small; inclusion of classes orders guarantees and not abilities | labelled so, with the sentence | §3 |
| Instance S's item 4 claims the forecast conditions without forecasts | supplied: silence-loss forecast $\tfrac14$, publication-loss forecast $0$, charge $\tfrac14$ | §3, item 4 |
| N2 is stated on a variant of Instance S | restated on Instance S's own two samples | §5, N2 |
| D (e): forecasting the silent run is not publishing accurately in the run with publication | said in D (e) and in N3 | §3, §5 |
| the hope of deriving (V^R) from her self-trust has no argument | withdrawn; two routes stated as targets (accurate publication; traders that turn a rule's persistent decision advantage into exploitation) | §4, Targets W4a, W4b |
| the target for a principal weaker by class should have an allowance that does not depend on the gap between the classes | restated so | §4, Target W4 |

**Rulings that followed, and what they changed beyond repairs.** Legitimacy is a property of the process and a
conclusion: `TRUST.md` §5 is rewritten around a trust-preserving process, the history-level predicate of the
first follow-up no longer carries the name, and `CHAIN.md` states the theorem with the three wrongs as measured
shortfalls. `INSTANCE.md` is the joint instance the rulings require.

**What the second follow-up's executor checked itself.** Every exact number of the three tables and of
`CHAIN.md` §3, by a script in rational arithmetic kept outside the repository: the off-grid instance; the
affine identity of the cell bet on grids of $2$, $5$ and $20$ points; the factor-two instance and the properness
of its loss; the necessity instance's shares, its eight positive coordinates and their sum $1$; the gate
instance; the three chain instances; the parity. In Lean: the affine identity, the two-endpoint identity, that a
selector's regret is proper on the grid, and the chain's inequality. **Not checked:** the review's own
encodings, which the round has not seen; Propositions E, T and L beyond rereading the corrected steps.
