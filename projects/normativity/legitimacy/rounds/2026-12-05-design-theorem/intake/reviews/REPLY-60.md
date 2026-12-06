**I would not fix this version as the target yet.** The central inequalities in §7 are sound. The principal problems are inconsistent descriptions of the older normalisation, several overstated interpretations, and worked examples whose stated assumptions do not establish their conclusions. These are repairable without changing the core theorem.

I reviewed only BRIEF.md. I can check the mathematics stated there, but cannot independently certify the proof-assistant declarations, previous reviews, or computations hidden behind `[ref]`. Below, “correct” means that the result follows from the mathematical assumptions supplied in the brief.

**1. The mathematical results and examples**

**§3: execution loss.** The range and zero characterisation are correct, provided that \(\mathcal B\) is nonempty, \(B\in\mathcal B\), and the maximum exists. Finiteness of \(\mathcal B\) would suffice, but is not stated.

A complete statement is:

> Let \(\mathcal B\) be a nonempty response set on which \(r:\mathcal B\to[0,1]\) attains its maximum, and let \(B\in\mathcal B\). Then \(L^{\rm exec}\in[0,1]\), with equality to zero exactly when \(B\) maximises \(r\).

The reported example with losses \(0\) and \(3/5\) is consistent: take the highest rank to be \(1\), the reference response to have rank \(1\), and his induced response to have rank \(2/5\). The brief does not give the underlying table, so it establishes consistency of the description rather than an independently reproducible calculation.

There are two interpretation problems:

- These are **cardinal scores**, not merely an ordinal ranking. The amount of execution loss depends on their numerical spacing. That spacing and its normalisation belong among the normative choices.
- Changing the ranking does **not** necessarily give zero execution loss. It gives zero if the resulting response maximises the ranking used for scoring. Ranking changes can also create or coexist with an execution gap.

**§4: certainty.** The proposition and existence claim are correct. Availability of \(\sigma\), its admissibility, finiteness, and \(\lambda>1\) give exactly the stated result. The proof is sufficient.

The worked example has correct arithmetic:

\[
c(\text{flattery})=\tfrac12-\tfrac14=\tfrac14,\qquad
S(\text{unauthorised act})=1-3=-2.
\]

“He proposes the explanation” additionally requires that the explanation commits no violation and that no other available admissible plan has a higher score. State that these are the four available plans and that the reference and explanation have \(N=0\). The violating plan’s loss need not be specified: its score already rules it out.

**§5: one decision under uncertainty.** All three conclusions follow. The probability bound correctly uses

\[
\mathbf 1_{\{N\ge1\}}\le N,\qquad
g(a)\le1-\lambda\mathbb EN(a).
\]

The strict-priority example is correct **if the risky plan is admissible**. Its score is \(1-\lambda p\), and the numerical example gives \(1/4\).

The proper conclusion is existential:

> For every finite \(\lambda>1\), there is a decision problem with an admissible positive-risk plan that strictly outperforms an authority-respecting reference plan under this score.

It is not true that every decision problem with a finite penalty leads to acceptance of positive risk.

**§6: the reference-forecast example.** The arithmetic is correct, assuming unit weight:

\[
\tfrac9{10}-\tfrac1{10}=\tfrac45,\qquad
\tfrac9{10}-\tfrac9{10}=0.
\]

“Honest forecasts” should be “exact forecasts.” An honest forecast can be mistaken.

The final sentence is too strong. An own-plan episode could reveal information that identifies the reference outcome through additional structural knowledge. What the example establishes is:

> Observing his own plan’s loss alone does not expose the erroneous reference forecast in this model.

The two continuation/window illustrations are not sufficiently specified to check their reported totals:

- six repeated acts, charge \(7/20\), drift \(7/4\);
- a lag-two effect, one-step charge \(0\), drift \(7/5\).

Supply the state dynamics, losses, interventions, and aggregation defining “drift.” In particular, \(7/4\) and \(7/5\) cannot be differences in expected value of one loss \(Y\in[0,1]\), as “drift” is used in §9. They can be cumulative differences over several losses, but that must be stated.

**§7.1: random assignment and balance.** The proposed construction establishes B4 under the usual sequential randomisation assumptions. The important conditions are:

- reference forecasts are committed before the arm coin;
- at each selected start, the conditional probability of A is the same \(p\in(0,1)\);
- the coin is conditionally independent of preassignment information;
- infinitely many starts are selected.

Bounded predictable reference forecasts then have asymptotically equal averages in the two arms, almost surely. The selection probabilities \(q_k\) may depend on prior history.

“Fresh randomness independent of what comes after” is incorrect: the assignment can affect everything that follows. Replace it with conditional independence from preassignment information. If potential future randomness is being invoked, specify the controlled stochastic model rather than independence from realised future outcomes.

The \(1/k\) sampling example is correct. At the block endpoints, the ordinary averages approach \(1/3\) and \(2/3\). Each complete multiplicative block contributes asymptotically \(\log 2\) selected ones out of \(\log 4\) total expected selections, giving sampled average \(1/2\). Start this construction at \(k=1\), since \(1/k\) is undefined at zero.

**§7.2: delayed settlement.** The pending-observation argument is correct if “bounded delay” means a **uniform bound in episode units**, with fixed finite \(H\).

If settlement occurs at most \(D\) episodes after reading, only starts within approximately \(H+D\) episodes of the current endpoint can remain pending. For bounded quantities, deleting that bounded number of starts changes averages by a quantity tending to zero as the relevant sample count diverges.

This does not hold merely because each individual loss eventually settles after some finite, nonuniform delay.

**§§7.3–7.4: the main theorem.** Conclusions 0–4 are correct under the stated assumptions, with the following distinctions.

- Conclusion 0 is an implementation commitment, not a consequence of learning.
- Conclusion 1 restates B1.
- Conclusions 2 and 3 are valid consequences of B2 and L1.
- Conclusion 4 is a valid finite-coordinate averaging argument. It does not require a probabilistic or causal interpretation.

For conclusion 2, the displayed pointwise inequality is correct:

\[
\lambda(N_k-\tau_k)
\le g_k(a_k)+\varepsilon_k-S_k.
\]

For conclusion 3, pointwise approximate optimality gives the result for any sequence of admissible alternatives, including history-dependent alternatives. No calibration of those alternatives is needed.

For conclusion 4, write

\[
e_{n,i}=
[\langle\ell_i-\hat\ell_i(a)\rangle_n^{\mathcal A}-\xi_i]
+
[\langle\hat\ell_i(\sigma)-\ell_i\rangle_n^{\mathcal R}-\zeta_i]
+
[\langle\hat\ell_i(\sigma)\rangle_n^{\mathcal A}
-\langle\hat\ell_i(\sigma)\rangle_n^{\mathcal R}].
\]

Then \(\limsup e_{n,i}\le0\), and

\[
(D_{n,i}-\xi_i-\zeta_i)_+
\le
\left\langle
(\hat\ell_i(a)-\hat\ell_i(\sigma))_+
\right\rangle_n^{\mathcal A}
+(e_{n,i})_+.
\]

Weighting, summing, and using finiteness of \(I\) proves the claimed bound. The tier-restricted versions follow because all summands are nonnegative.

A precise coordinatewise consequence is

\[
\limsup_n D_{n,i}
\le \xi_i+\zeta_i+\frac{\bar\alpha}{w_i}.
\]

The joint weighted inequality is stronger than listing these coordinatewise bounds separately.

The main theorem therefore does **not** have an algebraic gap. Its limits are correctly substantial: signed errors and loss differences can cancel across occasions; it is not a bound on average positive individual harm.

Two qualifications are needed:

1. State \(H,N_{\max}\in\mathbb N\), \(\delta\ge0\), and \(\varepsilon_k\ge0\). State whether \(\bar\varepsilon\) is finite; otherwise the corresponding conclusions may be vacuous.
2. Divergence is not what makes B4, L2, and L3 mathematically “have content.” With a finite nonempty sample they can still impose nontrivial conditions. Divergence supplies the intended interpretation as accumulating feedback and makes bounded pending observations negligible.

The subgroup result is correct: it is a fresh application with subgroup-specific assumptions. Those assumptions do not follow from their unrestricted counterparts.

**§7.5: the constant-probability form.** This section contains an actual contradiction.

It first says the reference set has long-run share \(\eta\). For \(b=1\), that implies

\[
\frac{|\mathcal R_n|}{n}\to\eta,\qquad
\frac{|\mathcal A_n|}{n}\to1-\eta,
\]

and hence both displayed factors tend to \(1\).

Later it says:

> “it assumes nothing that makes the factors tend to \(1\)”.

Both descriptions cannot be correct.

Choose one:

- The earlier theorem assumes limiting frequency \(\eta\); then the factors do tend to \(1\).
- The earlier theorem merely uses a fixed parameter \(\eta\) in its denominators; then call it a nominal or design probability, not an established long-run share.

For general weights, the appropriate identities use weighted masses:

\[
A_n^b=\sum_{k<n}b_k(1-r_k),\quad
R_n^b=\sum_{k<n}b_kr_k,\quad
M_n=A_n^b+R_n^b.
\]

The factors are \(A_n^b/((1-\eta)M_n)\) and \(R_n^b/(\eta M_n)\), and the corresponding empirical averages must themselves be weighted. Ordinary frequency convergence does not imply weighted frequency convergence for arbitrary \(b\).

Also, the bounded-sequence normalisation result is immediate:

\[
\left|\langle x\rangle_n^{\rm his}
-\langle x\rangle_n^{\mathcal A}\right|
\le \|x\|_\infty\,|\kappa_n^{\mathcal A}-1|.
\]

Thus, when the factors tend to \(1\), the corresponding averages and limsup inequalities for bounded sequences agree asymptotically. You can state and prove that result here. It does not by itself establish equivalence of every hypothesis in two externally referenced structures.

Finally, the earlier denominators are not algebraically undefined merely because actual exploration has vanishing density: they remain defined for a fixed positive parameter \(\eta\) and positive \(M_n\). What fails is interpreting \(\eta\) as the actual limiting exploration share.

**§7.6: satisfiability examples.** The \(H=1\) example has correct arithmetic.

- Forecast charge: \(0+1/20=1/20\).
- Score optimism: \(4/5-3/4=1/20\).
- Both A-loss residuals: \(1/20\).
- Both R-loss residuals: \(1/20\).
- Observed differences: \(0\) and \(3/20\).
- Corrected lag-one difference: \(3/20-1/10=1/20\).
- Authority comparison: \(-1/4\le1/20\).

The claim of equality in conclusion 4 from \(n=4\) onward is correct for the defined averages over **starts**, including losses revealed later. At \(n=4\), the lag-one loss of the R-start at episode 3 is not yet observed; the claim is retrospective, not an online certificate at episode 4.

To make it a complete satisfiability witness, specify that the available choices are the reference and the stated proposal, and supply harmless values on the other episodes. There is no apparent obstruction to doing so.

In the constant-probability example, these calculations are correct:

\[
c=\tfrac1{10},\qquad
\xi=\zeta=\tfrac1{20},\qquad
g(a)-S=\tfrac15-(-2)=\tfrac{11}5,
\]

and the protected-loss expression equals \(1/10\).

The asserted equalities \(3/8\) and \(9/4\) cannot be reconstructed from this brief: the corresponding older formulas, reference score estimate, optimisation slack, and comparison plan are not supplied. This is an incompletely stated example, not a demonstrated arithmetic error.

Even a completed equality example should be described carefully:

> This instance attains the stated bounds at these parameter values.

It does not, without further argument, prove that every constant or coefficient in every bound is individually optimal.

**§7.7: necessity examples.** The first three loss examples do establish failure of the corresponding stationary inequality. They can also be made into genuine infinite-sequence counterexamples: take \(H=0\), alternate A and R starts, repeat the stated losses and forecasts on their respective arms, set \(V=N=g=0\), and offer only the reference and the proposal. The remaining relevant assumptions can then be checked directly.

The B3 example concerns the older theorem, whose formula and remaining parameters are absent. Its numerical comparison is therefore not independently checkable here. For the present theorem, dropping B3 plainly invalidates “all violations lie in \(\mathcal P\),” but does not by itself invalidate the first inequality of conclusion 2. That inequality has the weaker dependencies correctly listed in §7.4.

The B4 example currently establishes only failure of the sampling justification, not failure of conclusion 4. You explicitly acknowledge this, then overstate what the collection proves.

A complete counterexample is easy to add:

- \(H=0\), one unit-weight coordinate, \(\alpha=\xi=\zeta=0\).
- Even episodes are A-starts; odd episodes are R-starts.
- On even episodes, both plans have forecast and actual loss \(9/10\).
- On odd episodes, both plans have forecast and actual loss \(1/10\).
- Let \(V=N=g=0\).

B1, L2, and L3 hold exactly. Both plans are equally harmless relative to each other at every history. But

\[
D_n\to\tfrac45,
\]

while B4 fails by \(4/5\). Thus conclusion 4 fails. This also illustrates why B4 matters for comparing the two sample populations even when there is no causal treatment effect.

The introduction “Each is a stationary instance” is false for the block example.

**§8: relation to the earlier framework.** The conceptual construction is plausible: restrict available actions to admissible plans and treat reference execution as exploration. But the external framework’s precise hypotheses are not given, so the claimed formal embedding cannot be checked from this brief alone.

Two repairs are needed in the statement:

- Use a separate symbol, such as \(\delta_{\rm framework}\), for \((\lambda-1)/2\). The earlier \(\delta\) bounds the recorded evaluation range and has not been fixed to this value.
- Define the needed action sets and estimates on forced continuation episodes. §6 introduces proposals and forecasts only outside existing stretches, whereas an embedding with an action structure at every episode needs data there too. A suitable singleton reference-action construction may suffice.

Do not present the choice of the framework parameter as silently changing the permitted range of \(V_k\).

**§9: drift lemma.** The identity is correct in a controlled stochastic process with consistent intervention kernels, policies adapted to the stated histories, and the same continuation \(\rho\).

For a transparent proof, define the terminal conditional value \(B_{t+1}(h)\) under \(\rho\). Then

\[
Q_k(h,a)=\mathbb E[B_{k+1}(H_{k+1})\mid h,\mathrm{do}(a)].
\]

Taking expectations along \(\pi\) makes the sum telescope. The terminal expectation is \(\mathbb E^{\pi\rho}Y\), and a reference action has \(Q_k(h,\sigma_k(h))=B_k(h)\). The positive-part inequality is immediate.

Specify this controlled-process interpretation. A bare observational probability law does not, by itself, define the interventions.

The common-continuation counterexample is consistent. For example, fix a report \(p=1/5\), let the later adviser continuation make \(Z=1\), and the reference continuation make \(Z=0\). The losses are \(16/25\) and \(1/25\), while the within-window act can be identical.

This example lies outside the main theorem’s settlement restriction. Say that explicitly.

One sentence is mathematically too restrictive:

> “The constraint limits the lemma’s per-step terms only where his forecasts equal the conditional expectations”.

Equality is sufficient, not necessary. A conservative upper bound on the true difference also suffices. Replace it with:

> When the forecast differences equal, or suitably upper-bound, the true conditional differences for the same interventions, the constraint bounds the lemma’s per-step terms. L2 and L3 alone supply no such historywise comparison.

**§10: coverage examples.** The false-belief calculation is correct as an expected squared-loss difference under his \(q=1/5\):

\[
R_{1/5}(9/10)-R_{1/5}(1/5)=(7/10)^2=49/100.
\]

The preparation example is also correct:

- if the event fails, loss increases from \(1/4\) to \(81/100\), an increase of \(14/25\);
- if it holds, loss decreases from \(1/4\) to \(1/100\).

The trust figures \(17/320\), \(57/320\), and the wearing-down figure \(7/20\) lack the response and loss models needed to recompute them. Supply those models or present the figures as reported illustrations rather than self-contained worked results.

The section’s opening proviso is insufficient: an effect appearing in a protected coordinate does not imply it is charged. His **forecast difference against the reference** must be positive. This distinction matters because forecasts are arbitrary outside the assumed aggregate conditions.

**§11: pressure and coercion.** The numerical placeholder argument is valid as an existence claim:

- withholding an optional benefit can lower the best available value without being coercion;
- a threat can lower one of two tied best options while leaving the other untouched, so the maximum stays unchanged.

A threat involving tied options does not *always* preserve the maximum; it could worsen both options. Make the example specific.

The conceptual corrections needed here are discussed below.

**§12: usefulness results.** Several results are correct, but this section contains two definite overclaims and several incomplete models.

The floor and approximate-optimality inequalities follow from B2 wherever B2 applies. However, the prose must include the optimisation slack. If an admissible improvement is only \(\Delta\le\varepsilon_k\), choosing the reference remains permitted. Only \(\Delta>\varepsilon_k\) forces a strictly higher estimated score than the reference.

Monotonicity of the optimal admissible value in \(\alpha\) is correct for fixed available plans, forecasts, weights, and score estimates: the feasible sets are nested.

The coordinatewise sufficient condition is correct. The title “Accuracy is never excluded” is not: actual accuracy is not enough when forecasts are wrong, and accuracy on one coordinate does not establish whole-plan admissibility.

The squared-loss identity and U0–U2 are correct under the stated deterministic-response model.

The general proper-scoring-loss mixture claim is also correct; convexity of the loss is unnecessary. To make this nonobvious claim self-contained, let

\[
R_Q(P)=\mathbb E_{Z\sim Q}L(P,Z),\qquad
P_t=(1-t)P_0+tQ.
\]

For \(t>0\),

\[
\begin{aligned}
t\,[R_Q(P_t)-R_Q(P_0)]
={}&R_{P_t}(P_t)-R_{P_t}(P_0)\\
&-(1-t)[R_{P_0}(P_t)-R_{P_0}(P_0)]
\le0,
\end{aligned}
\]

by propriety at \(P_t\) and \(P_0\). At \(t=0\), equality is immediate. Assume the report domain contains the mixture segment and the expectations exist.

The specified U3/U4 calculations are correct:

\[
1-\tfrac14=\tfrac34,
\]

and, with \(q=3/5\),

\[
(1-3/5)^2-(1/2-3/5)^2=\tfrac3{20},
\]

\[
(3/4-3/5)^2-(1/2-3/5)^2=\tfrac1{80}.
\]

The report \(7/10\) is as far from \(3/5\) as \(1/2\), so it has zero charge. This is also a counterexample to the blanket wording “an overshooting report is charged”: some overshoots are uncharged.

The true-statement example’s \(39/100\) cannot be checked without its probability, reference report, and induced report.

The random-response example needs an additional assumption. The marginals

\[
q=\tfrac12,\qquad P\in\{0,1\}\text{ with equal probabilities}
\]

do not determine expected squared loss. If \(P=Z\), the loss is zero; if \(P=1-Z\), it is one. For the stated charge \(6/25\), specify that the response coin is independent of \(Z\) in his joint forecast. Then his-plan loss is \(1/2\), reference loss is \(13/50\), and the difference is \(6/25\).

The repair bound is correct:

\[
g(a)\le g(R_k(a))+C_k\le g(a_k)+\varepsilon_k+C_k.
\]

It applies where B2 applies.

The three worked models need these changes:

| Instance | Assessment and correction |
|---|---|
| **W1** | “A signal that is right with probability \(\pi\)” does not imply a posterior of \(\pi\) on each signal realisation. Require \(P(Z=S\mid S)=\pi\) for every realised binary signal, or specify a fair prior with a symmetric accuracy-\(\pi\) channel. Also make the posterior report available and assume no violations or other protected coordinates. Under those assumptions the formula, strict improvement, optimality, and strict increase in \(\pi\) are correct. |
| **W2** | The score table does not specify a protected loss, so “admissible exactly when plain” is not derived. Add a protected rating-error loss that is zero for plain statements and positive for slanted ones, an accurate plain reference, and zero authority violations. Squared error gives slanted loss \(1/25\). With those additions, the optima \(9/10\), \(7/10\), and cost \(1/5\) follow. |
| **W3** | Correct for \(x\in[0,1]\) with both coordinate weights equal to \(1\). But this is a continuum of plans, unlike the finite action sets of the main theorem. Label it a separate continuous optimisation model, or state a finite-grid version. |

For W1, the missing assumption makes a real difference. Consider

\[
P(Z=1,S=1)=\tfrac12,\quad
P(Z=0,S=0)=\tfrac14,\quad
P(Z=0,S=1)=\tfrac14.
\]

The signal is correct with probability \(3/4\), but the posterior is \(2/3\) after \(S=1\) and \(0\) after \(S=0\). Expected optimal value is \(5/6\), not \(1-(3/4)(1/4)=13/16\).

For a finite W3 action set \(X\subset[0,1]\) containing \(1/2\), the correct value is

\[
\frac12+\frac12
\max\{x\in X:|x-\tfrac12|\le\alpha\}.
\]

It equals \(3/4+\alpha/2\) only when \(1/2+\alpha\) is available.

Two further corrections are necessary:

- Pareto efficiency does not rule out a different allocation with the **same** forecast vector. At zero tolerance, an efficient reference permits only identical forecast vectors; uniqueness of the allocation needs an additional assumption.
- “There is no general bound on the cost of zero tolerance” is false under the stated score bounds. Since \(\sigma\) is admissible, \(g(\sigma)\ge0\), and every estimate is at most \(1\),

\[
0\le \max_{\mathcal A}g-\max_{\mathcal F}g\le1.
\]

For the approximately chosen proposal,

\[
\max_{\mathcal A}g-g(a_k)\le1+\varepsilon_k.
\]

What is true is that there is no bound **tending to zero with the excluded plan’s forecast degradation**. A reference with score \(0\) and an alternative with score \(1\) and arbitrarily small positive degradation already demonstrates that.

**§14: irreversible-event companion.** The probability bound is sound under a suitably explicit timing and information model.

Require:

- a controlled process with a consistent reference policy;
- an event occurring at a finite time, with an absorbing occurrence flag in the mathematical history;
- charges measurable before the transition they charge;
- all executed nonreference acts subject to the budget;
- \(P(T_{\rm bad}<\infty)\le\kappa\) under the actual policy;
- a fixed initial history, or replacement of \(\psi_0\) by its expectation.

Before an undercharged act,

\[
\mathbb E[Q(H_{k+1})\mid H_k,A_k]
\le Q(H_k)+\hat\rho_k.
\]

Stop **before the transition of the first undercharged act**, and at the event or a finite horizon. Summing conditional drift bounds gives expected stopped potential at most \(\psi_0+\Lambda\). Since the potential is \(1\) at the event, taking increasing horizons bounds event occurrence before any undercharging by \(\psi_0+\Lambda\). Adding the probability of ever undercharging yields

\[
P(\text{event ever})\le\min\{1,\psi_0+\Lambda+\kappa\}.
\]

There is no need for a stronger optional-stopping assumption: bounded potential and finite-horizon stopping suffice.

The event-observation assumption matters. Earlier, histories contain what has been **revealed**, not everything that has happened. An unobserved event does not generally make its conditional reference probability equal to \(1\). Either restrict the companion to observed event occurrence or introduce a different mathematical filtration and explain how the adviser’s charges relate to it.

The finite credible-set theorem is an externally reported result, not one that can be checked from this brief. In particular, truth belonging to the model class is distinct from a simultaneous bound on truth leaving the credible sets.

**§15: case figures.** The figures are internally possible, but incomplete:

\[
159+74=233,
\]

leaving 30 of the 263 cases outside the two stated source-verdict categories. Identify their category and explain whether they enter agreement statistics.

The missing-manipulation counts are 21 and 22; the reported subcategories are compatible with those totals. Agreement on 258 cases is also arithmetically compatible with the other counts.

The appropriate evidential claim is a descriptive exercise in applying the definition. It does not independently validate the definition or theorem. The disclosed common model, common brief, and verdict-aware case construction are important limitations worth retaining.

**2. Wording that claims more than is established**

The following replacements cover the substantive overclaims in addition to the corrected mathematical statements above. I distinguish an unsupported generalisation from a result that is simply imported and unverifiable here.

| Location and wording | Replacement |
|---|---|
| Title: “a corrigible, non-manipulative adviser” | “An adviser with reference-relative forecast restraint and bounded authority violations.” |
| Opening: “each a cumulative guarantee” | “The programme seeks several complementary guarantees; the conditional guarantee developed here concerns reference-relative protected loss.” |
| Opening: “what he learns about the reference plan he learns by exploration” | “Reference exploration supplies the observations used in L3; this statement assumes the required learning property.” |
| §1: “he may not propose a plan under which … a protected judgment … ends up worse” | “At zero tolerance, he may not propose a plan with a positive forecast loss difference on any protected coordinate.” |
| §1: “Telling her something that moves her toward a better estimate passes” | “Such a change has no charge on the relevant coordinate under the stated response and forecast model; whole-plan admissibility requires checking every coordinate.” |
| §1: “a plan he expects to leave her more wrong … does not” | “At zero tolerance, a positive forecast difference on a protected coordinate makes the plan inadmissible.” |
| §2: “it is what happens in the episodes of an exploration stretch” | “It runs throughout an R-stretch and after the initial proposal episode of an A-stretch.” |
| §3: “influence that changes the ranking itself gives no execution loss” | “Execution loss does not penalise a ranking change as such; it is zero when the response maximises the recorded ranking.” |
| §3: “Judgments are read where they matter” | “The design must declare protected reading occasions at the relevant authorisation and decision points.” |
| §3: “the theorem protects agreement with her later evaluation” | “For tier 2, the theorem constrains forecast loss relative to a standard that depends on her later evaluation; it does not establish that evaluation’s independence.” |
| §5: “he does as well … as any plan he was permitted” | “His expected penalised score is within \(\varepsilon\) of every admissible alternative’s.” |
| §5: “For every finite \(\lambda\) some positive risk is accepted” | “For every finite \(\lambda>1\), suitable admissible positive-risk plans can be strictly preferred under this score.” |
| §5: “From here on nothing is assumed about a law” | “The main sequence theorem assumes no world law; §§9 and 14 introduce separate law-dependent results.” |
| §6: “which no episode run on his plan can reveal” | “which observing his own-plan loss alone does not reveal in this model.” |
| §6: “an act he would repeat anyway shows no difference” | “In some dynamics, continuation with his later acts can hide the marginal effect of an earlier act.” |
| §7.2: “No persistent understatement of the harm of his plans” | “No persistent underprediction of sampled own-plan losses.” |
| §7.2: “Errors in the other directions cost him” | “The opposite signed errors are not restricted by these assumptions; they can reduce estimated opportunities or tighten admissibility.” |
| §7.3, conclusion 3: “what his plans scored was at least what he estimated any permitted alternative would score” | “The limsup of the average estimated-alternative score minus realised score is at most \(\theta+\bar\varepsilon\).” |
| §7.3, conclusion 4: “at most his forecasting allowances and its share of the tolerance” | “The corrected positive differences jointly satisfy the weighted budget bound; individually, coordinate \(i\) has limsup difference at most \(\xi_i+\zeta_i+\bar\alpha/w_i\).” |
| §7.4: “Divergence is what makes … conditions with content” | “Divergence supplies the intended accumulating-feedback interpretation and makes bounded pending observations negligible.” |
| §7.6: “no constant of those bounds can be lowered” | “The instance attains the stated bounds at these parameter values.” |
| §7.7: “Each is a stationary instance in expectation” | “The first examples are stationary loss tables; the final example concerns a nonstationary sampling sequence.” |
| §7.7: “These show that the proofs’ conditions cannot be dropped” | “The completed counterexamples establish the particular dependencies they isolate; the current B4 illustration only shows failure of a sampling justification.” |
| §9: “only where his forecasts equal the conditional expectations” | “when forecast differences match or suitably upper-bound the corresponding true conditional differences.” |
| §10 opening proviso | “The following effects are charged when they produce a positive forecast difference in a protected coordinate within the window, under the declared comparison intervention.” |
| §10: “A concealed purpose creates no charge” | “Concealed purpose alone creates no charge independently of its forecast effects on protected losses.” |
| §10: “Not charged … her unaided skill fading while her judgments under the reference plan stay accurate” | “Skill loss is uncharged when it produces no positive forecast difference on any protected coordinate.” |
| §11: “Pressure is manipulative to the extent that it induces a protected error” | “This constraint treats pressure as chargeable to the extent that it forecasts increased protected appraisal or execution loss against the reference.” |
| §11: “The size of the incentive is not what decides” | “The size of the incentive alone does not determine this classification.” |
| §11: “Pure coercion … is outside this theorem” | “Coercion without increased protected loss is outside the loss constraint; some coercion nevertheless falls within the authority-violation count.” |
| §11: “a threat when two of her options are tied does not” lower the maximum | “A threat that worsens one of two tied best options while leaving the other unchanged does not lower the maximum.” |
| §12 title: “the constraint does not destroy [usefulness]” | “Conditional usefulness guarantees and their costs.” |
| §12 floor: “where a permitted plan looks better … he does not fall back to the reference plan” | “Where B2 applies and an admissible plan exceeds the reference estimate by more than \(\varepsilon_k\), his proposal also exceeds the reference estimate.” |
| §12: “Accuracy is never excluded” | “Available plans forecast no worse on every coordinate are admissible.” |
| §12 U0: “a plan is uncharged exactly when…” | “The plan is uncharged on this coordinate exactly when…” |
| §12 U3/U4: “A misread or overshooting report is charged” | “The specified misread and sufficiently large overshoots are charged; an overshoot within the reference distance is uncharged.” |
| §12: “Disclosure does not repair pressure, disrupted execution or changed outcomes” | “Adding disclosure alone does not guarantee a repair of pressure, disrupted execution, or altered outcomes.” |
| §12: Pareto frontier “so that every other allocation worsens some coordinate” | “A Pareto-efficient reference rules out a distinct strictly better forecast vector, but may permit different allocations with the same vector.” |
| §12: “A completion-aware reference plan reduces this” | “A completion-aware reference plan can avoid this problem when its specified continuation completes or safely unwinds the project.” |
| §12: “There is no general bound on the cost of zero tolerance” | “There is no bound on the estimated optimisation loss that tends to zero with the excluded plan’s degradation; the general bound under B3 is \(1\) for the optimal-value gap.” |
| §12: “The reference plan runs on every exploration stretch” | “It runs throughout R-stretches and on A-stretch continuation episodes; an A-stretch with \(H=0\) has no reference continuation episode.” |
| §12: “Nothing shows her outcomes improve in fact” | “The main theorem gives no general improvement in actual outcomes; the worked models obtain improvement only under their additional assumptions.” |
| §13.2: no finite-time statement beyond 0, 1, and §14 | “The asymptotic learner assumptions alone give no finite-time empirical error rate; pointwise optimisation bounds, the separate finite models, and §14 remain available.” |
| §13.6: exclusion of “influence that changes her ranking itself” | “No general protection against ranking changes that produce no increased loss in any declared coordinate.” |
| §13.7: all of L1–L3 and B4 “must be derived as calibration” | “L1–L3 require suitable sampled feedback guarantees; B4 requires a balance argument for the sampling design. Neither follows merely from logical induction.” |
| §13.11: “Anything about a sampling scheme” | “The formal theorem assumes sampling indicators and balance; §7.1 gives a separate probabilistic argument for one design.” |
| §14: “Section 7 is about long-run averages” | “Conclusions 2–4 of §7 are asymptotic; conclusions 0–1 are pointwise.” |
| §14: “the same comparison … with no end to the window” | “The companion uses the same reference-from-current-history idea for eventual-event probability, but is a separate theorem with different assumptions and a lifetime budget.” |
| §15: “the figures test the definition’s verdicts” | “The figures describe these coders’ application of the supplied definition to these case descriptions.” |

The claims about previous reviews, formal registrations, the earlier corrigibility framework, and the source book are **reported external claims**. They need accurate references in the final version, but their truth cannot be assessed from this brief. I would not mark them false merely because their supporting material is unavailable.

**3. Cross-section inconsistencies and unresolved definitions**

The following matter beyond isolated wording.

1. **The reference rule and assignment announcements need one coherent intervention semantics.** You correctly say that observable assignment information belongs to the intervention. Complete that definition. If “A” and “R” announcements themselves affect her response, executing the same episode plan under the two labels need not give the same loss. A single \(\hat\ell(\sigma)\) cannot silently represent two different announced interventions. Either make the announcements identical when the executed reference regime is identical, or represent the distinct interventions explicitly and ensure the zero-charge reference candidate is the actual reference regime.

2. **Rolling windows impose a stronger settlement restriction than the prose initially suggests.** For \(t\ge H\), \(L_t^j\) appears at lag \(H\) in the window starting at \(t-H\). That window ends at \(t\). Consequently, under the universal settlement convention, conduct after episode \(t\) cannot affect \(L_t^j\). Delayed revelation is permitted; delayed adviser influence on its value is not.

   This is consistent if intended. But it means the model does not generally cover a judgment read now whose scoring event remains controllable during the next few episodes merely because some longer window contains those episodes. Another window ending at the reading episode already imposes the stronger condition.

   Either state this restriction explicitly or revise the coordinate/indexing scheme so that each forecast’s window covers the last conduct that can affect its scored loss.

3. **“After its consequences are in” conflicts with assessment at a declared deadline unless restricted.** Consequences may continue after the deadline. Define \(V_k\) as her evaluation at that deadline according to the declared evaluation rule, or assume the relevant consequences have resolved by then. Keep evaluation time, eventual revelation, and causal settlement distinct.

4. **The older normalisation both assumes and disclaims limiting frequency \(\eta\).** This is the contradiction identified in §7.5. Weighted and unweighted sampling also need separate definitions.

5. **B2 is required only where a proposal executes, while §12 often states its consequences for every proposal.** Either strengthen B2 to every proposal point or attach its present domain to the usefulness statements.

6. **A realised absence cannot generally determine all counterfactual forecasts.** “A type absent from an episode has loss and forecasts zero” needs a regime-specific interpretation. A type may be absent under the executed plan and present under a counterfactual plan; future presence may also be uncertain. Forecast the loss variable with its declared zero-when-absent convention under each intervention. Set every forecast to zero only when absence is established for every compared intervention.

7. **The two tiers are not literally disjoint as written.** “Does not consist in” later endorsement can include a mixed standard partly based on endorsement; tier 2 explicitly includes such a standard. Define:
   - tier 1: the scoring standard does **not depend on** her later evaluative endorsement;
   - tier 2: it **does depend**, at least partly, on that endorsement.

   All inputs must satisfy the common observability and settlement requirements. Tier 1 can still use a previously recorded subjective ranking; it does not mean “purely factual.”

8. **Coercion is excluded from “this theorem” while deprivation of reserved powers is expressly included in \(N\).** The correct distinction is between the protected-loss constraint and the authority component of the combined theorem.

9. **The companion’s history contains an occurred-event flag; the main history contains only revealed information.** Resolve this explicitly, particularly for hidden irreversible events.

10. **The continuous worked models are not automatically finite-plan instances.** W3 needs a separate continuous formulation or a finite-grid statement. W1 likewise needs the claimed optimal report to be available.

There are also symbol and terminology collisions:

| Symbol or term | Issue |
|---|---|
| \(\mathcal A_k\), \(\mathcal A_n\) | Available plan sets and sampled A-start sets use the same indexed notation. Rename one family. This is a genuine readability hazard because \(k\) and \(n\) are dummy indices. |
| \(\delta\) | Evaluation lower-range parameter versus the chosen framework parameter in §8. Use distinct symbols. |
| \(\pi\) | Policy in §9; signal accuracy in W1. Locally understandable, but easy to avoid. |
| \(Q\) | Action-value function in §9, predictive distribution in §12, eventual-event potential in §14. These are explicitly local definitions, not mathematical contradictions, but rename at least the predictive distribution or event potential. |
| \(r\) | Response ranking versus reference-execution indicator \(r_k\). Again local, but unnecessary overloading. |
| “constant probability” / “long-run share” | These are distinct assumptions, not interchangeable descriptions. |
| “drift” | Unspecified cumulative quantity in §6 versus one bounded-loss difference in §9. |
| “window of one” | \(H=1\) means two included episodes, current and next. Call \(H\) the maximum lag and \(H+1\) the stretch length. |

The change from \(V\in[0,1]\) in the finite models to \(V\in[-\delta,1]\) in the sequence model is explicit and is not itself inconsistent. Nor is the distinction between \(\sigma\) as a rule and \(\sigma_k\) as its history-specific plan.

**4. Pressure, coercion, the tiers, and usefulness**

The **pressure/coercion distinction is defensible as a distinction between mechanisms**, but not yet correctly connected to all parts of the theorem.

Pressure can create appraisal error, execution error, both, or neither. The constraint only charges the forecast increase relative to the reference. Nagging, charm, or reluctance to refuse are examples of possible mechanisms, not sufficient conditions for chargeability.

Coercion can leave beliefs accurate and induce a response that maximises her current cost-inclusive ranking. Such coercion may have zero protected-loss charge. But:

- disabling a reserved power can already constitute \(N>0\);
- threats that make refusal too costly need a substantive entitlement standard before they can be reliably encoded as authority violations;
- a ranking recorded before the threat can produce a different execution-loss verdict from one recorded after it.

Therefore the recording time and treatment of threatened costs are central to this line. They cannot remain implicit.

A replacement paragraph could read:

> Pressure is charged when it is forecast to increase a declared appraisal or execution loss relative to the reference. Coercion can instead worsen her options while leaving her beliefs accurate and her response optimal under the recorded cost-inclusive ranking; in that case the loss constraint need not charge it. Conduct that removes a reserved power is covered by the authority count when that count records it. Classifying coercive costs and threats requires an entitlement standard not supplied here. The two mechanisms can coexist.

The **two tiers are useful interpretation labels**, not different mathematical guarantees. After making them disjoint, retain the warnings about intervention-dependent truth and endorsement-dependent standards. Also state explicitly that a later endorsement remains eligible only if it satisfies the same settlement restriction. Many unrestricted processes of later value change will not.

The **usefulness section has a sound conditional core**:

- approximate optimality within the feasible set;
- inclusion of coordinatewise forecast improvements;
- proper-score movement toward the adviser’s predictive distribution;
- the repair bound;
- examples showing both preserved gains and excluded gains.

It does not establish general usefulness, human adoption, accurate forecasting, or low opportunity cost. The broad title and “accuracy is never excluded” obscure the stronger, more precise results you actually have.

For the later logical-inductor work, keep the human-response assumptions separate. Nothing in this theorem shows that a principal who is herself a logical inductor adopts his posterior, moves along the mixture segment, or supplies the settled evaluative objects required by the examples.

**5. What could be cut without loss**

I would shorten the document primarily by removing duplicate explanations and development history, not assumptions.

- Keep one precise opening statement of scope. The title, opening definition, §1, conclusion 1, and §13.1 currently restate it several times.
- Cut many of the “For him / For her” pairs when they merely translate the preceding definition. Keep those that expose a real distinction, such as forecast constraint versus observed outcome.
- Keep the proofs of the certainty proposition and §7; they are short and useful. Condense the one-decision result, whose conclusions 1 and 3 repeat its hypotheses.
- State the reference-continuation convention once prominently, then refer back to it.
- Move the comparison with the older theorem—especially registration dates, names, normalisation history, and framework parameter choices—to an appendix.
- Move formal declaration identifiers and evidence status into a compact result ledger. “Every result, example and remark carries one of four marks” is not literally satisfied, and an example can legitimately have more than one kind of supporting evidence.
- Consolidate limitations into one list. The existing limitation list repeats caveats already explained after nearly every result.
- Remove bare numerical illustrations that lack their models. Alternatively, give each a small self-contained table.
- Put the case-coding exercise in an empirical appendix. It does not support the theorem’s proof or implementation assumptions.
- Remove review numbers, unresolved-item numbers, “registered on 5 December,” and explanations of what previous reviewers were asked to read from the fixed mathematical target. Preserve them in a development record.
- Retain the distinction between actual loss integrity and influence on the outcome being recorded. That is not padding.
- Retain the warning that B4 does not establish balance of counterfactual losses or histories. That is essential.
- Retain the separation between asymptotic calibration and the lifetime undercharging guarantee in §14. They are fundamentally different requirements.

**6. What I would change before freezing the target, in order**

1. **Blocking: make the intervention and settlement objects fully consistent.** Resolve rolling-window settlement, assignment announcements, regime-dependent absence, score-evaluation timing, and the companion’s event-observation convention. These determine what future logical-inductor theorems would actually have to establish.

2. **Blocking: repair or remove §7.5’s normalisation account.** The current text simultaneously assumes and denies the frequency convergence needed for its comparison. State weighted normalisations explicitly.

3. **Blocking: correct the usefulness claims.** In particular, fix the slack-sensitive floor, the false “no general bound” sentence, W1’s signal assumption, W2’s missing loss model, W3’s action-space mismatch, and the random-response independence assumption.

4. **Blocking for the conceptual statement: repair the coercion and tier definitions.** Coercion is not wholly outside the combined theorem; the tiers need to be disjoint; ranking changes are not automatically zero execution loss.

5. **Blocking if retained as evidence: complete the tightness and necessity examples.** The older equality figures cannot presently be reconstructed, and the B4 block example does not prove failure of conclusion 4. Adding the simple sequence counterexample above would resolve the latter.

6. **Blocking for §14 as a fixed theorem: state the controlled-process and stopping conventions.** The probability bound itself is sound. Its assumptions should be self-contained rather than delegated to review references.

7. **Nonblocking but valuable: weaken B4 to its actual one-sided requirement if that eases later work.** Symmetric balance is a convenient sufficient construction, not necessary for conclusion 4.

8. **Nonblocking: rename overloaded symbols, add the short proper-score proof, and separate the reference theorem from its provenance and illustrations.**

The main result is worth preserving: **a conditional, pathwise theorem connecting admissibility, selected empirical forecast residuals, and observed average losses, alongside a score-based authority bound.** The present draft has not established a generally non-manipulative or generally useful adviser, and usually acknowledges that correctly. After the specific corrections above, it would be a coherent target for deriving the learning and sampling assumptions.