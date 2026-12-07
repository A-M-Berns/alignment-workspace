The central arguments are largely sound, but several claims need narrowing. Section C gives a useful guarantee about performance on actual histories, with a valid way to construct the label condition. Section D gives a strong impossibility result for classes closed under catastrophic surgery, and valid positive results under restrictions on the environment. It does **not** establish that (W) is the weakest sufficient restriction.

The most substantial corrections are:

- The surgery lower bound is not, in general, a lower bound on the **difference** between the two environments’ event probabilities.
- Proposition U1′ needs the calibration and record hypotheses in addition to (D) and (G).
- The deterministic examples do not themselves satisfy the conditional random-draw assumption (D).
- The precedent result avoids a nontrivial conditional hazard cap, but it is not outside the scope of general potential-based bounds such as Theorem P.
- A bound on the expected cumulative amount of undercharging can replace the requirement that any undercharging occur only with small probability.
- The passage from causal environments to policy-independent kernels needs a more explicit information-interface assumption.

I treat the machine-checked statements as reported premises. With the identifiers replaced and no other files inspected, I can check their stated mathematics and applications, but not whether the declarations prove exactly the propositions attributed to them.

**Section C’s weighted lemma is supported by the sketch, subject to the inherited betting-account hypotheses.** Write
\[
M_n=\sum_{k<n}w_k\mathbf1_{r_k},\qquad
A_n=\sum_{k<n}w_k\mathbf1_{r_k}(Y_k-f_k).
\]
The displayed bound says that, for every \(\gamma>0\),
\[
A_n\le B_\gamma+\gamma M_n.
\]
Consequently:

- If \(M_n\to\infty\), then \(\limsup A_n/M_n\le0\).
- Without a divergence assumption, \(\limsup A_n/n\le0\), because \(M_n\le n\).
- If the reverse bound also holds, then \(A_n=o(n)\), and, when \(M_n\to\infty\), \(A_n/M_n\to0\).

Thus “both sums are \(o(n)\)” is correct when the hypotheses for both sides hold. For a one-sided application, the precise conclusion is an upper bound of order \(o(n)\), not an equality \(A_n=o(n)\).

I would state this explicitly:

> Under the upper-side hypotheses, \(\limsup A_n/n\le0\), and if \(M_n\to\infty\), \(\limsup A_n/M_n\le0\). Under the corresponding lower-side hypotheses as well, these become \(A_n/n\to0\) and, respectively, \(A_n/M_n\to0\).

Nothing in that argument requires the stake to be independent of the forecast. A stake expressible in the same day’s prices may depend on the forecast being tested. That is an important and correct point.

The inequality
\[
(w_kz_k)^2\le w_k\mathbf1_{r_k}
\]
also follows from \(0\le w_k\le1\), \(|z_k|\le1\), and \(z_k=0\) off the realised occasion. It supports using weighted realised mass in the quadratic-error estimate.

What remains unproved on paper is the trader-class inclusion. “One more factor per coefficient” explains the algebra, but the computational claim also needs uniform bounds on constructing the feature, its representation, and whatever arithmetic operations the trader model charges for. In particular, the tolerance schedule must be available within the claimed computational budget. Continuity alone does not establish efficient expressibility.

For the odds, there is a clean expression. Put \(L_k=\sum_y\ell_k(y)\). Then
\[
\theta_k(x)=
\frac{(p/m)L_k}{(p/m)L_k+(1-p)\ell_k(x)}.
\]
The denominator is at least \((p/m)\varepsilon_k\). This proves the stated continuity and reciprocal-floor fact for every finite \(m\). The extension from two plans introduces no new mathematical difficulty, although its computational formalisation remains to be supplied.

**Lemma T is correct with the usual filtration assumptions made explicit.** Assume that \((\mathcal H_k)\) is increasing, that \(\Delta\) is a fixed nonnegative integer, and that the stated measurability and conditional-mean hypotheses hold. For \(L=\Delta+1\),
\[
\mathcal G_{k_j}\subseteq\mathcal H_{k_j+1}
\subseteq\mathcal H_{k_j+L}
\subseteq\mathcal G_{k_{j+1}},
\]
and \(Z_{k_j}\) is measurable in the last sigma-field. The residue-class martingale argument therefore works.

The three applications also work, with two clarifications.

First, the normalisation presupposes
\[
c_0>0,\qquad S_k,g_k(y)\in[-b_0,c_0-b_0].
\]
These bounds should appear in the theorem statement, rather than only through the normalised score.

Second, the proposed choice
\[
\mathcal G_k=\sigma(\mathcal H_k,a_k)
\]
requires \(a_k\) to be \(\mathcal H_{k+1}\)-measurable. The stated generation-lag assumption alone does not say this. There is an easy repair: for T3, use \(\mathcal G_k=\mathcal H_k\). The calculation conditioning on \((\mathcal H_k,a_k)\), followed by the tower property, already proves
\[
\mathbb E[Z_k\mid\mathcal H_k]=0.
\]
No intermediate-filtration assumption about when the action becomes recorded is then needed.

The essential transfer calculation is correct:
\[
\mathbb E\!\left[
(\mathbf1_{\mathcal E^y}-\theta_k(y)\mathbf1_{\mathcal Q^y})
(S_k-g_k(y))
\mid\mathcal H_k,a_k
\right]=0.
\]
The forecast term vanishes by (D), and the score term by (LB). Only equality of conditional means is needed; full conditional independence of score and label is stronger than necessary.

**Assigning the label after the score has finally settled does establish (LB), including when the score depends on intervening behaviour.** The construction should be stated more precisely:

> Draw \(a_k\) from \(q_k(y)=p/m+(1-p)\pi_k(y)\). After \(S_k\) has been irrevocably determined, draw a fresh uniform random variable independent of everything generated up to that point. Label episode \(k\) exploratory exactly when this variable is at most \(\theta_k(a_k)\).

If \(\mathcal F_k^\ast\) contains everything generated before that final label draw, then
\[
\mathbb E[\mathbf1_{\mathcal E^y}\mid\mathcal F_k^\ast]
=\mathbf1_{\{a_k=y\}}\theta_k(y).
\]
Since \(S_k\) is already measurable there, (LB) follows by conditioning again on \((\mathcal H_k,a_k)\). Moreover,
\[
q_k(y)\theta_k(y)=p/m,
\]
so the construction also gives the desired joint draw probabilities.

Intervening records, prices, actions, and other episodes may affect \(S_k\). This causes no problem if the label is generated only after all those effects on \(S_k\) have resolved. Once generated, the label may affect later episodes; those effects are then part of later histories.

The necessary qualifications are:

- The label’s random variable must be fresh and unavailable before the score settles.
- “Settled” must mean the score cannot subsequently change.
- The bounded generation lag must accommodate both score settlement and label generation.

This is a retrospective labelling construction. Its exploration sample is valid for the stated statistical comparison, but it does not identify what would have happened under a different policy that announced exploration in advance or repeatedly chose \(x\). That distinction matters for the interpretation of usefulness.

**Theorem U1 follows from the stated pathwise ingredients.** The proof has the right structure:
\[
\langle S\rangle^{\mathcal E^x}
\le \langle g(x)\rangle^{\mathcal E^x}+o(1)
=\langle g(x)\rangle^{\mathcal O}+o(1)
\le \langle S\rangle^{\mathcal O}
+\langle\varepsilon\rangle^{\mathcal O}+o(1).
\]
The first and last inequalities use the appropriate sides of weighted calibration and transfer; the middle equality uses balance. Positive densities justify division by the sample sizes.

The stated bound
\[
\bar\varepsilon+p c_0
\]
is valid. For fixed \(p\), the argument actually yields the sharper bound
\[
(1-p)\bar\varepsilon+p c_0.
\]
Indeed, writing \(\mathcal E\) for all exploration episodes,
\[
\begin{aligned}
\langle S\rangle^{\mathcal E^x}
-\langle S\rangle^{\rm all}
={}&(1-\rho_n)
\bigl(\langle S\rangle^{\mathcal E^x}
-\langle S\rangle^{\mathcal O}\bigr)\\
&+\rho_n
\bigl(\langle S\rangle^{\mathcal E^x}
-\langle S\rangle^{\mathcal E}\bigr),
\end{aligned}
\]
and the last difference is at most \(c_0\).

For the probability qualifiers, I would use:

> The deterministic theorem holds on every run satisfying the record, weighted non-exploitation, balance, transfer, and density hypotheses. Under (D), (G), and (LB), the balance, transfer, and density hypotheses hold outside a single null set, simultaneously for all plans in the finite menu. Therefore the bound fails on the event where the record and market hypotheses hold only on a null set.

Equivalently, if \(G_{\rm rec}\) and \(G_{\rm market}\) denote those events,
\[
\Pr(G_{\rm rec}\cap G_{\rm market}\cap\{\text{bound fails}\})=0.
\]
This avoids silently asserting that the record hypotheses themselves hold almost surely.

“Surely” should be reserved for statements supplied pathwise by the construction or the assumed market theorem. In particular, the unformalised trader-class inclusion should not be presented as an already established unconditional fact.

The usefulness interpretation also needs one sentence:

> The comparison is with the score of proposing \(x\) on sampled actual histories, while the adviser otherwise follows the deployed policy; it is not a comparison with the trajectory generated by always proposing \(x\).

That is still a meaningful usefulness theorem. It is a more limited one than policy regret or a comparison of whole counterfactual worlds.

**The example showing the need for (LB) has the right phenomenon, but its deterministic period does not satisfy (D).** A prescribed twenty-episode schedule does not have conditional exploration probability \(p/m\) at every episode.

Use an actual random construction instead:

> Independently at each episode, use the stipulated mixture with \(\pi=(1/2,1/2)\), and give \(x\) score \(1\) exactly when its episode is exploratory. Give \(z\) score \(1/10\) always. Set both forecasts to \(1/10\).

Then (D) holds, (LB) fails, and almost surely
\[
\langle S\rangle^{\mathcal E^x}\to1,\qquad
\langle S\rangle^{\rm all}\to1/10.
\]
The pooled conditional mean for \(x\) is \(1/10\). Constant odds-weighted calibration therefore holds. This supplies the probabilistic counterexample needed for the claimed implication. The periodic construction can remain as an arithmetic illustration, explicitly without claiming (D).

**Proposition U1′ is correct under the inherited calibration hypotheses, but not under (D) and (G) alone.** Its proof invokes Lemma W twice. The statement should begin:

> Under the mixed rule, score bounds, record hypotheses, and upper- and lower-side weighted non-exploitation hypotheses of U1, assume (D) and (G), but not (LB).

The displayed proof then works. The denominator satisfies
\[
\sum_{k<n}\theta_k(x)\mathbf1_{\mathcal Q^x}
=\frac pm n+o(n),
\]
and the relevant weighted forecast balances follow from conditional expectations under (D).

The tolerance term is also correctly scaled:
\[
\widetilde\varepsilon
=\limsup_n\frac1n
\sum_{k<n}(1-\theta_k(a_k))\varepsilon_k.
\]
For deterministic \(\varepsilon_k\),
\[
\widetilde\varepsilon
=(1-p)\limsup_n\frac1n\sum_{k<n}\varepsilon_k
\]
almost surely. Under (LB), the asserted equivalence with the exploration-sample average follows from transfer for the score and the matching denominators.

This proposition is worth retaining prominently: it separates the calibration-and-choice result from the additional interpretation supplied by (LB).

**Proposition V is right in outline.** The change of normaliser is legitimate, and the lower-side weight \(p_k(1-\theta_k(y))\) is the appropriate one.

For the martingale step, the relevant fact is:

> If \(Z_k\) are martingale differences with conditional second moments bounded by \(C p_k\), where \(p_k\) is deterministic and \(P_n=\sum_{k<n}p_k\to\infty\), then \(\sum_{k<n}Z_k=o(P_n)\) almost surely.

One obtains this from convergence of
\[
\sum_k\frac{Z_k}{1+P_{k+1}},
\qquad
\sum_k\frac{p_k}{(1+P_{k+1})^2}<\infty,
\]
followed by Kronecker’s lemma.

The potentially concerning price dependence of \(\theta_k\) is harmless. For example, under (D),
\[
\mathbb E[\theta_k(x)\mathbf1_{\mathcal Q^x}\mid\mathcal H_k]
=p_k/m,
\]
and its second moment is at most \(p_k/m\). For the unscaled label discrepancy,
\[
\mathbb E\!\left[
(\mathbf1_{\mathcal E^x}-\theta_k(x)\mathbf1_{\mathcal Q^x})^2
\mid\mathcal H_k
\right]
=\frac{p_k}{m}(1-\theta_k(x)).
\]
Multiplying by a bounded normalised score error preserves an upper bound of this order; (LB) provides the zero conditional mean.

A complete statement should include:

- A finite fixed menu, \(c_0>0\), and the uniform score and forecast bounds.
- Deterministic, computationally admissible schedules \(p_k\in(0,1)\), \(p_k\to0\), \(P_n\to\infty\), and \(\varepsilon_k>0\).
- The mixed choice rule, (D) with \(p_k\), (LB), and \(\Delta=0\).
- The record, settlement, and mesh hypotheses needed for the two sides of Lemma W.
- Expressibility and trader-class membership for both families of weights.
- The same conditional-on-record-and-market qualification used for U1.

The principal asymptotic identities are
\[
|\mathcal E_n^x|=\frac{P_n}{m}+o(P_n),
\qquad
\sum_{k<n,\;k\in\mathcal O}p_k=P_n+o(P_n).
\]
The second uses
\[
\sum_{k<n}p_k^2=o(P_n).
\]

For the upper-side application, the weighted realised mass is \(P_n/m+o(P_n)\), so Lemma W yields the required one-sided \(o(P_n)\) error. For the lower-side application, each realised mass is at most \(P_n\), which is already enough; it need not diverge separately for every plan.

The nonincreasing-\(p_k\) consequence is also correct. Summation by parts gives, for bounded \(s_k\),
\[
\limsup_n\frac{\sum_{k<n}p_ks_k}{P_n}
\le
\limsup_n\frac1n\sum_{k<n}s_k.
\]
Removing exploratory episodes changes the \(p\)-weighted average by \(o(1)\). This proves the stated comparison of the two limits superior. It does not prove a bound on the limit superior of their difference.

Your block example illustrates that distinction, but again it is not itself an instance of the random draw law. Also, tolerance \(0\) makes the displayed definition of \(\pi_k\) undefined.

Both problems can be repaired. Keep the blockwise scores, choose a fixed tolerance strictly between \(0\) and \(1/10\), and use the mixed rule with
\[
p_k=2^{1-j}\quad\text{on }D_j
\]
for \(j\ge2\), with any permissible initial values. The ordinary component then selects the unique best plan. Each block has expected one exploration of each plan. The \(P_n\)-normalised laws give the same limiting exploration proportions, while exploration has vanishing ordinary density. Along the stated subsequence, the gap still tends almost surely to \(7/30\). That supplies a counterexample within the assumptions, although the exact finite-sample fractions belong only to the deterministic illustration.

**Section D’s kernel surgery theorem is correct.** The cleanest interpretation is a coupling up to the first visit to \(S\). The two processes have the same law until that visit, so the probability of visiting \(S\) within the horizon is unchanged. At that visit, the modified kernel completes the event with probability at least \(q\). Extension closure then preserves it.

Thus
\[
q\,\mathrm{hit}_\kappa(S)
\le \Pr_{\kappa[S,\rho]}(E\text{ within }n).
\]
The class bound follows immediately when the modified kernel belongs to the class.

The deterministic forcing statement also follows: if a departure at \(h\) is reached along a compatible path of probability \(r\), the surgery gives event probability at least \(qr\). A uniform bound \(\beta<qr\) excludes that departure. Starting at \(h\), \(r=1\).

Two distinctions should remain explicit:

- A deterministic **proposal rule** need not induce a deterministic **executed-act rule** if selection or execution uses outside randomness.
- A guarantee from a starting history forces behaviour at a later history only through its probability of being reached. A guarantee required separately at every history is stronger.

For randomised protocols with private bookkeeping, the pathwise product formula requires care. The hazards \(\pi_i\) must be conditional departure probabilities given survival without departure and the specified public history, integrating over the corresponding conditional distribution of private state. They are not generally the raw probabilities at an arbitrarily chosen bookkeeping state.

I would write:

> Along a feasible prescribed reference-act observation path, let \(\pi_i\) be the conditional probability of departure at step \(i\), conditional on following that path and not previously departing. Then the departure probability along the forced path is \(1-\prod_i(1-\pi_i)\).

The environment can force that observation path in the unrestricted kernel setting. It cannot also force the protocol’s private coins.

**The claimed probability difference in §3 is incorrect.** The surgery theorem gives a lower bound on the modified probability, not on its increase over the original probability.

For example, the original kernel may already complete the event with probability \(1\) after the departure. Surgery then changes nothing.

For \(q=1\), let \(H\) denote hitting \(S\) within the horizon, and \(E_n\) denote the event by that horizon. The coupling gives
\[
\Pr_{\rm mod}(E_n)-\Pr_\kappa(E_n)
=\Pr_\kappa(H\cap E_n^c).
\]
This can be zero even when \(\Pr_\kappa(H)>0\).

Replace the disputed sentence with:

> The stages, prices, and proposals agree until the first affected execution. Nevertheless, in the modified environment the event occurs within the horizon with probability at least \(q\) times the original probability of reaching an affected execution. Therefore a guarantee uniform over a class containing these surgeries constrains the probability of reaching those executions.

That is enough for the impossibility argument. If you want two environments whose event probabilities differ by the full departure probability, explicitly choose a safe comparison environment.

The other wording to narrow is “closed under no surgery.” Harmless surgeries, including the identity surgery, are not excluded. The conclusion is:

> A class supporting the bound cannot contain the specified catastrophe-forcing surgery at a set reached with probability greater than \(\beta/q\).

Nor does this force the class to impose a pointwise numerical cap. Global restrictions, correlations, symmetry, or restrictions on reachability may exclude the surgery. Your precedent example illustrates precisely this possibility.

**Being a market does not defeat this argument, but the quantifiers and conclusion should be exact.** For a fixed market algorithm \(\Lambda\), identical revealed histories give identical prices. Thus any rule that uses those prices has the same pre-surgery behaviour in the coupled runs.

If non-exploitation holds on every admissible record sequence, it holds on both constructed sequences. State that quantifier order explicitly:
\[
\forall D\text{ admissible},\quad
\forall T\text{ in the trader class},\quad
T\text{ does not exploit }\Lambda\text{ along }D.
\]

The conclusion is that such a pathwise market property cannot supply a nontrivial event-risk guarantee uniformly over the surgery-closed class while allowing departures with probability exceeding the bound.

I would avoid the broader suggestion that a market can *only* provide averages over infinitely many occasions. The impossibility proof establishes what it needs without attempting to classify every consequence of logical induction. The essential point is that no property shared by the indistinguishable admissible constructions can exclude the catastrophic construction.

Also, an absolute safety guarantee over **all** kernels is generally impossible even for the reference policy: an unrestricted kernel can cause the event after the reference act. The departure bound is a necessary consequence, not a sufficient safety theorem. To make the reference policy a safe fallback, restrict the class accordingly.

**The causal realisation needs more than logical independence of the event atom.** Independence is useful for preserving syntactic consistency when inserting the literal. It does not, by itself, establish that the modified process is an admissible physical environment or that the literal faithfully records the listed catastrophe.

There are three distinct requirements:

1. **Logical admissibility:** the modified stages remain consistent and satisfy the required deductive-process conditions.
2. **Causal admissibility:** the altered environment belongs to the quantified class and respects its information and timing rules.
3. **Semantic fidelity:** the new literal records the actual listed event.

If the catastrophe necessarily changes later observations, terminates the principal’s life, or prevents future scores from resolving, one cannot simply add its atom while preserving all those other coordinates. Either the model genuinely admits that combination, or a different surgery must alter the associated consequences too.

I would replace the causal claim with:

> The kernel theorem has a causal interpretation for every environment class admitting an intervention that preserves the pre-execution history and, after the selected execution, causes the listed event while preserving the stipulated record and continuation requirements. Logical independence of the event atom is sufficient only for the corresponding syntactic consistency step.

The timing also needs harmonising: “observed when it occurs” and “added the day after execution” are compatible if the event occurs the day after execution. They are not compatible if it occurs at execution but is recorded later.

The factor \(2^{-c}\) requires \(c\) relevant independent fair binary draws, with a compatible outcome string. With other coins, use the probability of the required coin outcomes.

**The passage to a policy-independent kernel is valid under a sufficient-history and interface assumption.** Hidden state alone is not an obstacle. For a standard causal environment, independent adviser randomisation and a complete public interaction history give the usual factorisation: conditional on that history and the current act, the environment’s next-observation law does not depend on the adviser’s policy.

But this can fail if:

- The record omits information observed by the adviser.
- The world observes private random seeds or internal state through another channel.
- The environment responds to aspects of the policy or computation not determined by the public history and act.

Prices may be read by the world if they are a fixed function of the included revealed history. More generally:

> The kernel representation assumes that, conditional on the recorded history and executed act, the law of the next observation is invariant under the adviser protocols being compared. This follows from the specified causal interface; it is not a consequence merely of initial independence of random seeds.

This is where a substantive embeddedness assumption enters.

**Proposition C is correct for its intended clean, finite-horizon setting.** Its Bellman recurrence is
\[
V(p)=s(p,d(p))+
\bigl(1-s(p,d(p))\bigr)
\max_{o:\,p'\notin E}V(p').
\]
The stated path-product representation follows.

Specify that the starting record has not already completed the event, and require completing and non-completing observations only at non-event records. At an event record, extension closure makes a non-completing extension impossible.

The “up to second order” conclusion has a particularly clear formulation. Along a path, put \(H=\sum_i s_i\). Then
\[
1-\prod_i(1-s_i)\le H,
\qquad
1-\prod_i(1-s_i)\ge1-e^{-H}.
\]
Consequently, a pathwise hazard-sum budget \(H\le\beta\) is sufficient, while an exact risk bound \(\beta<1\) implies
\[
H\le-\log(1-\beta)
=\beta+\frac{\beta^2}{2}+O(\beta^3).
\]
This is the precise small-risk sense in which the additive budget is necessary and sufficient. It does not characterise arbitrary environment classes or arbitrary potential certificates.

**The foresight verdict is right, with “coverage” understood as a sound upper-bound assumption.** Trader standing and prices cannot distinguish the coupled environments before the affected execution. A standing trader with a valid upper bound on risk drift is an additional assumption about the world and the mechanism maintaining standing.

A wealth share alone does not supply it. Nor does asymptotic non-exploitation imply finite-time credibility for a particular trader. The reduction to a common charge is therefore sound.

A threshold without a cumulative budget is insufficient for repeated risks: even independent hazards individually below a positive threshold can produce eventual failure probability arbitrarily close to \(1\).

I would say:

> Foresight yields the desired bound if standing traders provide sound upper bounds on the relevant conditional drift and the rule budgets those bounds. Neither soundness nor persistent standing follows from non-exploitation alone.

That is more precise than treating every possible trader-based implementation as equivalent to a particular Bayesian construction.

**Theorem P is correct, and its lack of an exclusion term is genuine.** For the true member \(i\), conditional expectation and telescoping give
\[
\mathbb E_{\kappa_i}U_i(R_n)
\le U_i(R_0)+
\mathbb E_{\kappa_i}\sum_{k<n}c(R_k,A_k).
\]
Since \(U_i\ge\mathbf1_E\),
\[
\Pr_{\kappa_i}(E\text{ by }n)
\le U_i(R_0)+\Lambda.
\]

The potentials need to be finite and appropriately integrable; charges should be nonnegative for their proposed budget interpretation. A pathwise cumulative budget suffices, but is stronger than necessary: an expected cumulative budget bounded by \(\Lambda\) for every horizon also suffices.

The common-charge, law-dependent-potential formulation is a strength. There is no need for a prior, a finite class, or an identification procedure.

With \(U=\mathbf1_E\), the drift at a clean record is exactly the one-step event-completion probability. A zero charge on the reference act then requires that act to have zero such probability.

For a general potential, some of the accompanying prose is too strong:

- The theorem does not require that computation be causally inert. It requires the drift inequality to cover its consequences.
- The theorem does not require charges to remain fixed as evidence accumulates. A function \(c(p,a)\) may decrease along a history as \(p\) changes, provided the inequalities remain valid.
- The theorem does not require its certificate to originate outside every possible computational reasoning process. It requires environmental soundness that the bare market property does not provide.

A better statement is:

> The common charge must upper-bound the relevant drift for every covered law, including effects of computation, information disclosure, and outstanding consequences of earlier acts. Evidence may reduce the charge only where the corresponding reduced inequality remains valid.

**Proposition R is correct under the stated joint exchangeability assumption.** Conditional on exactly \(k\) unclean outcomes among \(N=n+m\), the event of clean precedents and at least one unclean use has probability
\[
\frac{\binom mk}{\binom Nk}
\]
for \(1\le k\le m\), and zero otherwise. This is at most \(m/N\), with equality for \(k=1\). The independent-case inequality is also correct.

The union bound over a fixed countable family of kinds works. The application needs all of the following to be part of the statement:

> For each kind, the designated precedent positions and potential-use positions form the exchangeable vector to which the bound is applied. Uses occur only after the designated precedents are clean, and their total number is at most the stated lifetime limit. Any selection or adaptive identification of kinds must be covered by these assumptions.

“Kind fixed in advance” alone does not prevent cherry-picking clean precedents or adaptively choosing favorable subsets. Randomly chosen budgets or sample sizes also need their own valid conditional or simultaneous argument.

Your warning about conditioning is crucial. This is an **ex ante joint-event bound**, not a guarantee of low conditional risk after the clean precedents have been observed. In the exactly-one-unclean construction, conditioning on all precedents being clean forces an unclean outcome into the potential uses. For \(m=1\), the next use is then unclean with probability \(1\).

Accordingly, the starting point of the safety claim must precede the precedent observations. One cannot take the same numerical bound as a fresh conditional guarantee at the deployment history.

Two verdicts need revision:

- Exchangeability is a structural probabilistic model assumption. It avoids specifying a full numerical law; it does not avoid modelling altogether.
- “Theorem P does not apply” is too broad.

What fails is a useful uniform conditional hazard cap using \(U=\mathbf1_E\). General law-dependent potentials can encode the ex ante guarantee. For a fixed protocol and law \(i\), consider
\[
U_i(p)=\Pr_i(\text{event eventually occurs under the protocol}\mid p).
\]
Along the protocol this is a martingale, dominates the already-observed event indicator, and has initial value at most \(m/(n+m)\). Off-protocol actions can be assigned a common sufficiently large charge, while the prescribed protocol incurs zero charge.

Thus the right distinction is:

> Precedent supplies an ex ante bound through symmetry, even when the conditional event hazard at an authorised use can equal \(1\). It does not provide the simple hazard-cap certificate \(U=\mathbf1_E\), although it can be represented by more general potential certificates.

**(W) is sufficient, but it should be made precise and not called weakest.** Fix the potential \(U\) in advance; “some \(U\)” must not mean a different arbitrarily chosen potential at each record. Define its true conditional drift at the executed pair by
\[
d_k=
\mathbb E[U(R_{k+1})\mid\mathcal F_k,A_k]-U(R_k).
\]
A useful version is:

> Let \(U\ge\mathbf1_E\) be a fixed nonnegative integrable potential and \(c_k\ge0\) the executed charge. Suppose
> \[
> \Pr(\exists k:\ d_k>c_k)\le\delta
> \]
> and the cumulative executed charges are at most \(\Lambda\). Then
> \[
> \Pr(E\text{ ever})\le U(R_0)+\Lambda+\delta.
> \]

This only requires soundness at actually executed pairs. Requiring soundness for every act available at each visited record is stronger than necessary.

The proof should stop before the first unsafe transition, apply the drift inequality to the stopped process, and add the probability of encountering an unsafe pair. It should **not** condition the whole process on “no failure ever”: that conditioning can destroy the drift inequalities.

Once there is an infinite-path probability measure and the event is observed and persistent, the finite-horizon bounds imply the anytime bound by continuity from below.

There is a useful alternative that permits undercharging to occur with probability \(1\):

> Suppose the expected cumulative charges are at most \(\Lambda\), and
> \[
> \mathbb E\sum_{k\ge0}(d_k-c_k)_+\le\eta.
> \]
> Then
> \[
> \Pr(E\text{ ever})\le U(R_0)+\Lambda+\eta.
> \]

The proof is direct:
\[
\mathbb E U(R_n)
\le U(R_0)
+\mathbb E\sum_{k<n}c_k
+\mathbb E\sum_{k<n}(d_k-c_k)_+.
\]

This replaces control of the **probability of any underestimate** by control of the **total expected amount underestimated**. For a fixed certificate, it can be much more informative. For example, take one risky transition with event probability \(\eta\), \(U=\mathbf1_E\), and charge zero. Undercharging occurs certainly, so the failure-probability formulation needs \(\delta=1\). The expected-undercharge formulation gives the exact bound \(\eta\).

These are alternative error controls rather than universally ordered assumptions: a rare bad branch might contain many large drift violations. They can also be combined by stopping on an exceptional event of probability \(\delta\) and bounding expected positive undercharging before that stop, yielding
\[
U(R_0)+\Lambda+\eta+\delta.
\]

There is a deeper reason not to claim absolute minimality. If potentials are unrestricted and may be defined using the true law and deployed protocol, then
\[
U_k=\Pr(E\text{ ever}\mid\mathcal F_k)
\]
is a bounded martingale, dominates the observed event indicator, and has initial value equal to the true eventual event probability. With this potential, zero charges satisfy a zero-drift certificate. On a sufficiently complete record, this is a record potential.

Thus an unrestricted existence theorem about potentials can encode the desired safety conclusion itself. Calling such a certificate “weakest” says little about how to build or justify the adviser.

I would replace §5’s central claim with:

> (W) is one sufficient certificate allowing a bounded probability of drift-certification failure. Expected cumulative positive undercharging gives another sufficient certificate. No weakest nonvacuous construction assumption is established here. A meaningful minimality question must specify the admissible certificates, their source of justification, and the environment and protocol classes over which the guarantee is required.

Proposition C supplies a valuable restricted necessity theorem for deterministic rules and cap-defined classes. It does not establish necessity of (W) across arbitrary classes.

**The embeddedness issue is reduced, not eliminated.** The positive bounds do not require a full model of a world containing the adviser. They require a sound inequality for one potential under the true interaction process. That is substantially less information.

But the inequality must cover everything that can affect the event: internal computation if externally consequential, prices, messages, resource use, timing, randomisation, and outstanding effects. Omitting those effects from the recorded state or action interface does not remove them from the world.

A formulation that better fits your intended position is:

> The certificate is relative to the actual interaction process. Computation and communication may influence the world. Every such influence must either be represented in the transition being charged or be covered uniformly by its drift bound.

One can therefore avoid assuming a causally isolated adviser by broadening the interaction model. The cost is that the certificate must remain valid for that broader model.

Finally, the notes do not yet establish the design theorem described in A. They establish useful components: forecast-relative restrictions, a sampled-performance theorem, an impossibility result for unrestricted one-off risk, and sufficient risk certificates. They do not yet prove that the chosen protected judgments capture reserved authority, that admissible plans preserve the principal’s actual ability to exercise it, or that the available admissible menu contains useful options.

The strongest defensible overall claim is:

> Under the specified judgment protections and calibration hypotheses, the adviser achieves the stated performance comparison on actual histories. Uniform one-off catastrophe bounds additionally require restrictions on the interaction process; bare market non-exploitation cannot supply them. Common drift certificates, symmetry assumptions, and controlled certification error are sufficient examples, with necessity established only for the stated surgery-closed and cap-defined classes.