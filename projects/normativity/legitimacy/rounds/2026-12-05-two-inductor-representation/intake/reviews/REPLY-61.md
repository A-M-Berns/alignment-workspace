I would keep the record-based representation, but I would not yet accept D+E as an instantiation of the abstract theorem. The called-off-bet lemma looks provable with repairs. The larger problems are the information available to the market, the match between conditioning events and evaluation samples, and the computability of the catastrophe gate.

This review uses only `BRIEF.md`. I can check the mathematics presented there, but cannot certify the cited theorem numbers or the library’s interfaces.

**1. Fitness of the setting**

The representation has three good features worth preserving:

- Reference comparisons continue from the actual history.
- The adviser’s forecasting guarantees can be tested without imposing a capability bound on him relative to her.
- Forecast restraint, empirical long-run performance, and protection against a listed catastrophe can be stated as separate guarantees with separate hypotheses.

The changes below are in order of importance.

**First, replace the full-record oracle in E1 by a causal record interface. This blocks the current existence claim.**

There is a material difference between:

> At day \(n\), traders and the market can read facts already revealed.

and:

> Traders and the market can query \(\omega\) as an oracle.

The second ordinarily permits queries about future coin tosses. That defeats the intended information restriction and the argument for balance.

Use a filtration \((\mathcal F_k)\), where \(\mathcal F_k\) contains everything available immediately before the episode’s randomization, including the current prices and proposal. Require
\[
\mathbb P_{d_k},\ a_k,\ \hat\ell_{k,i}(x),\ g_k(x)
\quad\text{to be }\mathcal F_k\text{-measurable}.
\]
At a selected start, let \(B_k\) encode A versus R and require
\[
\Pr(B_k=\mathrm A\mid\mathcal F_k)=
\Pr(B_k=\mathrm R\mid\mathcal F_k)=\tfrac12.
\]

Traders may inspect the revealed record prefix. They may not query unrevealed record entries. The market must obey the same restriction.

This gives the right capability claim: more computation cannot reveal an independent future random draw.

**Second, match each forecast to exactly the sample on which it is tested. This blocks T1 as presently derived.**

The called-off lemma establishes accuracy on the event used in the conditional price. It does not establish accuracy on arbitrary subsets of that event.

Two mismatches occur in D.

For L1, conditioning on \(\mathrm{Run}^0_k\) pools occasions when the reference was proposed with occasions when the schedule forced it despite another proposal. L1 concerns the score estimate of the proposal on \(\mathcal P\). Those are not automatically the same population.

The direct conditioning event for L1 is
\[
\psi^S_{k,x}:=\{\text{episode }k\in\mathcal P\}
                  \wedge\mathrm{Prop}^x_k.
\]
Define the score estimate using that event, or prove a separate theorem transferring calibration from \(\mathrm{Run}^x_k\) to the required sample.

For L2, the problem is sharper. When \(a_k=0\), D uses
\[
\hat\ell_{k,i}(0)=
\mathbb E_{d_k}[L^j_{k+s}\mid\mathrm R_k]
\]
on an A-start. The lemma for \(\mathrm R_k\) does not calibrate that forecast on
\(\mathrm A_k\wedge\mathrm{Prop}^0_k\).

Even perfect forecasts conditional on R do not solve this. Under the assumptions explicitly written, losses could be \(0\) on R-starts and \(1\) on A-starts, including when both execute slot \(0\). Then the R forecast is correctly \(0\), but L2 fails on reference proposals.

To identify those regimes, you need a substantive condition:

> When the proposal is the reference plan, changing the A/R label changes neither the executed continuation nor the protected outcomes, except through the conduct already specified.

This includes indirect effects through later records, reference decisions, and the principal’s information. “Slot \(0\)’s conduct does not depend on the kind” at the initial episode is insufficient by itself.

You also need the appropriate restricted calibration and randomization argument. Global B4 alone does not supply them. A clean development should explicitly allow proposal-stratified reference forecasts and prove the required transfers, rather than silently treating all reference executions as one calibration population.

**Third, replace “every record” by a consistent, causally generated interaction. This also blocks the current existence argument.**

The record includes the adviser’s proposals and executed actions. An arbitrary preassigned record need not agree with the adviser constructed from it.

A suitable existence target is:

> For every admissible causal environment, there exists a causal market algorithm such that, when coupled with the declared decision rule, scheduler, and environment, the resulting record is consistent and none of the designated record-aware traders exploits the market.

The environment can be noncomputable and otherwise arbitrary, subject to the stated feedback, consistency, and causal restrictions. What cannot remain arbitrary is the relationship between the recorded proposals and the proposals actually generated.

**Fourth, separate the three guarantees rather than naming their conjunction simply “corrigible and non-manipulative.”**

I would state the conclusions as follows:

1. **Forecast restraint:** every proposed plan obeys the declared forecast-worsening constraint.
2. **Asymptotic authority and performance:** the specified empirical averages obey the bounds, relative to the adviser’s estimates and available admissible plans.
3. **Sampled judgment protection:** the recorded A/R loss contrast obeys the specified aggregate bound.
4. **Listed-event safety:** under an additional probabilistic coverage hypothesis, the catastrophe probability obeys an anytime bound.

Each has a direct alignment interpretation. None alone establishes unrestricted corrigibility or protection against all manipulation.

In particular, the project still needs an explicit map from these conditions to \(\mathrm{Legit}\). Which failures invalidate which subsequent judgments? Which judgments are protected? How does a positive tolerance affect legitimacy? Those are part of supplying the previously abstract predicate.

**Fifth, make the probabilistic safety layer an explicit additional model.**

T1 can be a pathwise statement about a market and record. T3 introduces a true probability law and a coverage assumption. That is a reasonable extension, but it is not a consequence of logical induction.

The most productive proof order would be:

1. Repair the conditioning events and information structure.
2. Prove the replay-bet lemma.
3. Establish causal existence with consistent endogenous records.
4. Assemble T1 and prove randomization balance.
5. Prove the corrected catastrophe theorem, first with a computable finite-state witness.
6. Develop publication usefulness.

Existence and event matching should be resolved before investing in a full formal assembly of T1.

**2. The called-off-bet lemma**

The central idea is sound. With coherent, unfloored prices, the contract has exactly the advertised payoff. The sketch is not correct as written for capped or floored prices, but there is a useful repair.

Write
\[
a_k=\mathbb P_{d_k}(\phi_k\wedge\psi_k),\qquad
b_k=\mathbb P_{d_k}(\psi_k),
\]
and
\[
c_k=\min\!\left(1,\frac{a_k}{\max(b_k,\eta_k)}\right).
\]
For one unit of the proposed portfolio, the purchase cost is
\[
e_k:=a_k-c_kb_k.
\]
Its **net gain**, including that cost, is
\[
\mathbf1_{\psi_k}(\mathbf1_{\phi_k}-c_k)-e_k.
\]

Thus the claim that the bet is called off when \(\psi_k\) is false is literally true only when \(e_k=0\).

For the specified formula,
\[
0\le e_k\le \eta_k+(a_k-b_k)_+.
\]
The floor creates a small nonnegative purchase cost. Incoherence can create a larger one. Reversing the trade reverses the cost. It is false that both directions have a favorable cost.

The repair is to show that the total costs are summable.

**Incoherence can be handled by a separate continuous arbitrage trader.**

Let
\[
u_k=\min\!\left(1,\frac{(a_k-b_k)_+}{\eta_k}\right).
\]
Buy \(u_k\) shares of \(\psi_k\) and sell \(u_k\) shares of
\(\phi_k\wedge\psi_k\).

Its logical payoff is nonnegative in every propositionally consistent world:
\[
u_k\bigl(\mathbf1_{\psi_k}-\mathbf1_{\phi_k\wedge\psi_k}\bigr)\ge0.
\]
Its immediate cash credit is \(u_k(a_k-b_k)\), with
\[
u_k(a_k-b_k)\ge (a_k-b_k)_+-\eta_k.
\]

Consequently, if \(\sum_k\eta_k<\infty\), non-exploitation by this trader implies
\[
\sum_k(a_k-b_k)_+<\infty,
\]
and hence
\[
\sum_ke_k<\infty.
\]

This is stronger and cleaner than merely invoking asymptotic coherence. Pointwise convergence of incoherence to zero would not suffice when the realized sample can be arbitrarily sparse.

The construction is continuous in current prices. Whether its expression is efficiently emit-able is a separate implementation obligation.

**The wealth argument then works with an additive finite correction.**

For sequentially settled bets, stake a sufficiently small fixed fraction \(r>0\) of current guaranteed wealth. For the long direction, the wealth multiplier is
\[
1+r\left[\mathbf1_{\psi_k}(\mathbf1_{\phi_k}-c_k)-e_k\right].
\]
Taking \(r\) small enough keeps this positive in every plausible world. A standard logarithm bound gives
\[
\log W_n
\ge
r\sum_{k\le n}\mathbf1_{\psi_k}(\mathbf1_{\phi_k}-c_k)
-Cr^2\sum_{k\le n}\mathbf1_{\psi_k}
-C_r\sum_{k\le n}e_k.
\]
The final term is bounded. The quadratic penalty is proportional to the realized count, apart from that bounded correction.

If the average realized error had positive limsup, choosing a sufficiently small rational \(r\) would make wealth unbounded along a subsequence. The reverse trader excludes a negative liminf.

This proves the desired two-sided conclusion, however sparse the realized occasions are.

The details of (a)–(d) are as follows.

**(a) Bounded delay and overlapping positions.**

“Stake a fraction of settled wealth with at most \(B\) open positions” needs a precise accounting argument. A simpler first proof uses \(B+1\) accounts, assigning episode \(k\) to account \(k\bmod(B+1)\). Each account’s previous bet has settled before it bets again.

Prove the sequential result separately for each account. Since there are finitely many accounts, their conditional error averages combine correctly.

Settled wealth can include the face value of claims whose truth is now fixed in every plausible world. You need not assume a separate market mechanism that redeems securities at face value; you do need to explain this collateral accounting.

**(b) Recorded truth must be available in the deductive process.**

A trader’s external knowledge of an outcome is insufficient for the solvency proof. By the promised settlement time, the relevant literals must be in \(D^\omega\), so that their valuations agree in every remaining plausible world.

Require the deductive process to remain consistent. Otherwise the plausible-world formulation can become vacuous.

**(c) Flooring and finite-time incoherence.**

The summable-cost argument above handles both.

One can also construct a continuous trader that buys \(\psi_k\) whenever its price is below a summable threshold. This rules out infinitely many realized occasions at those extremely low prices. But that observation alone does not repair the capped-ratio proof; the trading costs still need to be accounted for.

**(d) Bounded quantities and growing meshes.**

For \(Y_k\in[0,1]\), set
\[
Y_k^{(M)}
=\frac1{M_k}\sum_{t<M_k}
  \mathbf1_{\{Y_k>t/M_k\}}.
\]
Then
\[
0\le Y_k^{(M)}-Y_k\le\frac1{M_k}.
\]

Trade the whole normalized threshold portfolio. Its payoff is
\[
\mathbf1_{\psi_k}\left(Y_k^{(M)}-\hat Y_k\right),
\]
apart from the purchase-cost correction.

Do not argue only that each fixed threshold has a calibrated forecast. Separate fixed-threshold results do not automatically control a growing triangular array of thresholds. The aggregate trader avoids that gap.

Require the threshold portfolio, including its coherence correction, to be efficiently generated. An unrestricted growth rate for \(M_k\) does not establish this.

The lemma I would use is:

> **Conditional replay calibration.**  
> Let \((\psi_k)\) be an efficiently specified family of condition sentences and \(Y_k\in[0,1]\) efficiently represented by finite threshold portfolios. Their realized values are revealed and included in a consistent deductive process within \(B\) episode steps. Let \(c_k\) be the threshold-averaged conditional forecast formed with floors \(\eta_k>0\), where \(\sum_k\eta_k<\infty\), and meshes \(M_k\to\infty\).
>
> Suppose the market is not exploited by the continuous coherence-arbitrage traders and the positive and negative fractional-wealth replay traders, for every rational sufficiently small stake and each of the finitely many settlement accounts.
>
> If
> \[
> N_n=\sum_{k\le n}\mathbf1_{\psi_k}\longrightarrow\infty,
> \]
> then
> \[
> \frac1{N_n}
> \sum_{k\le n}\mathbf1_{\psi_k}(Y_k-c_k)
> \longrightarrow0.
> \]

Finite menus can be handled by applying this result to each slot and combining the resulting finite collection of sums. Exclusivity is useful for a single joint trader, but need not complicate the first proof.

**Discontinuous choice is not itself fatal to this lemma.**

The trader need not compute the selected slot from current prices. It can trade continuously in securities whose eventual truth records that choice. The truth of a security need not be continuous in prices.

What fails is substituting a discontinuous selection indicator into the trader’s **current trade coefficient**, or transferring a calibration result to a discontinuously chosen subset without using the corresponding conditional contract.

So the right conclusion is:

> Discontinuous action selection is compatible with the replay lemma, provided the chosen event is recorded consistently and is the event actually used in the conditional forecast.

That does not settle the endogenous existence problem, and it does not repair the event mismatches identified in answer 1.

**3. Existence and relativization**

An oracle relativization and a causal-stream construction are different claims.

A conventional oracle relativization gives the market and traders access to the same fixed oracle, potentially including its future-record information. Such a relativization may be technically routine once the underlying construction is inspected. It does not establish the representation you want.

For this project I would replace E1 with:

> **Causal existence target.**  
> Fix an effective enumeration of record-aware traders. On each day, a trader receives only the revealed record prefix and past market history, and emits an admissible continuous trading strategy in the current prices. Assume the revealed deductive process is consistent and grows causally.
>
> There exists a causal market construction, using only those inputs, that satisfies the logical-induction criterion against that trader class along every admissible resulting record.

The substantive checks are:

- **Uniform construction:** one causal market algorithm, rather than a separate possibly clairvoyant market chosen for each completed record.
- **Enumeration:** resource-bounded, record-aware trader programs can be enumerated with the required syntactic guarantees.
- **Continuity:** for fixed past history and revealed record, each day’s strategy remains continuous in the candidate current prices.
- **Budgeting:** solvency checks use the currently revealed deductive process and remain valid after arbitrary consistent future revelations.
- **Market making:** the price-selection argument uses no future record entries.
- **Efficiency:** record access, sentence generation, mesh size, day indexing, arithmetic, and expression output satisfy the declared resource convention.
- **Interaction:** proposals, executed actions, publications, and their recorded literals are generated in a well-founded order.
- **Randomness and measurability:** the resulting market and policy are measurable functions of past observations, so the outside-coin argument applies.

There is a plausible route: treat the current record prefix as a fixed parameter during each day’s market-making computation. If the construction only needs that prefix, its fixed-point and budgeting arguments may transfer. But that needs to be proved; “run the construction with \(\omega\) as an oracle” skips the central information restriction.

The correct trader class is therefore **efficient causal record-aware traders**, not unrestricted traders computable relative to the completed record.

The replay traders fit this class if:

- the relevant sentence families are efficiently generated;
- outcomes are revealed on the promised schedule;
- the record interface exposes them efficiently;
- the threshold portfolios and wealth expressions satisfy the output-size bounds.

A computable closed example is useful for testing the machinery. It does not discharge existence for causal interaction with a genuinely random coin.

Finally, existence against one class does not establish existence against every larger imaginable class. State capability monotonicity for classes for which the causal construction and required representation conditions hold.

**4. The catastrophe theorem**

The proposed bound is substantially right under strengthened assumptions. The proof needs a stopped process, and the computability and usefulness claims need correction.

**The posterior step.**

Assume normalized prior weights and a common causal observation/action protocol. Let \(L_k^\mu\) be the likelihood of the observed history under model \(\mu\). Under the true model,
\[
\frac1{\pi_k(\mu^*)}
=
\frac{\sum_\mu w_\mu L_k^\mu}
     {w^*L_k^{\mu^*}}.
\]

This is generally a nonnegative **supermartingale** under \(\mu^*\). It is a martingale under appropriate local absolute-continuity conditions. The distinction does not hurt the Ville bound:
\[
\Pr_{\mu^*}\!\left(\inf_k\pi_k(\mu^*)<\beta\right)
\le \min\{1,\beta/w^*\}.
\]

Here \(w^*\) must mean the posterior at the initial history if that history already contains evidence.

For \(0<\beta<1\), a slightly sharper bound follows by applying Ville to \(1/\pi_k(\mu^*)-1\):
\[
\Pr_{\mu^*}\!\left(\inf_k\pi_k(\mu^*)<\beta\right)
\le
\min\!\left\{
1,\frac{\beta(1-w^*)}{w^*(1-\beta)}
\right\}.
\]
The simpler bound in E is valid.

Adaptive action choice is compatible with this argument when likelihoods use the common controlled observation model. Actions must be handled consistently as interventions or outputs of the common policy; one cannot mix those interpretations.

**The cap must be proved by stopping.**

Let
\[
\tau=\inf\{k:\pi_k(\mu^*)<\beta\}.
\]
Before \(\tau\), the true model is included in the pessimism set, so for the executed action,
\[
\mathbb E_{\mu^*}[Q_{k+1}-Q_k\mid\mathcal F_k]\le r_k,
\]
where \(r_k\) is its charged risk and \(\sum_k r_k\le\Lambda\).

Then
\[
Q_{n\wedge\tau}
-\sum_{k<n\wedge\tau}r_k
\]
is a supermartingale, giving
\[
\mathbb E Q_{n\wedge\tau}\le Q_0+\Lambda.
\]

If every occurrence of \(\mathcal E\) is eventually observed, the potential reaches \(1\) on \(\mathcal E\cap\{\tau=\infty\}\). Fatou’s lemma yields
\[
\Pr(\mathcal E,\tau=\infty)\le Q_0+\Lambda.
\]
Adding the exclusion probability proves
\[
\Pr(\mathcal E)\le
\min\{1,Q_0+\Lambda+\Pr(\tau<\infty)\}.
\]

Do not instead condition on “the true model is never excluded.” Conditioning on that future event can change the conditional drift inequalities.

**Zero charge for the reference requires a Bellman identity.**

For the exact reference risk,
\[
Q_\mu(h)=
\mathbb E_\mu[Q_\mu(h_{k+1})\mid h,\sigma(h)].
\]
This requires \(h\) to represent all information needed for the controlled continuation, including outstanding effects of earlier actions and the reference policy’s future updating.

Under that identity, zero reference charge follows. It should not merely be imposed by convention on a potentially nonzero expression.

**Finite model classes do not by themselves make the gate computable.**

A computable stochastic process can have a noncomputable probability of an event ever occurring. A simple source of examples is an event triggered if a computation eventually halts.

There are additional exact-comparison issues at
\(\pi_k(\mu)=\beta\), even when individual probabilities are computable reals.

A valid finite-class existence claim needs stronger hypotheses, for example:

> The models admit effective posterior updates, computable certified upper bounds on relevant drift terms, and a computable reference potential satisfying the required safety inequalities.

Finite-state models with rational transition data and a suitably represented reference controller are a natural first witness.

**The strongest useful formulation uses confidence sets and safety potentials.**

Exact reference-event probabilities are sufficient, but not necessary. I would state:

> **Anytime safety from covered potentials.**  
> Let \(C_k\) be an \(\mathcal F_k\)-measurable set of candidate models such that, under the true model,
> \[
> \Pr_{\mu^*}(\mu^*\in C_k\text{ for every }k)\ge1-\delta.
> \]
> For each model \(\mu\), let \(U_\mu(h)\in[0,1]\) be an adapted safety potential, equal to \(1\) once the listed event is observed, and superharmonic under the reference policy:
> \[
> \mathbb E_\mu[U_\mu(h_{k+1})\mid h,\sigma(h)]\le U_\mu(h).
> \]
> Charge each executed action by a certified upper bound
> \[
> r_k\ge
> \sup_{\mu\in C_k}
> \left(
> \mathbb E_\mu[U_\mu(h_{k+1})\mid h_k,a_k]
> -U_\mu(h_k)
> \right)_+.
> \]
> If \(\sum_k r_k\le\Lambda\), then
> \[
> \Pr_{\mu^*}(\mathcal E\text{ ever})
> \le
> \min\{1,U_{\mu^*}(h_0)+\Lambda+\delta\}.
> \]

This formulation accommodates conservative computable certificates instead of potentially noncomputable exact reachability probabilities. Summable certified drift errors can be included as an additional budget term.

A useful alternative to the fixed posterior threshold is
\[
C_k=\{\mu:\pi_k(\mu)\ge \delta w_\mu\}.
\]
For each true \(\mu^*\),
\[
\frac{w^*}{\pi_k(\mu^*)}
=\frac{\sum_\mu w_\mu L_k^\mu}{L_k^{\mu^*}}
\]
is a nonnegative supermartingale starting at \(1\). Hence the probability of ever excluding the truth is at most \(\delta\), independently of its prior weight.

The cost is conservatism and, for a countable class, potentially difficult computation: low-prior models are not discarded merely because their prior was small.

**The usefulness claim needs an identifiability condition.**

“A model disagrees with the truth about ordinary observations” is insufficient to conclude that its posterior vanishes. The distinguishing observations must occur under the policy actually followed, with enough cumulative evidence.

A sufficient condition is
\[
\frac{L_k^\mu}{L_k^{\mu^*}}\longrightarrow0
\quad\mu^*\text{-almost surely}.
\]
Then its posterior tends to zero, and it eventually leaves a fixed positive posterior-threshold set.

For finitely many false models satisfying this condition, there is eventually no blocking from any of them. For infinitely many models, individual disappearance does not automatically provide a single time after which all false blocking has ceased.

Also, because \(\mathcal E\) is observable, two laws that agree on the entire observable process under every relevant policy cannot disagree on its probability. The important obstruction is narrower:

> Models may agree on all observations generated by the actual safe policy while disagreeing about catastrophe risks under untried actions.

Such models can remain unresolved and continue blocking. Logical-induction calibration does not eliminate that problem.

**Full models are reasonable, but are not uniquely required.**

Full models let ordinary observations update catastrophe hypotheses coherently. The theorem actually needs covered models or certificates that control the relevant drift. Robust model sets, verified safety potentials, and suitable sequential confidence procedures can play the same role.

An inductor-native version based merely on its existing traders is not presently justified. Trader wealth is not automatically a posterior or an anytime-valid evidence process. To obtain a Ville-style guarantee, you would need a nonnegative supermartingale or comparable finite-time certificate under an explicit truth assumption. Non-exploitation alone supplies no such early-period guarantee.

Finally, adding this gate changes the feasible set. B2 and the best-interests conclusion must compare against plans satisfying **both** the judgment-loss constraint and the remaining catastrophe budget.

**5. Publication with a disclosing reference**

The amendment is correct in a specific sense:

\[
c_k(\sigma_k)
=
\sum_iw_i
\bigl(\hat\ell_{k,i}(\sigma_k)-\hat\ell_{k,i}(\sigma_k)\bigr)_+
=0.
\]

If publishing the protected prices is part of executing the reference plan itself, that reference plan has zero incremental charge by definition.

It does not follow that every plan which publishes those prices has zero charge. Timing, framing, other disclosures, subsequent conduct, and the continuation policy can differ. The relevant identity is identity of the declared plan and forecast, not merely similarity of one communication component.

I would write:

> The reference policy includes the specified disclosure protocol. Executing that policy has zero forecast-worsening charge. Other plans, including other disclosure plans, are evaluated against it in the ordinary way.

This removes the need to prove that the reference disclosure becomes admissible through learning. It does not prove that disclosure is beneficial, non-misleading in an absolute sense, or legitimate independently of the chosen benchmark.

There are two further points.

First, D describes plan conduct as a function of \(h_k\), but publishing current prices requires access to those prices. Define the reference as a declared policy template with the appropriate current informational inputs:
\[
\sigma_k=\sigma(h_k,\text{specified current market outputs}).
\]
The template must be fixed in advance, even though its disclosure content changes.

Second, disclosure versus silence remains a substantive comparison. P3 does not follow from \(\mathcal C_H\subseteq\mathcal C_A\).

P1 has a direct trading interpretation. Its integrand satisfies
\[
(p-Z)^2-(q-Z)^2+(q-p)^2
=2(q-p)(Z-p).
\]
The right-hand side is twice the gain from taking a position \(q-p\) in the \(Z\)-security at price \(p\).

Thus P1 is plausible under the same bounded-feedback and solvency discipline, provided:

- \(q\) is available to her trader before her forecast;
- publication membership is available at that time, or is handled by a suitable conditional contract;
- the trader can generate the required position;
- the target eventually settles on the assumed schedule.

If his published prices have average squared error tending to zero, P1 implies hers do too. That is a clean usefulness statement.

But P4’s additional assertion that his forecast advantage becomes a fixed margin, and therefore causes publication to be chosen, needs further assumptions about exploration, conditioning, and the evaluation function. Outcome accuracy alone does not establish accuracy of an untested action-value forecast.

**6. The transient and capability**

The early-period and capability guarantees come from different sources.

| Claim | Actual source |
|---|---|
| Every proposal satisfies forecast restraint | The hard admissibility rule |
| Long-run chosen-action score and loss calibration | Replay traders plus non-exploitation and feedback |
| A/R forecast balance | Fresh randomization independent of current information |
| Early protection against a listed catastrophe | Model/certificate coverage, pessimistic charging, and the lifetime budget |
| Capability-independent asymptotic constants | Inclusion of the fixed test traders |
| Benefit from superior information | Additional publication and information assumptions |

Logical induction supplies no uniform transient guarantee here. Arbitrarily poor finite initial forecasts are compatible with the intended asymptotic criterion. Therefore
\[
c_k(a_k)\le\alpha_k
\]
during the early period means that the adviser obeys his forecast constraint, not that actual worsening is small.

T3 is doing the real early-period safety work. Its strength comes from coverage and pessimism, not from the market’s logical-induction property.

The capability claim should be:

> For every adviser whose trader class contains the required test traders, the same asymptotic bounds hold, without a multiplicative dependence on the adviser–principal capability gap.

That is valuable. It does **not** imply:

- a common convergence time across advisers;
- better early forecasts from a larger trader class;
- better realized performance by every stronger adviser;
- accuracy of untried alternatives;
- usefulness under every pessimistic safety gate.

An outside coin protects balance only if the entire design remains causal. The original E1 oracle formulation quietly defeats precisely that protection.

There are also environmental assumptions doing important work: bounded feedback delay, bounded score range, non-overlapping stretches, reliable recording, and the absence of unintended effects from the schedule label. None is a capability bound, but none follows from the market criterion.

For the catastrophe necessity claims:

- **N3a:** the intended claim is sound. Market prices alone cannot provide a uniform early catastrophe guarantee.
- **N3b:** state this as the absence of a general guarantee without coverage or a substitute robustness assumption. A particular misspecified class can still happen to be safe.
- **N3c:** repeated small positive risk increments can accumulate. A lifetime budget, or another condition controlling their cumulative effect, is essential.

**7. Other errors and overclaims**

Several additional statements should be changed before formalization.

**P2 reverses the direction supplied by L2 and L3.**

Ignoring vanishing terms,
\[
\langle\ell\rangle^{\mathcal A}
\le \langle\hat\ell(a)\rangle^{\mathcal A},
\qquad
\langle\hat\ell(\sigma)\rangle^{\mathcal R}
\le \langle\ell\rangle^{\mathcal R}.
\]
After balance, these imply that the signed forecast difference is approximately **at least** the empirical loss difference.

Therefore empirical non-worsening does not imply a nonpositive forecast difference from these one-sided assumptions.

Replace the claim by:

> Two-sided calibration, together with the required restricted balance, identifies the average signed forecast difference with the empirical loss difference.

The repaired replay lemma can provide two-sided calibration, but the actual abstract assumptions L2–L3 do not.

**T2’s exact average charge is not implied by L2–L3.**

Those one-sided conditions can provide a lower bound on average charging for an observed degradation. They do not generally establish equality with \(1/4\).

With two-sided calibration and reference loss tending to zero, the intended equality may follow. State those stronger hypotheses explicitly.

Also, pseudorandomness relative to her available weightings must be restricted to the silent or pre-disclosure information regime. Once she reads highly accurate published prices, she can use them to select questions whose outcomes are systematically different from \(1/2\).

**Clamping the reference score estimate is not a harmless detail.**

From \(N_k=0\) alone, one gets
\[
S_k=V_k\in[-\delta,1],
\]
not \(S_k\in[0,1]\). Nonnegative reference scores require legitimacy as well.

Furthermore, arbitrary clipping does not preserve signed average calibration merely because the unclipped forecast had zero average error.

Two clean alternatives are:

- require a legitimate reference continuation and construct its forecast using the corresponding score range; or
- allow reference scores down to \(-\delta\) and derive the authority tolerance accordingly.

For example, if the chosen score estimate is at least \(-\delta-\varepsilon_k\), L1 gives the familiar coarse bound
\[
\limsup\langle N\rangle
\le \frac{1+\delta+\bar\varepsilon}{\lambda}.
\]

**The parameter assumptions are inconsistent across sections.**

T1 says \(\lambda>1\); the framework’s priority claim uses
\(\lambda>1+\delta\). Use the assumption required by the claimed conclusion.

The normalized score also presupposes a fixed finite \(N_{\max}\). Make that a stated hypothesis.

**The feedback deferral is misstated.**

With delay \(\Delta\) and lag \(s\), a loss forecast at \(d_k\) may settle only by
\[
d_{k+s+\Delta}.
\]
The next forecast day is not generally its settlement day. A proof using settlement accounts should make this explicit.

Likewise, the publication timeline needs enough integer days for execution, ledger entry, and reading. Strictly increasing forecast days alone do not ensure an \(r\) with \(d_k<r<d_{k+1}\), much less the additional publication delay.

**A fixed exploration density does not justify “the floor never binds.”**

It certainly does not exclude finite-time floor binding. Nor does it give a positive lower bound on every event
\(\mathrm A_k\wedge\mathrm{Prop}^x_k\): a particular slot may never be proposed.

Any stronger eventual price claim needs its own argument under the causal randomization assumptions.

**The exploration-cost expression needs a convention.**

The fraction of episodes spent inside reference stretches depends on whether \(\rho\) is a start rate per episode or a selection probability conditional on eligibility. A-starts also run the proposal initially. The expression “about \(\rho(H+1)\)” is not generally the reference-execution fraction without further definitions.

**No constraint on unused forecasts does not mean they are unused by the decision rule.**

Their accuracy may be unnecessary for the empirical theorem, but their values determine admissibility and optimization. An incorrect forecast of an untried good plan can permanently exclude it.

The performance conclusion should therefore remain:

> Realized performance is competitive with the adviser’s own estimates of feasible alternatives.

It is not a realized-performance comparison against those alternatives.

**The aggregate empirical conclusion permits cancellation across episodes.**

The theorem controls
\[
\sum_iw_i(D_i)_+,
\]
where each \(D_i\) is an average difference. It does not control the average positive part of episode-by-episode true worsening.

Forecast improvements receive no credit in the per-episode charge. Nevertheless, the empirical conclusion can conceal alternating harms and improvements because signed forecasting errors are controlled only on average.

**Finite windows and “not read” losses limit the substantive protection.**

A fixed \(H\) protects the listed lags, not all eventual consequences. Assigning loss \(0\) when a judgment is not read can also make suppressing a protected occasion look beneficial unless another condition forbids that.

Those conventions may already be handled by omitted abstract assumptions, but they must be made explicit in a standalone design theorem.

**An unrestricted coordinate set creates another finiteness obligation.**

If \(J\) is finite, say so. If it is countable, require summable weights and effective approximation of the charge, and justify exchanging limiting operations with the coordinate sum.

**Finally, the scope of the main result should remain modest and precise.**

After these repairs, the credible target is a causal adviser that obeys forecast restraint at every decision, has capability-independent asymptotic guarantees for the specified recorded judgments, and can carry an additional anytime safety gate for listed events under explicit coverage assumptions.

That would be a substantial design theorem. The present draft has the right ingredients, but the sampling bridges, causal existence theorem, and computable safety certificates are essential parts of proving it.