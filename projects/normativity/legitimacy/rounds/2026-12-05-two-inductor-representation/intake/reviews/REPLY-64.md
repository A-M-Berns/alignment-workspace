The main conclusion is that **Theorem U’s inequality is sound under its stated hypotheses, but Section E does not yet remove the usefulness obstruction.** Its weighted lemma needs a more explicit trader hypothesis, and its sampling argument needs an additional independence condition. That second gap is substantive: the argument can fail with one plan and perfectly calibrated forecasts.

There is nevertheless a promising repair. Always choose from the admissible menu, use one forecast per plan, and make the exploration label causally irrelevant to the outcome—most cleanly by assigning it as an audit label after the score settles. With that construction, the weighted lemma supports the intended constant-exploration theorem. It also appears sufficient for a stronger theorem with vanishing exploration, provided the comparison uses inverse-probability-weighted samples.

I read only `BRIEF.md`. I can check the mathematics presented there, but cannot verify claims about hidden declarations, their complete hypotheses, or their correspondence with the coupled run.

**For Section C, the proof of Theorem U is correct.** Its decomposition gives precisely the stated bound. In particular:

- Calibration on exploration occasions controls term (1).
- Balance controls term (2).
- The selection test controls term (3).
- Calibration on ordinary occasions controls term (4).
- The bounded score range controls term (5).

For the last step, writing \(\mathcal B=\mathcal P\setminus\mathcal O\), when both component averages are defined,
\[
\langle S\rangle^{\mathcal P}
=(1-\rho_n)\langle S\rangle^{\mathcal O}
+\rho_n\langle S\rangle^{\mathcal B}.
\]
Consequently,
\[
\langle S\rangle^{\mathcal O}-\langle S\rangle^{\mathcal P}
=\rho_n\bigl(\langle S\rangle^{\mathcal O}
-\langle S\rangle^{\mathcal B}\bigr)
\le \rho_n c_0.
\]
The empty-component cases are harmless once there are infinitely many ordinary episodes.

Calibration for each fixed ordinary plan also combines into calibration over ordinary episodes when the menu is finite. Plans chosen only finitely often contribute a vanishing amount; the others have their individual calibration guarantees. This aggregation needs to be part of what the cited declaration actually supplies.

The theorem is conditional in exactly the consequential way you identify: it does not establish its own sampling or liveness hypotheses. It can compare performance once sufficiently many ordinary and exploration occasions exist; it cannot make them exist.

There are four corrections or qualifications to the surrounding presentation.

First, the catastrophe gate is missing from the application of Proposition 2. That proposition defines its first sample using a draw of \(x\), but \(\mathcal E^x\) contains executions of \(x\). Those are different when the gate vetoes the draw. Admissibility at every ordinary episode does not, as written, imply eligibility for exploration.

I would use:

> A plan is **exploration-eligible** at an episode if it is admissible and satisfies every additional condition required for its exploration execution, including the catastrophe gate. The sampling corollary applies to a comparator that is exploration-eligible at every ordinary episode. On those episodes its exploration-execution probability is \(p/m\).

Alternatively, restrict both samples to the episodes where \(x\) is exploration-eligible. Then ordinary episodes outside that restriction must be included in the excluded share when comparing with all of \(\mathcal P\).

Any catastrophe gate intended to constrain all executions must also constrain ordinary selections. The present wording explicitly applies it only to exploration.

Second, the table’s description of \(\bar\rho\) has the inequality in the wrong direction if there are other nonordinary executions. By definition, \(\rho_n\) includes exploration **and** every other executed episode outside \(\mathcal O\). I would write:

> \(\rho_n\) is the total nonordinary share of executed proposals. It equals the exploration share when every executed proposal is either ordinary or exploratory. If every exploration draw executes and there are no other executions, \(\rho_n\to p\) almost surely.

Rejected exploration draws and additional executed episodes require their own accounting.

Third, the application of Proposition 2 assumes the forecasts are bounded. In particular,
\[
y_k=\frac{g^{\rm exp}_k(x)+b_0}{c_0}\in[0,1]
\]
must actually hold. It does not follow merely from atomic prices lying in \([0,1]\): an incoherent market can have
\[
P(\phi\wedge\psi)>P(\psi),
\]
so an unclipped conditional-price ratio can exceed one. A denominator floor alone does not prevent that.

If the representation already defines bounded conditional expectations, this is settled. Otherwise, state the boundedness hypothesis explicitly and check that the called-off lemma applies to the bounded forecast convention being used.

Fourth, “best act of the menu” is legitimate here because the menu is finite, but should retain its sampled meaning. The exact stronger formulation is
\[
\limsup_n
\max_x\left(
\langle S\rangle^{\mathcal E^x}_n
-\langle S\rangle^{\mathcal P}_n
\right)
\le \bar\varepsilon+\bar\rho c_0.
\]
That follows from the individual inequalities for finitely many \(x\). It remains a comparison of actual samples.

**Proposition 2 is mathematically correct for the samples it defines.** The fact that \(s_k\) depends partly on the current draw is not itself a problem. What matters is the centered increment
\[
\zeta_k=s_k(C_k-\theta).
\]
On an eligible episode, put \(a=p/m\) and \(b=1-p\). Then
\[
\mathbb E[\zeta_k\mid\mathcal H_k]
=a(1-\theta)-b\theta=0
\]
for \(\theta=a/(a+b)\).

Moreover, \(\zeta_k^2\le s_k\), and the same bound holds for \((\zeta_k y_k)^2\) when \(y_k\in[0,1]\). A martingale strong law normalized by the selected count therefore gives the two stated limits, including on arbitrarily sparse infinite selections. The displayed algebra then proves balance.

I would make the normalization explicit:

> On the event \(N_n=\sum_{k<n}s_k\to\infty\), the bounded martingale differences \(\zeta_k\) and \(\zeta_k y_k\), whose conditional second moments are controlled by the selection probabilities, satisfy
> \[
> \frac{\sum_{k<n}\zeta_k}{N_n}\to0,\qquad
> \frac{\sum_{k<n}\zeta_k y_k}{N_n}\to0
> \quad\text{almost surely}.
> \]

Whether the particular cited Lemma 3 applies with this nonpredictable \(s_k\) is a library question. The mathematical statement can be proved directly without requiring \(s_k\) itself to be predictable.

**The communication-and-act design is sound under the stated PE assumption, but PE is much stronger than “the judgment was expressed before execution.”**

For the reference communication, defining the charged forecast to be the reference forecast makes Proposition 1 immediate. The resulting protection in fact must then come from the causal assumption, as your text correctly says.

The important distinction is between a judgment and its eventual loss. A probability estimate may be recorded before an intervention, while the intervention changes the event against which that estimate is scored. For example, a prediction of recovery is made before treatment, but treatment affects recovery. The report is fixed; its eventual loss need not be.

Your PE expressly assumes that the **loss** is determined by step (2), so this is not a counterexample to PE. It shows how restrictive PE is.

I would state the operative assumption directly:

> For each protected coordinate to which Proposition 1 is applied, holding fixed the episode’s incoming history, communication, and relevant external randomness, replacing the executed act by the reference act leaves the protected loss unchanged.

If you want the particular proof that moves the coin after step (2), add:

> The protected loss is measurable before that coin is drawn.

These are distinct assumptions. An eventual loss can be unaffected by the act without already being measurable. That broader case needs an independence argument with delayed feedback, rather than the claim of pre-coin measurability.

The stated exclusions—post-execution judgments, later lags, and communications that identify different acts—are correct. I would also say explicitly that keeping the literal message fixed is insufficient if timing, interface state, disclosed metadata, or some other observable signal reveals which act or branch was selected.

Finally, approval of a menu is a legitimate authorization mechanism only if she has actually authorized delegation over that menu and selection procedure. The result does not itself establish that menu approval satisfies whatever authority she reserved. That belongs in the authority model.

For nonreference communications, changing forecasts from per-plan to per-communication also requires matching calibration conditions and trader families. Causal invariance under changing an act does not, by itself, identify conditional prices on differently selected historical samples.

**N2 is correct, including its arithmetic.** In each 200-episode block, \(x\) runs 99 times in the first half and once in the second. Its total forecast error cancels because
\[
99\left(\frac1{495}\right)=\frac15.
\]
Its pooled forecast average is therefore exactly \(1/2\). Plan \(z\) runs 100 times with score and forecast \(2/5\). Thus
\[
\langle S\rangle^{\mathcal P}=\frac9{20},\qquad
\langle S\rangle^{\mathcal E^x}=\frac12,
\]
while \(\rho=4/200=1/50\).

The exploration and ordinary forecast averages also agree: both put equal weight on the two forecast values. The example correctly isolates the failure of splitting pooled calibration into calibration on its parts.

Its stated limitation matters: this establishes the insufficiency of those sequence-level properties, not the existence of a full logical-inductor market realizing the example.

**N3 correctly identifies the liveness failure of this rule.** If neither conditioning event ever occurs, calibration on those events cannot force their forecasts together. A selection rule that waits for that agreement can wait forever.

I would narrow two sentences.

Instead of an unqualified claim that every hidden hypothesis is met, write:

> The displayed forecasts and execution sequence are compatible with the stated calibration requirements on the two unrealized conditions. The construction must separately be checked against any additional hypotheses of the market-existence theorem.

And instead of saying that positive ordinary share alone is what Theorem U needs, write:

> Theorem U gives a comparison on runs satisfying its sampling, balance, and calibration hypotheses. A positive limiting ordinary share excludes complete abstention, but is neither by itself sufficient for the theorem nor sufficient for a nontrivial numerical bound.

For example, if \(\bar\rho\) is close to one, the bound may still be nearly the full score range.

Likewise, N1 supports an impossibility claim about the displayed hypotheses, not every conceivable construction-only theorem:

> Calibration on realized conditions, together with this forecast-based admissibility rule, does not guarantee usefulness of a plan that remains inadmissible and untried. Any stronger guarantee must add a hypothesis or a design mechanism that addresses such plans.

That leaves room for additional structural knowledge, different forecast constructions, or families whose safety is established directly.

**For Section D, both repairs are substantively right, subject to the expressly unverified correspondence.**

The computational repair correctly measures all required computation against the day when the trader must act. A polynomial bound on output size does not imply that the output can be computed in polynomial time. Nor does polynomial time in a much later forecast day imply polynomial time in the current one.

The clean sufficient condition is:

> For every fixed family and every fixed shift it uses, there is a uniform algorithm which, at trading day \(d_k\), constructs the required parameters, threshold formulas, and trading expression in time polynomial in \(d_k\). Their encoded lengths and the number of thresholds are polynomially bounded in \(d_k\). Recognition and inversion of the forecast schedule are also polynomial-time in the current day.

The alternative involving
\[
d_{k+s}\le r_s(d_k)
\]
is sufficient by composition of polynomial bounds. Your example satisfies it. The finite collection of fixed shifts matters; a shift growing with the episode would require uniform bounds in that additional input.

The requirement for threshold atoms of \(\tilde S_k\) itself is also correct in general. Coarse thresholds of \(V_k\), even together with exact \(N_k\), need not determine a threshold of an affinely transformed score at a differently aligned grid point.

The corollary now makes the right distinctions:

- Trader non-exploitation is asserted pointwise along admissible runs.
- Semantic correctness and ranges of recorded quantities are placed on \(G_{\rm rec}\).
- Random-sampling conclusions hold almost surely on the divergence event.
- The resulting inequalities hold on their intersection.
- No positive probability for that intersection is claimed.
- No environment-independent exceptional set is claimed.

A concise statement would be:

> For every fixed measurable environment satisfying the specified execution, settlement, and randomization laws, there is a null set \(Z\) such that, on
> \[
> G_{\rm rec}\cap\{N_n\to\infty\}\setminus Z,
> \]
> the three inequalities hold, provided the stated correspondence with the formal theorem is correct. The trader non-exploitation conclusions hold on every admissible run.

Equivalently, the probability of failure **within** the displayed event is zero. This avoids suggesting a conditional probability given an event that might have probability zero.

The execution table and the explanation about stretch continuations are appropriately separated. Start-event fields can establish the formal numerical statement without establishing that a later loss has the intended causal interpretation. The stretch laws supply that interpretation.

What remains unresolved is real, rather than editorial: hidden identifiers prevent checking completeness of the table, off-by-one conventions for settlement, or whether the instantiated rule supplies every formal field. Also, Section D’s rule maximizing one estimate should not be silently identified with Section C’s two-estimate test. Applying the existence argument to C or E requires checking the new families and new selection rule.

**For Section E, the weighted lemma is a sound target, but “under the same hypotheses” is insufficiently precise.**

Continuity is not enough. An arbitrary continuous function can be computationally inaccessible, or its description can encode information unavailable to the permitted traders. Conversely, dependence on the forecast itself is not a problem: logical-induction traders are specifically allowed to respond to current prices through permitted continuous expressions.

I would use the following statement:

> **Weighted called-off calibration.** Assume the settlement, boundedness, floor-error, and mesh hypotheses of the called-off lemma. Let \(w_k\) be uniformly constructible at day \(d_k\) as an expression permitted by the trader class, using information and prices available then. Require \(0\le w_k\le1\) throughout the admissible price domain. Assume non-exploitation of the associated weighted test traders, including the prudent strategies needed for both signs of the forecast error. Then, on every run for which
> \[
> W_n=\sum_{k<n}w_k\mathbf1_{\psi_k}\to\infty,
> \]
> \[
> \frac{\sum_{k<n}w_k\mathbf1_{\psi_k}(Y_k-c_k)}{W_n}\to0.
> \]

For a full logical inductor, the substantive additional task is showing that these traders belong to the permitted efficient class. If the hypothesis is only non-exploitation by named original test families, the weighted families must be added explicitly.

The relevant requirements are:

- Uniform efficient construction in the **current trading day**.
- Membership in the allowed continuous expression language.
- Bounds sufficient for the trader’s risk control.
- Availability at trade time.
- The existing settlement and approximation controls.

No independence between \(w_k\) and \(c_k\) is needed. Weights can vanish. There is no conclusion on a sample with finite total realized weight.

The mathematical mechanism is standard prudent betting. In the ideal zero-cost, settled-contract case, a small fractional-capital bet has logarithmic return bounded below by
\[
\gamma\sum w_k\mathbf1_{\psi_k}(Y_k-c_k)
-C\gamma^2\sum w_k\mathbf1_{\psi_k}.
\]
A positive limiting-upper weighted bias produces unbounded wealth along a subsequence for sufficiently small \(\gamma\); the opposite bet handles negative bias. Bounded settlement lag can be handled using finitely many staggered strategies. The actual proof must incorporate the original floor and threshold errors and verify efficient expressibility.

Those approximation terms behave as desired under bounded weighting. For example, if the mesh error is \(e_k\to0\), then
\[
\frac{\sum_{k<n}w_k\mathbf1_{\psi_k}e_k}{W_n}\to0
\]
whenever \(W_n\to\infty\). Thus arbitrarily small positive weights do not themselves invalidate the lemma.

**The principal gap in E.3 is outcome-dependent sampling, not dependence of the weights on prices.**

Your conditional odds establish
\[
\Pr(\mathrm{Expl}\mid\mathcal H_k,X_k=x)=\theta_k,
\]
where \(X_k\) is the executed plan. To transfer an outcome-weighted average, you need more. A sufficient condition is
\[
\Pr(\mathrm{Expl}\mid\mathcal H_k,X_k=x,S_k)=\theta_k.
\tag{*}
\]
The first equality does not imply the second.

Here is a counterexample with one plan:

- Exploration occurs with probability \(p\).
- The score is \(1\) on exploration episodes and \(0\) on ordinary episodes.
- The pooled forecast is \(g=p\).

The pooled forecast is correct. Predictable weighted calibration also holds under the independent draws. Since there is one plan, \(\theta=p\), so both proposed weights are constants.

Nevertheless,
\[
\langle S-g\rangle^{\mathcal E}\to1-p,\qquad
\langle S-g\rangle^{\mathcal O}\to-p.
\]
Neither subsample is calibrated. Moreover,
\[
\langle S\rangle^{\mathcal E}
-\langle S\rangle^{\mathcal P}\to1-p,
\]
which exceeds the proposed cost \(p\) when \(p<1/2\).

This example requires no forecast error. The score simply depends on the branch.

A sufficient repair is:

> Conditional on the pre-draw history and the executed plan, the exploration/ordinary label is independent of the score through its settlement.

This must cover indirect effects through subsequent adviser behavior and records, not merely whether she sees a label immediately.

There is a particularly clean way to make this a construction condition rather than a behavioral assumption about her:

> Draw the executed plan directly from
> \[
> q_k(x)=\frac p m+(1-p)\pi_k(x).
> \]
> Execute it without generating a behaviorally relevant branch label. After its score settles, assign an exploration audit label with probability
> \[
> \theta_k(x)=\frac{p/m}{q_k(x)},
> \]
> using fresh outside randomness. Record the complementary label as ordinary.

The resulting joint probabilities are exactly
\[
\Pr(X_k=x,\mathrm{Expl}\mid\mathcal H_k)=p/m,
\]
\[
\Pr(X_k=x,\mathrm{Ord}\mid\mathcal H_k)=(1-p)\pi_k(x).
\]
The label cannot affect an already settled score. These are audited exploration samples of a policy containing an exploration component.

Under condition \((*)\), or this audit construction, the intended martingale transfer works. For example,
\[
\sum_{k<n}
\left(
\mathbf1_{\mathcal E^x_k}
-\theta_k(x)\mathbf1_{\{X_k=x\}}
\right)(S_k-g_k(x))
\]
has the required centered increments, with delayed-feedback handling where necessary. The corresponding count difference is controlled as well.

Zeros of \(\pi_k(x)\) cause no difficulty. If a plan has only finitely many ordinary selections, there is no ordinary-subsample limit to claim for it, and its contribution to the aggregate ordinary average vanishes. On an infinite ordinary subsample, the relevant weighted mass must be shown to diverge; standard compensator/count arguments supply that under the stated draw law.

**The continuous choice rule is reasonable for a fixed always-admissible menu, but not as written for an arbitrary price-dependent admissible set.**

For a fixed finite menu and \(\varepsilon>0\),
\[
\pi_k(x)=
\frac{(g_k(x)-\max_z g_k(z)+\varepsilon)_+}
{\sum_y(g_k(y)-\max_z g_k(z)+\varepsilon)_+}
\]
is continuous, has a positive denominator, and gives positive probability only to plans within \(\varepsilon\) of the maximum.

At \(\varepsilon=0\), this formula is undefined. Exact maximization also generally lacks a continuous selection across ties. Use \(\varepsilon_k>0\), possibly tending to zero.

Hard admissibility boundaries create a separate discontinuity. Consider a reference plan with score \(0\) and another plan with score \(1\) that becomes inadmissible when its charge crosses a threshold. With \(\varepsilon<1\), near-optimality can require choosing the second plan whenever it is admissible, while safety requires assigning it probability zero immediately across the boundary. A globally continuous choice rule need not exist.

I would initially state E for the fixed, always-admissible family of C.5. Extensions can use safety margins or a weaker comparison class, but must specify how they handle the boundary.

There is also a sampling mismatch: “uniformly drawn admissible plan” gives probability \(p/|A_k|\), not \(p/m\), when the admissible set varies. The latter is correct for a fixed fully admissible menu, or for fixed-slot sampling with a separately specified rejection rule.

**There is a simpler proof than calibrating both exploration and ordinary subsamples.** You only need exploration-subsample calibration and pooled calibration.

Let every episode execute \(X_k\), and use one bounded pooled forecast \(g_k(x)\). Finite-menu pooled calibration gives
\[
\frac1n\sum_{k<n}\bigl(S_k-g_k(X_k)\bigr)\to0.
\]
The outside draw gives
\[
\frac1n\sum_{k<n}
\left(g_k(X_k)-\sum_xq_k(x)g_k(x)\right)\to0.
\]
Hence
\[
\frac1n\sum_{k<n}S_k
=
\frac1n\sum_{k<n}\sum_xq_k(x)g_k(x)+o(1).
\tag{1}
\]

This avoids proving calibration on each ordinary subsample. The weighted lemma with \(\theta_k(x)\) supplies the exploration comparison; weights \(1-\theta_k(x)\) are unnecessary for this usefulness proof.

Always selecting from the safe menu removes N3 by construction. The weighted argument then establishes usefulness, rather than being responsible for liveness.

**Vanishing exploration is possible, but not with the original unweighted sample benchmark in arbitrary changing environments.**

The failure is more than a missing proof. Consider one plan, exact forecasts, and \(p_k\) proportional to \(1/k\). Set its score to \(1\) on
\[
[4^j,2\cdot4^j)
\]
and to \(0\) on
\[
[2\cdot4^j,4^{j+1}).
\]
Exploration-weighted time gives asymptotically equal weight to those two intervals, so the exploration sample average tends to \(1/2\). At horizons \(n=4^r\), the ordinary calendar-time score average tends to \(1/3\). Thus an asymptotic gap of \(1/6\) remains even though exploration’s share vanishes and every forecast is exact.

The correct remedy is to change the benchmark to an equal-time estimate formed from the sparse observations.

For \(q_k^{\rm exp}(x)=p_k/m\), define
\[
B_n(x)=
\frac1n\sum_{k<n}
\frac{\mathbf1_{\mathcal E^x_k}S_k}{q_k^{\rm exp}(x)}.
\tag{2}
\]
This is an inverse-probability-weighted benchmark consisting entirely of observed outcomes. Its self-normalized version, dividing instead by the sum of the observation weights, is asymptotically equivalent under the conditions below.

A suitable schedule is \(p_k\) decreasing roughly as \(k^{-1/2}\), with a uniformly computable rational implementation. More generally, regularly varying schedules of order \(k^{-\alpha}\), \(0<\alpha<1\), are promising.

Notably, a convergence rate for calibration is not necessary for this step. For the square-root schedule, exploration calibration gives
\[
R_n(x):=
\sum_{k<n}\mathbf1_{\mathcal E^x_k}
\bigl(S_k-g_k(x)\bigr)
=o(\sqrt n).
\]
Summation by parts then yields
\[
\frac1n\sum_{k<n}
\frac{\mathbf1_{\mathcal E^x_k}
(S_k-g_k(x))}{q_k^{\rm exp}(x)}
\to0.
\]
For the idealized reciprocal weight proportional to \(\sqrt{k}\), the boundary term is \(\sqrt n\,o(\sqrt n)=o(n)\), and the remaining sum is also \(o(n)\).

The forecast-sampling martingale is controlled because
\[
\sum_k\frac{1}{k^2q_k^{\rm exp}(x)}<\infty
\]
for this schedule. Therefore,
\[
B_n(x)-\frac1n\sum_{k<n}g_k(x)\to0.
\tag{3}
\]

This establishes the needed calendar-time comparison. The schedule restrictions matter: arbitrary vanishing probabilities, or merely \(\sum p_k=\infty\), are not enough for this argument.

**The usefulness theorem I would target has two versions.**

The first is the shortest repair of your present objective:

> **Fixed-menu sampled usefulness.** Let a finite menu of \(m\) plans be admissible by construction. Every decision episode executes one plan. Scores and forecasts lie in an interval of width \(c_0\). Assume the record, settlement, computational, and non-exploitation hypotheses sufficient for pooled and price-weighted called-off calibration.
>
> Use constant exploration probability \(p\in(0,1)\), an efficiently expressible continuous choice distribution supported within \(\varepsilon_k>0\) of the maximum forecast, and branch-independent exploration labels, for example the post-settlement audit construction.
>
> If
> \[
> \limsup_n\frac1n\sum_{k<n}\varepsilon_k\le\bar\varepsilon,
> \]
> then, almost surely on the record-correctness event,
> \[
> \limsup_n\max_x
> \left(
> \langle S\rangle^{\mathcal E^x}_n
> -\frac1n\sum_{k<n}S_k
> \right)
> \le
> (1-p)\bar\varepsilon+
> p\left(1-\frac1m\right)c_0.
> \]

Your proposed \(\bar\varepsilon+pc_0\) is a valid weaker bound. The displayed sharpening follows because uniform exploration includes a maximizing plan:
\[
\max_xg_k(x)-\frac1m\sum_xg_k(x)
\le\left(1-\frac1m\right)c_0.
\]
Equation (1), exploration calibration, and constant-odds balance prove the result.

This theorem forces infinitely many ordinary and exploration occasions. It therefore fixes N3, rather than assuming away the failure.

The stronger target is:

> **Vanishing-exploration usefulness on reweighted samples.** Under the same fixed-menu, record, computational, and weighted-calibration assumptions, use the post-settlement audit construction with a regular exploration schedule \(p_k\asymp k^{-1/2}\). Let \(\varepsilon_k>0\) have vanishing calendar-time average, and define \(B_n(x)\) by (2).
>
> Then every plan is explored infinitely often, exploration has asymptotic share zero, and, almost surely on the record-correctness event,
> \[
> \limsup_n\max_x
> \left(
> B_n(x)-\frac1n\sum_{k<n}S_k
> \right)\le0.
> \]

The proof combines (1) and (3) with
\[
\sum_xq_k(x)g_k(x)
\ge
\max_xg_k(x)
-(1-p_k)\varepsilon_k
-p_k\left(1-\frac1m\right)c_0.
\]
Both average costs vanish.

I would make the first theorem the immediate implementation target and the second the next mathematical target. Neither is machine-checked by anything supplied in the brief.

With additional weighted trader families, the second approach can also compare against specified efficient, forecast-time policy distributions that switch among the menu’s plans. Their benchmark would use the same inverse-probability-weighted observations, weighted further by the comparator’s selection probabilities. Such a result still evaluates policies along the actual history; it does not compare with histories those policies would themselves have generated. A countable collection can receive individual almost-sure guarantees, but that does not automatically give a uniform guarantee against its supremum.

These theorems have meaningful but unavoidable limits:

- They compare observed samples from the actual evolving history.
- They do not establish outcomes under always running a comparator.
- They do not recover communications permanently excluded by the safety constraint.
- They do not guarantee finite-time performance or a learning rate.
- They do not guarantee strict improvement in every environment.
- They concern the specified score, not an independently established notion of welfare.
- They protect only the judgments and authority constraints actually represented.

Strict improvement cannot be unconditional: the reference might already be best, or all plans might have identical outcomes. The useful additional corollary is conditional:

> Whenever an admissible comparator’s relevant sampled benchmark exceeds the reference benchmark by more than the theorem’s error allowance, the adviser’s achieved score is correspondingly bounded above the reference benchmark.

For a nonvacuous witness, use a fixed safe menu with one act scoring \(1\), the reference scoring \(0\), and correct resolving records. The vanishing-exploration theorem then forces the adviser’s average score to tend to \(1\). This is an example demonstrating improvement, not a behavioral assumption imposed on every principal.

Finally, I would retain your distinction between this project and a completed corrigibility theorem. Neither loss protection nor the usefulness inequality alone proves respect for reserved authority, preservation of information and control, or legitimacy of approval. Those require explicit constraints and a bridge from the represented judgments to the authority model. Likewise, a finite penalty in \(V-\lambda N\) does not automatically implement strict lexicographic priority.

The strongest defensible claim at this stage is: the framework has a correct conditional sampled-usefulness theorem; its present rule permits permanent abstention; and a feasible replacement can remove that obstruction while preserving the safety restriction. The remaining mathematical work is well identified: prove the efficient weighted called-off lemma, make outcome-independent sampling a construction invariant, and formalize the resulting comparison.