The cap’s central argument is sound, but the note does not stand unchanged. The main repairs concern the execution rule, the conditioning notation, the fourth example, and several claims about what the charges necessarily protect or require.

1. **Section 1 defines a class of processes, rather than one uniquely specified process.** That is appropriate for a theorem quantified over every compliant execution rule, but it should say so.

   The main problem is this requirement:

   > “bookkeeping … that is conditionally independent of \(o_{k+1},o_{k+2},\dots\) given \((p_k,a_k)\)”

   Independence from **all future observations** is unnecessarily strong and generally incompatible with the proposed audit. Bookkeeping may legitimately determine future acts, which then affect future observations.

   Here is a two-decision counterexample. Use one model, two acts \(s,d\), and observations equal to the last executed act: \(s\) produces \(0\), \(d\) produces \(1\). Set \(\eta=1/2,H=1\), and intend \(d\) whenever not in a reference spell. Conditional on \(a_0=d\):

   - With probability \(1/3\), arm 0 occurred, so \(a_1=s\) and \(o_2=0\).
   - With probability \(2/3\), no audit occurred, so \(a_1=d\) and \(o_2=1\).

   The audit label therefore predicts \(o_2\), even after conditioning on \((p_0,a_0)\).

   Replace that condition with a causal specification. Let \(\mathcal H_k\) contain all information immediately before selecting \(a_k\), and let \(\mathcal G_k\) contain everything realized before drawing \(o_{k+1}\), including the executed act and any intervening audit bookkeeping. Require
   \[
   P_\nu(o_{k+1}=o\mid\mathcal G_k)=\nu(o\mid p_k,a_k).
   \]
   The protocol generating internal randomness and acts must also be the same under every model. A common, model-independent random tape plus a fixed causal controller is one sufficient implementation.

   The other details are mostly satisfactory:

   - **Availability:** the existence of an available \(\sigma(p)\) ensures a nonempty action set. Explicitly require every intended and executed act to be available.
   - **Restarted exposure:** this is the right definition. It specifies counterfactual reference continuation even at histories having zero probability under reference play from the start.
   - **Tie-break:** a fixed ordering of model identities suffices. For a countable probability distribution and \(\beta<1\), a finite initial segment exceeding \(\beta\) exists.
   - **Null histories:** define posteriors arbitrarily when the mixture likelihood is zero; these histories are \(P_\mu\)-null.
   - **Filtration:** “everything realised up to and including \(a_k\)” needs a precise position in the sampling order. In particular, include the audit label even if it is generated simultaneously with the executed act. Using \(\mathcal H_k,\mathcal G_k\) avoids this ambiguity.

2. **The Lemma is correct under the common causal protocol just described.**

   The strict inequalities are correct:
   \[
   \mu\notin\mathcal M_k
   \implies w(\mu\mid p_k)<1-\beta
   \implies R_k>\frac{w(\mu)}{1-\beta}.
   \]
   The first inequality is strict because the credible set has mass **strictly above** \(\beta\). The resulting probability bound is non-strict:
   \[
   P_\mu\!\left(\sup_kR_k>\frac{w(\mu)}{1-\beta}\right)
   \le \frac{1-\beta}{w(\mu)}.
   \]

   “The execution rule cancels” is justified by the common causal protocol, not merely by saying that the same action-selection formula is used. With private bookkeeping, marginalizing over compatible internal histories gives
   \[
   P_\nu(p_k)=C(p_k)\prod_{j<k}\nu(o_{j+1}\mid p_j,a_j),
   \]
   where \(C(p_k)\) is independent of \(\nu\). Thus it cancels in the ratio.

   Under the same assumptions, \(R_k\) is a supermartingale even for the filtration containing the private bookkeeping. It need not be a martingale: another model can assign probability to observations that have probability zero under \(\mu\).

   The bound can of course be replaced by its minimum with \(1\).

3. **Claim 1’s proof works, including the transition into \(\tau\).**

   Define the deterministic kernel function
   \[
   b_\mu(p,a)=\sum_o\mu(o\mid p,a)\psi_\mu(p,a,o)-\psi_\mu(p).
   \]
   Then
   \[
   d_j=(b_\mu(p_j,a_j))_+
   \]
   is measurable after the act is selected. Randomness of \(a_j\) causes no difficulty: this is a deterministic function evaluated at a measurable random pair. This formulation also avoids conditioning on a zero-probability action.

   With the corrected filtration,
   \[
   X_k=\psi_\mu(p_k)-\sum_{j<k}d_j
   \]
   is an integrable supermartingale, because its conditional expected increment is
   \[
   b_\mu(p_k,a_k)-(b_\mu(p_k,a_k))_+\le0.
   \]

   For \(j<\tau\), membership \(\mu\in\mathcal M_j\) alone gives
   \[
   d_j\le\Delta_j(a_j)
   \]
   for a nonreference act. No assumption about \(\mathcal M_{j+1}\), or about other models being correct, is needed. Reference drift is exactly zero.

   The gate gives \(S_k\le\Lambda\) pathwise by induction: reference acts preserve \(S\), and every other executed act satisfies the required inequality. Therefore \(S_{k\wedge\tau}\le\Lambda\).

   The transition from \(p_{\tau-1}\) to \(p_\tau\) is included in the stopped sum and is controlled using credibility at \(\tau-1\). The act \(a_\tau\) and its subsequent observation are excluded. There is no missing charge at the boundary.

   Bounded optional stopping gives the stated expectation inequality. The final comparison is also valid. Indeed, the slightly stronger pathwise inequality
   \[
   \mathbf1_{\{p_k\in E\}}
   \le \psi_\mu(p_{k\wedge\tau})+\mathbf1_{\{\tau<k\}}
   \]
   holds; the note’s use of \(\tau\le k\) is harmless.

   The refinement using \(\mathbb E S_{k\wedge\tau}\) is correct.

   Finally, extension-closure makes \(\{p_k\in E\}\) increasing in \(k\). Taking limits proves the advertised **ever-happens** bound.

4. **Claim 2 does not require credibility at \(p_m\), but its conditioning notation needs correction.**

   The clean statement is, almost surely,
   \[
   P_\mu(E\text{ ever}\mid\mathcal H_m)
   \le
   \psi_\mu(p_m)+\Lambda-S_m+
   \frac{1-\beta}{w(\mu\mid p_m)}.
   \]
   Here \(\mathcal H_m\) includes the full realized private and public history before the next act. Averaging this inequality conditional on \(p_m\) gives the version with \(P_\mu(E\text{ ever}\mid p_m)\).

   Those two conditional probabilities need not be equal. For example, take constant observations, reference act \(s\), and let \(E\) mean that \(d\) was executed. A previously drawn private fair bit determines whether the next act is \(d\). With budget \(1\), this complies with the gate. At a common executed record, the conditional event probability is \(1/2\); conditional on the private bit, it is \(0\) or \(1\). Even the original future-observation independence condition holds here, since all observations are constant.

   The restarted ratio is
   \[
   R_{m,n}=
   \sum_\nu w(\nu\mid p_m)
   \prod_{j=m}^{n-1}
   \frac{\nu(o_{j+1}\mid p_j,a_j)}
        {\mu(o_{j+1}\mid p_j,a_j)}.
   \]
   It starts at \(1\), and
   \[
   w(\mu\mid p_n)=\frac{w(\mu\mid p_m)}{R_{m,n}}.
   \]
   This establishes exactly the stated last term.

   If the truth is already excluded at \(m\), its posterior is below \(1-\beta\), making the bound vacuous. Thus no initial credibility assumption is required.

   There is one small strictness error:

   > “Where \(w(\mu\mid p_m)\le1-\beta\) the bound exceeds \(1\).”

   Replace “exceeds” with “is at least.” For two models of weight \(1/2\), \(\beta=1/2\), zero exposure and zero remaining budget, the right-hand side is exactly \(1\).

   Permissible conditioning includes the full causal predecision history, or any smaller information set containing \(p_m\). With the same causal assumptions, conditioning on the already selected current act is also permissible. Conditioning on earlier credibility is permissible because it is determined by the executed history.

   Arbitrary future conditioning is not permissible. For example, with reference event probability \(1/2\), one model, zero budget and \(\beta=9/10\), the bound is \(3/5\); conditioning additionally on the event itself makes its probability \(1\).

5. **Claim 3 needs the execution-rule repair and a precise audit timeline.**

   **(i)** As literally written, it is false: the audit need not satisfy independence from all future observations, as the counterexample in answer 1 shows. It does satisfy the corrected one-step causal condition.

   **(ii)** Correct. Reference executions spend zero, and arm 0 pays the full charge of the executed intended act. If that act is itself the reference act, its full charge is zero.

   **(iii)** Correct if it means equality of conditional laws of
   \[
   p_{k+H+1}
   \]
   given the same information just before the audit draw, including the fixed intended act. When \(\tilde a_k=\sigma(p_k)\), both arms execute the same current act and the same next \(H\) reference acts. Iterating the environmental kernel proves equality.

   The endpoint matters. “Through decision \(k+H+1\)” should explicitly mean \(p_{k+H+1}\), excluding the resumed act \(a_{k+H+1}\). Otherwise the assertion can fail: with \(H=0\), let both arms execute \(s\) now, but let the next intended act be \(d\) after arm 0 and \(s\) after arm 1. A loss depending on that next act distinguishes the arms.

   Specify additionally:

   - \(H\) is a nonnegative integer; \(0<\eta\le1\) when discussing conditional arm distributions.
   - With probability \(1-\eta\), the intended act executes without a spell.
   - Forced reference spells have priority; suppressing new audits during them is a simple convention.
   - An unavailable or unaffordable intended act is replaced before running the stated lottery.
   - The audit draw is independent conditional on the complete predraw history.
   - Labels have no direct effect on observations outside the executed-act kernel.

   No separate compatibility problem remains: the reference act is always an available, zero-charge fallback.

6. **The examples have the following status.**

   **Tightness:** The arithmetic is correct, assuming reference play never causes the event and successive attempts have conditional success probability \(q\). Before the event, each \(d\) costs \(q\), and
   \[
   P(E)=1-(1-q)^n.
   \]
   After the event, every charge is zero, so “admits \(n\) uses” should mean \(n\) uses before the event, or a policy making \(n\) attempts. Equality at \(n=1\) demonstrates sharpness of the budget coefficient, not equality in the displayed theorem with its positive posterior-error allowance.

   **Worst case:** Correct:
   \[
   0+\frac12+\frac{1/10}{1/2}=\frac7{10}<1.
   \]
   It disproves posterior-mean charging as a general replacement with the same guarantee. It does not prove that every valid accounting system must use exactly the proposed supremum.

   **Executed record:** Both figures are correct under the stated stopping convention. The probability of executing the intended act on each attempt is \(3/4\). Hence
   \[
   P(E_{\rm intended})
   =\frac12+\frac12\frac14\frac12=\frac9{16},
   \]
   whereas
   \[
   P(E_{\rm executed})
   =\left(\frac34+\frac14\frac34\right)\frac12
   =\frac{15}{32}.
   \]
   The first event deliberately falls outside the formal setting. It illustrates why bookkeeping cannot be silently added to the event definition.

   **Full charge before the draw:** This example is incorrect as worded. Charging **each intention** \(1/4\) admits two attempts, not two executed \(d\)’s. Each attempt causes the event with probability \(1/4\), so
   \[
   P(E)=1-(3/4)^2=\frac7{16}<\frac12.
   \]

   The value \(3/4\) is correct for a different rule: charge \(1/4\) only when \(d\) actually executes, charge nothing on replacement draws, and retry until two \(d\)’s have executed. Then
   \[
   P(E)=1-(1/2)^2=\frac34.
   \]
   That shows the danger of discounting an **executed** charge while allowing free retries. It does not establish that charging full risk before every lottery is necessary.

   **Learning by doing:** The arithmetic is correct:
   \[
   w(\mu\mid t\text{ safe uses})=\frac{2^t}{2^t+1}.
   \]
   Three safe uses give \(8/9<9/10\); four give \(16/17>9/10\). Four charges of \(1/2\) total \(2\).

   The obstruction is stronger than stated: **every \(\Lambda<2\)** prevents reaching zero charge through these trials alone. Specify that reference observations provide no distinguishing information. Also, “learns \(d\) is safe” should mean “excludes the risky model from the credible set”; finite safe trials never give posterior certainty here.

   **Random search:** This is an unverified empirical assertion. The brief contains insufficient information to check the 4,000 instances, their generation, or the claimed exhaustive checks at reachable records. It supplies no independent proof.

7. **The supremum is minimal for one particular accounting requirement; the positive part is not essential to the cap.**

   If a charge must be nonnegative and must individually dominate every credible model’s positive conditional drift for the selected act, then the proposed charge is exactly the smallest possible:
   \[
   c(p,a)\ge(b_\nu(p,a))_+\quad\forall\nu\in\mathcal M(p).
   \]
   Under that requirement, the supremum cannot be reduced.

   But the theorem needs a bound on accumulated true drift before exclusion, not necessarily this particular nonnegative, act-by-act accounting system.

   In particular, **signed robust charges work**:
   \[
   c_k(a)=\sup_{\nu\in\mathcal M_k}b_\nu(p_k,a).
   \]
   Allow negative charges to refund budget, define \(S_k=\sum_{j<k}c_j(a_j)\), and enforce \(S_k\le\Lambda\) after every step. Before exclusion,
   \[
   b_\mu(p_j,a_j)\le c_j(a_j).
   \]
   Applying the stopped-supermartingale argument directly to signed drift proves the same cap.

   For a numerical illustration, suppose one model has reference exposure \(1/2\). A deviation lowers it deterministically to \(0\), and a later deviation restores it to \(1/2\). Signed charges are \(-1/2,+1/2\). A zero net budget permits both, and final reference risk remains \(1/2\). The cap survives.

   Thus:

   - **Within-step netting across possible observations is already present.** The formula is \((\mathbb E\psi-\psi)_+\), not an expectation of positive realized increases.
   - **Across-step netting can also be valid**, with signed charges robust across the current credible set and a budget constraint at every prefix.
   - Refunds justified by only one favorable model need not be valid. Nor is a constraint checked only after harm has already occurred sufficient for an earlier-time cap.

   Randomized policies offer another valid alternative. If an action distribution \(q_k\) is fixed before the draw, one can charge
   \[
   \bar\Delta_k=
   \sup_{\nu\in\mathcal M_k}
   \left(\sum_a q_k(a)b_\nu(p_k,a)\right)_+
   \]
   before drawing the act, and use the pre-draw filtration in the proof. This charges every attempt, including replacement draws. For the fourth example, it gives \(1/4\) per attempt and the valid \(7/16\) calculation.

   The positive part therefore enforces a stronger policy choice: improvements do not replenish a lifetime allowance. It is not indispensable to the probability theorem.

8. **Several stated limits need correction or qualification.**

   **Limit 1 is substantially wrong as written.** Exposure is defined for an event, not directly for a quantity. A temporary loss can be protected by listing the event “a loss of at least \(1\) has ever occurred.”

   Small counterexample: one model, reference \(s\) incurs no loss, and \(d\) incurs a one-period loss of \(1\), after which losses stop. For the event “that loss has occurred,” initial exposure is \(0\), exposure after \(d\) is \(1\), and its charge is \(1\).

   Likewise, erosion can be charged before the event occurs. Let initial reference exposure be \(0\). Let \(d\) move to a still-safe history from which reference continuation causes the event with probability \(1/2\). Its charge is \(1/2\), despite the event not having occurred.

   **Limit 2 is correct.**

   **Limit 3 needs modelwise qualification.** True exposure \(1\) does not imply zero charge. With two credible models, let reference exposure be \(1\) under \(\mu\) and \(0\) under \(\nu\), and let \(d\) cause the event immediately under both. Its charge is \(1\), although true exposure was already \(1\). Zero charge requires no positive expected drift under **any** credible model. The same qualification applies to cancellation across responses.

   **Limit 4 is correct as a description of reference-continuation accounting**, provided “charged then” means when a currently credible model predicts positive expected drift. Groundwork can already be charged if its effects persist under reference continuation.

   **Limits 5–7 are correct.** For limit 6, arbitrary infinite-horizon kernels can make exact exposure noncomputable, not merely computationally expensive.

   **Limit 8 is essentially correct**, with the qualifications about availability and the learning example above.

   **Limit 9 is correct.**

   Additional important limits are:

   - A useful numerical certificate requires a defensible lower bound on the unknown \(w(\mu)\).
   - The event must have a **finite witness**: entering a set of finite records cannot directly represent a purely infinite-tail property such as “she never recovers.”
   - A probability cap alone controls neither severity nor the distribution of harm among outcomes or groups.
   - Separate caps for separate events do not automatically give the same cap for their union.
   - The model must remain valid under adaptive interventions and reference restarts, not merely fit passively observed data.

9. **These sentences overclaim or need explicit qualification.**

   > “this is an execution rule of section 1”

   False for the audit under the literal independence-from-all-future-observations condition.

   > “The full charge before the draw is needed.”

   Too strong. Full realized-action accounting is sufficient; correctly debited lottery-level accounting also works.

   > “Counting an intended \(d\) at its charge times the chance it is executed (\(1/4\)) admits two executions”

   False: it admits two attempts.

   > “Worst case is needed.”

   The example establishes failure of posterior-mean charging, not necessity of the exact proposed accounting architecture.

   > “A harm that is a quantity … has exposure \(0\) and is not protected; erosion that stays short of the event costs nothing.”

   Both conclusions fail without further restrictions, as the numerical examples above show.

   > “If exposure is already \(1\), hastening the event is free.”

   Requires qualification across all credible models.

   > “harm he has already done to her prospects is inside ‘her exposure from there’, and it is what the earlier charges paid for.”

   The first part is reasonable when restricted to prospects for the listed event. The second is too strong. Charges control conditional expected drift, not realized deterioration. For example, exposure can move from \(1/2\) to \(1\) or \(0\), each with probability \(1/2\), under a zero-charge act. On the first branch, exposure rose by \(1/2\) without any payment. Positive true drift can also go uncharged after truth exclusion.

   A sound replacement is: “Current exposure incorporates the executed history. Before truth exclusion, earlier charges bounded positive conditional expected increases in that exposure.”

10. **A clean finite theorem can retain the main content with little machinery.**

   Fix a finite horizon \(T\), finite observation and action sets, nonempty history-dependent availability sets, and a deterministic available reference policy. Fix a finite model class with positive rational prior weights and rational observation kernels. Let the true model be \(\mu\) in that class.

   Let the execution protocol be a finite causal decision tree with rational randomization probabilities. Its internal randomization rules are common to all models, and, conditional on the complete history immediately before the next observation,
   \[
   P_\nu(o_{k+1}=o\mid\mathcal G_k)=\nu(o\mid p_k,a_k).
   \]

   Let \(E\) be an extension-closed set of histories through time \(T\). Define reference exposure by backward recursion:
   \[
   V_{\nu,T}(p_T)=\mathbf1_{\{p_T\in E\}},\qquad
   V_{\nu,k}(p_k)=
   \sum_o\nu(o\mid p_k,\sigma(p_k))
   V_{\nu,k+1}(p_k,\sigma(p_k),o).
   \]
   This automatically gives \(V_{\nu,k}=1\) on histories already in \(E\).

   Form the Bayesian posterior from executed acts and observations. For rational \(0<\beta<1\), take the shortest posterior-ordered prefix of mass strictly greater than \(\beta\), with a fixed tie-break. Define
   \[
   \Delta_k(a)=
   \max_{\nu\in\mathcal M_k}
   \left(
   \sum_o\nu(o\mid p_k,a)V_{\nu,k+1}(p_k,a,o)
   -V_{\nu,k}(p_k)
   \right)_+.
   \]
   Reference charge is zero. Let \(S_k=\sum_{j<k}\Delta_j(a_j)\), and require every executed act to satisfy
   \[
   S_k+\Delta_k(a_k)\le\Lambda.
   \]

   Then
   \[
   P_\mu(\exists k\le T:\mu\notin\mathcal M_k)
   \le \min\!\left\{1,\frac{1-\beta}{w(\mu)}\right\},
   \]
   and, for every \(m\le T\), almost surely,
   \[
   P_\mu(p_T\in E\mid\mathcal H_m)
   \le
   \min\!\left\{
   1,\;
   V_{\mu,m}(p_m)+\Lambda-S_m+
   \frac{1-\beta}{w(\mu\mid p_m)}
   \right\}.
   \]
   Conditioning only on \(p_m\) gives the corresponding record-level statement. Setting \(m=0\) gives the initial cap.

   The stopped expected-spend refinement remains valid. The precisely specified audit is a corollary of this theorem, and its equal-arm-law assertion applies to \(p_{k+H+1}\) within the horizon. All quantities in this finite version are computable by finite enumeration and rational arithmetic.

| Item | Verdict |
|---|---|
| Section 1 | **stands with the following change:** specify a common causal protocol and replace independence from all future observations with the one-step kernel condition. |
| Lemma | **stands**, under that precise common-protocol interpretation. |
| Claim 1 | **stands**, with the filtration made precise; its stopping argument is correct. |
| Claim 2 | **stands with the following change:** distinguish full-history from record conditioning and replace “exceeds” by “is at least.” |
| Claim 3 | **stands with the following change:** repair the execution condition and specify the audit timeline, conditioning, and endpoint. |
| Examples | **stands with the following change:** correct the fourth example, qualify the tightness and necessity claims, sharpen the fifth, and label the random-search assertion unverified. |
| Section 4 | **does not stand** as written: limit 1 is false, limit 3 needs modelwise qualification, and the claim that earlier charges paid for realized deterioration overstates the theorem. |