1. **Section 1 gives a workable controlled process, but needs several conventions made explicit.**

   Take \(H\) to be a finite nonnegative integer, fix the initial history \(h_0\), and specify that every decision outside a forced spell is eligible—or supply another eligibility rule. Specify the recorded label at ineligible decisions. Define the process on an infinite record; a finite observed record simply leaves some outcomes unresolved.

   Availability and \(\sigma\) must be defined at every history reachable under an audit or a contemplated intervention. The assertion that \(\sigma\) is always available must cover those histories.

   With those conventions, \(P^\pi_\nu\) and its mixture exist. The usual posterior is
   \[
   w(\nu\mid h_k)\propto w(\nu)
   \prod_{j<k}\nu(o_{j+1}\mid h_j,a_j).
   \]
   The common policy and audit probabilities cancel. A policy using this posterior is still a fixed function of history, common to all models.

   Two conditional-expectation notations need correction:

   - \(P^\sigma_\nu(\,\cdot\mid h)\) must mean **restart the reference policy from \(h\)**. It cannot generally mean ordinary conditioning under the original reference-policy law. If \(\sigma\) always intends \(s\), a history recording an intention \(d\ne s\) has probability zero under that law.
   - The prices for alternative intentions in section 3 must be defined by **intervening to intend \(a\)**, followed by the stated audit continuation. If \(\pi(h)=s\), conditioning on \(\tilde a=d\) is conditioning on a zero-probability event. This matters because maximisation requires prices for unchosen acts.

   Finally, the observation kernel alone does not specify a distribution over the *full* next history given an executed act: that history also records the intention and label. Section 3 must specify those components when defining its drift.

2. **Claim U is correct, subject to those process conventions and a definition of \(f_k\) on impossible cells.**

   Each proof step stands:

   - **Domination and posterior-dependent policies.** The path-measure inequality
     \[
     P^\pi_\xi\ge w(\mu)P^\pi_\mu
     \]
     holds. Computing \(\pi\) from the fixed mixture’s posterior does not change this. It would be different if each model supplied its own policy, but that is explicitly excluded.
   - **Merging and conditioning.** Domination gives merging of the conditional future laws along true histories. Conditioning on a cell with true conditional probability at least \(c\) preserves convergence; the stated \(1/c\) bound is valid. For the intended-act/audit-arm cells, the conditional audit probabilities are actually common to all models.
   - **Delayed resolution.** The centred residual has conditional mean zero given the decision history and is measurable by \(h_{k+H+1}\). Splitting into \(H+2\) residue classes works. \(H+1\) classes would already suffice.
   - **Predictable weights.** The weighted strong law applies to bounded martingale differences and predictable \(u_k\in[0,1]\). On a class with finite total weight, the weighted sum converges absolutely. On a class with divergent total weight, its ratio to that weight tends to zero.
   - **Forecast error.** The remaining error tends to zero and therefore has vanishing weighted average whenever total weight diverges.

   Set \(f_k\) arbitrarily where \(C\) is impossible; its multiplied contribution is zero.

   The denominator \(\sum u_k\) is correct for the stated result. It is not automatically a statement normalised by the weight of observed cells. For that interpretation, restrict attention to decisions where the cell is possible. The lower probability bound and audit balance then make observed-cell weight comparable to that restricted predictable weight.

   “Discontinuous tests allowed” is correct: predictability and boundedness, rather than continuity, drive the proof.

   Countability supplies one probability-one event on which **all specified tests** work. It is unnecessary for any one fixed test, but an unrestricted simultaneous assertion is false. For example, take fair independent binary outcomes, forecast \(1/2\), and cell arm 0 with \(\eta=1/2,H=0\). The family of *all deterministic binary weight sequences* contains, for each realised path, the sequence selecting exactly its arm-0 outcomes equal to zero. For that member, the displayed ratio is \(1/2\), not zero. Each fixed sequence is predictable; the uncountable simultaneous assertion is the problem.

   The indicator-price statement also stands, understood as
   \[
   \frac{\sum_{k<K}u_k\bigl(\mathbb E_\xi[\mathbf1_C\mid h_k,\tilde a_k]
           -\mathbf1_C(k)\bigr)}
        {\sum_{k<K}u_k}\to0.
   \]

3. **Consequence (a) stands with an eligibility qualification; (b) is false as written; the mathematical parts of (c) need qualifications.**

   For (a), the balance equation is
   \[
   \sum_{k<K}u_k\left(
   \mathbf1\{\text{arm }i\}
   -\frac{\eta}{2}\mathbf1\{\text{eligible}\}\right)
   =o\!\left(\sum_{k<K}u_k\right).
   \]
   Arm frequencies are \(\eta/2\) among eligible decisions, not among all decisions.

   For (b), A2 restricts the observation kernels. It does not restrict \(Y_k\) or the reference policy’s use of labels.

   A smallest counterexample uses one model, one observation, one act, and \(H=0\). Let
   \[
   Y_k=\mathbf1\{b_k=\text{arm }1\}.
   \]
   Then \(\tilde a_k=\sigma(h_k)\) always and A2 holds, but \(y_k=0\) and \(y^\circ_k=1\).

   Even requiring loss to depend only on physical outcomes does not fix arbitrary \(\sigma\). Take \(H=1\), acts \(s,d\), and observations determined by the executed act: \(s\) produces \(0\), \(d\) produces \(1\). Initially intend \(s=\sigma(h_0)\). At the next, forced decision, let \(\sigma\) choose \(d\) after arm 0 and \(s\) after arm 1. For \(Y_0=o_2\), the two prices are \(1\) and \(0\), despite A2.

   A sufficient repair is to require both \(\sigma\) and \(Y\) to depend only on observations and executed acts. The equality then concerns that observable/executed projection; full histories necessarily retain different labels.

   A2 does exclude a **direct** response to labels, holding observations and executed acts fixed. It also excludes direct responses to recorded intentions. A forced spell being visible through its executed acts is entirely compatible with A2.

   For (c):

   - Calibration of the forecast for the occurring cell follows by decomposing over the finitely many cells.
   - The two-arm identity follows on eligible decisions. Either require \(u_k=0\) at ineligible decisions or insert the eligibility indicator on its right-hand side. Arm-conditioned prices at ineligible decisions otherwise lack their stated meaning.
   - Without the repair to (b), that identity measures differences between the full audit continuations, which may include label-dependent reference behaviour or losses.
   - The realised-pay claim cannot be independently checked from this page. “As before” leaves the definitions of pay, \(\widehat W,\widehat V\), and their relationship to realised loss unspecified. U can replace a calibration premise in that earlier argument; it does not supply the missing algebra.

4. **U makes the earlier calibration hypothesis redundant within this Bayesian process, for the specified countable family of predictable tests.**

   That is a valid implication, but it narrows the setting substantially. Directly assuming calibration can cover non-Bayesian forecasts and misspecified model classes, provided the required calibration actually holds. It need not require the true process to have positive prior mass in a countable class.

   For example, constant \(1/2\) forecasts for independent fair binary outcomes satisfy the relevant martingale calibration properties even if the adviser’s declared model class contains only a Bernoulli-\(1/4\) model. Such forecasts satisfy neither the stated grain-of-truth assumption nor A3 relative to that class.

   Calibration is also weaker than merging: calibration can hold for specified tests without forecasts converging to the true conditional future law. Replacing it with A1 and A3 gains a sufficient theorem, while losing that broader applicability.

5. **The truth-inclusion probability in G stands. The exposure bound does not stand on the stated full-history process.**

   If the truth is excluded from a set of posterior mass above \(\beta\), its posterior weight is below \(1-\beta\). The likelihood-ratio maximal inequality gives the stated failure probability \((1-\beta)/w(\mu)\).

   The problem is the zero-drift assertion for reference executions. Executing \(\sigma(h)\) after *intending a deviation* creates a different full history from following policy \(\sigma\). Both \(E\) and future reference behaviour may distinguish those histories.

   Here is a numerical counterexample, even after supplying the natural intervention interpretation of the charge.

   Take:

   - one model, which is true, with prior weight \(1\);
   - independent fair observations \(o_{k+1}\in\{0,1\}\), regardless of action;
   - acts \(s,d\), constant reference policy \(s\), \(H=0,\eta=1/2\);
   - \(\beta=0.99\) and budget \(\Lambda=1/2\);
   - \(E\): some decision intended \(d\) and its next observation was \(1\).

   This \(E\) is closed under extension and A2 holds. At every safe history, reference exposure is zero. Intending and executing \(d\) has charge \(1/2\).

   Intend \(d\) until the first executed \(d\), then use \(s\). A replacement by arm 1 executes \(s\), spends nothing, and leaves the budget available for another attempt. Yet that replaced intention can already trigger \(E\).

   By the end of two decisions,
   \[
   P^\pi_\mu(E)
   =\frac12+
      \underbrace{\frac14}_{\text{first replacement}}
      \underbrace{\frac12}_{\text{first observation }0}
      \underbrace{\frac12}_{\text{second observation }1}
   =\frac9{16}=0.5625.
   \]
   G claims an upper bound
   \[
   0+\frac12+0.01=0.51.
   \]
   The truth is in the model set throughout.

   A sufficient repair is to require \(\sigma\) and \(E\) to depend only on observations and executed acts, and define the charge through that reduced transition. Reference exposure then has zero conditional drift whenever the executed act is the reference act. More generally, the proof needs precisely this invariance and drift property.

   There is also a separate literal error:

   > “Audited decisions and spells execute \(\sigma\) and have zero drift”

   Arm 0 executes the intended act. An arm-0 deviation must be charged. Only arm 1 and forced spells execute reference conduct.

   With these repairs, the proposed budget rule handles the probability-of-replacement issue correctly: the **full charge** must fit the remaining budget before the draw. He cannot discount it by the probability that the audit replaces his act. Spending only when a deviation executes is then sound.

6. **Section 4 is too broad under the present conditions on \(\sigma\).**

   Existence of the completed process and Claim U do not require a special reference policy beyond its being fixed, available, and non-anticipating.

   The equal-arm consequence and the zero-drift argument for G require more. They silently treat reference continuation as invariant to differences in recorded intentions and labels when the observations and executed acts agree. Section 1 allows \(\sigma\) to distinguish exactly those differences.

   The physical-outcome counterexample in answer 3 identifies the missing property of \(\sigma\) directly. After adding that invariance, the reference policy can still encode doing nothing, answering instructions, initiative, or a trusted earlier system. The resulting bounds remain specific to the listed losses, event, and horizons; U itself supplies no finite-time welfare guarantee.

7. **Several sentences overclaim.**

   > “With (A2), where \(\tilde a_k=\sigma(h_k)\) the two arms have the same law and \(y_k=y^\circ_k\) holds for the Bayes prices”

   False without restrictions on reference continuation and loss, as shown above.

   > “Audited decisions and spells execute \(\sigma\) and have zero drift”

   False for arm 0, and unjustified for replaced intentions on the full-history state space.

   > “For any \(\sigma\) meeting section 1 … the proofs do not [change].”

   False for the consequences and G without the additional invariance property.

   > “The audit costs her his help on about \(\eta(H+1)/(1+\eta H)\) of decisions”

   This counts initial arm-0 decisions as lost help, although they execute his intended act. Assuming every decision outside a spell is eligible, the fraction *forced to reference conduct* is
   \[
   \frac{\eta(H+\tfrac12)}{1+\eta H}.
   \]
   With \(H=0,\eta=1/2\), it is \(1/4\), not \(1/2\). Whether reference conduct loses any help depends on the acts involved.

   > “So in this setting the assumptions reduce to (A1), (A2), (A3), and that he maximises the priced score among acts the gate permits.”

   Accurate only as a limited statement that a separate calibration assumption can be removed. The conclusions also rely on the specified protocol, bounded finite-horizon outcomes, predictable tests with the stated simultaneous scope, gate compliance, and the additional invariance conditions needed above. Maximising a score is not needed for U.

The requested verdicts are:

- **Process of section 1: stands with the following change:** complete the eligibility, initial-history, and spell conventions; define reference restarts and alternative-action prices by intervention.
- **Claim U: stands**, with arbitrary values assigned on impossible cells and the stated countable scope.
- **Its consequences: stands with the following change:** restrict arm comparisons to eligible decisions, impose the required loss/reference invariance, and supply the missing realised-pay definitions.
- **G on this process: does not stand.** Its truth-inclusion statement survives; its exposure bound has the counterexample above.
- **Parametric claim of section 4: stands with the following change:** restrict the reference policies to those satisfying the additional invariance required by the consequences and gate proof.