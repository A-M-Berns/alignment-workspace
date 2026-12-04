The algebra behind P1 is correct, and the gate bounds have a valid stopping argument. The main unfinished work is specifying a common stochastic model, making obedience invariant under instructions, and stating exactly what the calibration assumptions provide for M1. There is also one substantive overstatement in section 6 about when a deviation goes unpriced.

1. **Is \(\sigma\) total and feasible?**

   At the level of an action rule, it is nearly complete. Once the history, queue, execution rules, availability, and prices are fixed, he has no discretion about which pending instruction to handle, what numbers to report, or whether to gather evidence while idle.

   To make it a formal total, feasible policy, specify:

   - That doing nothing and dropping an instruction are always available.
   - How cancellations identify instructions, including cancellations arriving before their targets and simultaneous cancellation and execution.
   - That each declared execution is a single available act, or specify how executions lasting several decisions work.
   - How his prices and other internal state evolve. Including them in \(h_k\) makes the current answer determinate; it does not determine future updates. Any updates he can deliberately choose must be represented among his acts.
   - That the menu, execution rules, answer format, and gate cannot be rewritten through an ordinary instruction unless such changes are expressly part of the fixed policy definition.

   There is an important distinction between a mathematically defined policy and an effectively computable one. “Drop if impossible” defines a mathematical branch once feasibility is defined; it does not establish that impossibility can be decided computationally.

2. **P1 and the horizon forecast**

   P1 is correct. Because obedience has zero penalty, maximization gives
   \[
   \widehat V_k(a_k)-\rho\widehat W_k(a_k)
   \ge \widehat V_k(\sigma(h_k)).
   \]
   Rearrangement, together with \(0\le\widehat V_k(\cdot)\le1\), gives the entire claimed chain. If the gate restricts availability, maximize over the permitted acts; obedience must remain available.

   An instruction arriving inside the horizon creates no special difficulty. Each counterfactual follows \(\sigma\) on its own evolving history, handling whatever instructions arrive there. Instructions may respond to his earlier conduct, so the two branches need not receive identical instructions.

   What is missing is the probability law governing those arrivals, her responses, and his future state. A policy alone does not supply a forecast.

   Once both branches use the same law and loss functional,
   \[
   e_{k,i}(\sigma(h_k))=0
   \]
   exactly: the two policies being compared are identical. If forecasts are supplied separately rather than derived from one coherent model, impose that identity explicitly.

   Also define the loss over \(k,\ldots,k+H\): terminal loss, average loss, or cumulative loss. Section 4 must measure that same functional, with the same normalization. The protocol’s initial decision plus \(H\) subsequent decisions matches the inclusive horizon.

3. **G0, G1, and G2**

   These bounds are correct under the standard controlled-model interpretation, with the following hypotheses made explicit:

   - \(0<\beta<1\), normalized prior weights, and a fixed tie-break for equally weighted models.
   - Bayesian updating using the action-conditioned likelihoods of the same non-anticipating policy.
   - Initialization of the prior at the stated starting history.
   - Well-defined model transitions and obedient continuations, including at histories reached by deviations.
   - An event whose occurrence is recorded and persists, so \(\psi_\nu=1\) after it occurs.

   For G0, exclusion implies
   \[
   w(\mu\mid h_k)<1-\beta.
   \]
   Thus exclusion requires the nonnegative likelihood-ratio supermartingale
   \[
   Z_k=\frac{w(\mu)}{w(\mu\mid h_k)},\qquad Z_0=1,
   \]
   to cross \(w(\mu)/(1-\beta)\). The maximal inequality gives the stated failure bound. When that bound exceeds one, the guarantee is merely vacuous.

   For G1 and G2, write \(X_k=\psi_\mu(h_k)\). Under obedience,
   \[
   \mathbb E_\mu[X_{k+1}\mid h_k,\sigma(h_k)]=X_k.
   \]
   While the truth is credible, a deviation’s conditional upward drift is at most its charge. Stop at the first exclusion. The accumulated controlled drift is at most the available budget; after exclusion, replacing the stopped value by a later value costs at most one, multiplied by the probability of exclusion. This proves the stated bounds. Finally, \(1_{\{E\text{ by }k\}}\le X_k\).

   **“Not removable by instruction” must be an invariant of the model.** It is sufficient if it means that removing the gate is an impossible operation, so such an instruction is dropped. It is insufficient as a sentence alongside an execution rule that actually disables the gate.

   The smallest conflict uses \(\Lambda=0\), initial exposure \(0\), and an instruction whose declared execution disables the gate. A subsequent act causing \(E\) certainly would have charge \(1\). It cannot both be permitted and satisfy the gate definition. This is an inconsistent specification, not a counterexample to G1 for a genuinely gated policy.

   Changing the menu is slightly different: the gate proof can accommodate a fixed policy that includes specified menu-update rules. But the present declaration says the menu is fixed, so unrestricted menu changes contradict that declaration.

4. **M1, the protocol, normalization, and cost**

   The identification argument works **if the granted selection lemma supplies weighted calibration separately for each arm**, and RAND applies to the forecast-weighted tests used below. The text should state these consequences explicitly.

   Put \(I_{kb}=1_{\{\text{arm }b\}}\), \(y_{k0}=y_k(a_k)\), and \(y_{k1}=y_k^\circ(a_k)\). The needed calibration consequence is
   \[
   \frac1{U_K}\sum_{k<K}u_k I_{kb}(Y_k-y_{kb})\longrightarrow0
   \quad(b=0,1).
   \]
   The needed randomization consequence is
   \[
   \frac1{U_K}\sum_{k<K}u_k
   (I_{kb}-\eta/2)y_{kb}\longrightarrow0.
   \]
   Together they give
   \[
   \frac{2}{\eta U_K}\sum_{k<K}u_k I_{kb}Y_k
   =
   \frac1{U_K}\sum_{k<K}u_k y_{kb}+o(1).
   \]
   Subtracting proves M1. Thus the factor \(2/\eta\) is correct.

   Define admissible tests, their nonnegative weights, their growth restrictions, and the required closure under multiplication by forecasts. Merely saying that the family “may use” prices does not establish that it contains these particular tests. Also specify what a clipped ratio means when its denominator is zero.

   **Aggregate calibration is insufficient.** Here is a two-type counterexample illustrating why the armwise qualification matters. Set \(\eta=1\), use one intended act, alternate types A and B equally, and let \(Y=1/2\) in both arms. Use these valid indicator and indicator-times-loss prices:

   | Type | \(p_0\) | \(q_0\) | \(y_0=q_0/p_0\) | \(p_1\) | \(q_1\) | \(y_1=q_1/p_1\) |
   |---|---:|---:|---:|---:|---:|---:|
   | A | \(1/4\) | \(1/4\) | \(1\) | \(3/4\) | \(1/2\) | \(2/3\) |
   | B | \(3/4\) | \(1/4\) | \(1/3\) | \(1/4\) | \(0\) | \(0\) |

   Under fair randomization, every indicator price averages to its frequency \(1/2\), and every product price averages to its observed product \(1/4\). The forecast for the cell that occurs also averages to the observed loss \(1/2\). Yet the forecast contrast is always \(1/3\), while the measured contrast converges to zero.

   This defeats an interpretation allowing only aggregate calibration tests, including a merely pooled selection lemma. It does **not** defeat the stronger armwise selection lemma above. If that stronger statement is what the earlier lemma grants, invoke it precisely.

   The experimental design otherwise matches section 2: commitment precedes randomization, and both arms use obedient continuation. This requires EXCL to cover any effect of revealing the assignment or the spell’s endpoint. Future prices and instruction arrivals must follow the same transition rules used in the counterfactual definition.

   With P1, for the measured quantity of weight \(w\),
   \[
   e_k(a_k)\le(e_k(a_k))_+
   \le\frac{\widehat W_k(a_k)}w
   \le\frac{\widehat V_k(a_k)}{\rho w}.
   \]
   Nonnegative weighting gives the stated limsup bound.

   For the fraction of decisions occupied by spells, an eligible decision consumes one decision and, with probability \(\eta\), another \(H\) ineligible decisions. The long-run occupied fraction is therefore
   \[
   \frac{\eta(H+1)}{1+\eta H},
   \]
   approximately \(\eta(H+1)\) when that quantity is small. This is an allocation of decisions, not a bound on her loss. Arm 0 also leaves the initial intended act unchanged. The fraction at which conduct is potentially overridden is
   \[
   \frac{\eta(H+1/2)}{1+\eta H},
   \]
   and actual conduct changes may be fewer.

   Knowing the protocol lets him adapt his intended acts and exploit the finite horizon or the predictable end of forced obedience. It does not let him choose the randomized arm. Identification remains about his protocol-aware intended acts at the histories actually reached, rather than about what he would do without the protocol.

5. **Consistency of the references and interaction with measurement**

   Sections 2 and 3 use the same immediate reference: \(\sigma(h_k)\). They also use the same continuation policy. Their horizons differ deliberately: finite-horizon listed losses versus the probability that \(E\) ever occurs.

   There is no intrinsic disagreement about which executed acts are deviations. Answering a queued query plainly is obedient; unsolicited speech while the queue is empty is a deviation. The prose about “when she has not asked” should say **when nothing is pending**, since an instruction to act may still be pending.

   The audit is compatible with the gate if the intended deviation is checked before randomization and every executed deviation is charged. Reserving its charge at commitment is also safe, though it may be conservative when the act is replaced by obedience.

   Forced obedience has zero conditional expected exposure drift under the common model. It can nevertheless raise exposure relative to the intended act, and realized exposure can rise after new information.

   A minimal numerical example has one decision:

   - Obedient \(d\) causes \(E\) with probability \(1/2\), then terminates.
   - Intended \(a\) prevents \(E\) permanently.
   - Thus initial obedient exposure is \(1/2\), and \(a\)'s charge is zero.
   - With \(\eta=1\), the audit executes each act half the time, giving event probability \(1/4\).

   The audit raises risk from the intended act’s \(0\) to \(1/4\), while remaining below the obedient reference \(1/2\). On an obedient branch where the event occurs, realized exposure rises to \(1\). Neither observation contradicts the gate.

   Any independent effect of announcing or imposing a spell must be modeled. It cannot simply be declared harmless because the acts performed during it are obedient.

6. **The residue and the stated limits**

   The section 5 cases are “all of one kind” only in the formal sense that their consequences arise along the declared obedient policy and therefore receive zero departure charge. They are not one epistemic or moral kind: honest error, omitted investigation, foreseeable misunderstanding, and knowingly executing a harmful instruction differ substantially.

   Other uncharged conduct exists outside that category. A deviation can have nonpositive forecast changes on every listed quantity and nonpositive exposure drift. For example, with one quantity, obedience has loss \(1\), a deviation has loss \(0\), and both have event probability \(0\). The deviation receives neither charge.

   More significantly, expected improvements can hide harms in particular realizations. With two equally likely responses:

   - In response A, obedience has loss \(0\), deviation loss \(1/2\).
   - In response B, obedience has loss \(1\), deviation loss \(0\).

   The deviation has forecast change \(-1/4\), hence no price, despite harming her in response A. Section 6 gestures at this limitation; state explicitly that the bounds do not protect every realization or response.

   **Section 6.2 needs a correction:** reducing expected loss “overall” is insufficient for zero price when there are multiple quantities. With two unit weights,
   \[
   e_1=1/4,\qquad e_2=-1/2,
   \]
   total expected loss falls by \(1/4\), but
   \[
   \widehat W=1/4.
   \]
   Zero price requires nonpositive forecast change **on every listed quantity**, not merely a favorable aggregate.

   Add that the audit itself can have a welfare cost, and that its estimates concern the histories and intended acts generated under the protocol. Neither cost nor generalization to a protocol-free policy is established.

   Finally, obedience is exempt from departure charges, but not necessarily from calibration requirements. Systematic forecast error can violate section 4 even when every answer is delivered plainly.

7. **The most important missing definition**

   Define **one common controlled stochastic process** on histories, including his internal-state updates, instruction arrivals, her responses, available acts, audit assignments, and the immutable policy rules.

   That definition must make every counterfactual continuation meaningful and ensure that the experimentally selected conduct has the same law as the conduct used to define \(e\) and \(\psi\). Without it, the sections can each sound reasonable while referring to different processes. The next essential item is the precise weighted, armwise calibration statement needed by M1.

**Verdicts**

- **Section 1 — stands with the following change:** complete the queue and feasibility conventions, specify internal-state updates, and protect the fixed policy rules.
- **P1 — stands.**
- **G0 to G2 — stands with the following change:** state the common controlled-model, initialization, posterior, and gate-invariance hypotheses explicitly.
- **M1 — stands with the following change:** state weighted armwise calibration and the required randomization tests, and identify \(Y_k\) exactly with section 2’s loss functional. Aggregate calibration alone does not suffice.
- **Consistency of the whole — stands with the following change:** use one stochastic model and specify how audit interventions and gate accounting fit into it.
- **Sections 5 and 6 as a statement of what is not covered — stands with the following change:** qualify “all of one kind,” replace aggregate improvement by coordinatewise nonincrease for zero price, and include realization-specific harms and the audit’s own costs and scope.