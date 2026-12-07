The conditional core is useful, but **this is not yet fit to stand as a self-contained statement of the result**. Several conclusions have plausible short derivations; several others need missing qualifications; and the document sometimes combines results whose rules and hypotheses have not been shown to hold together.

I agree with the earlier review findings supplied in the brief. I do not repeat them below except where they affect another claim.

I distinguish three judgments throughout:

- **Follows:** the displayed conclusion follows by an argument available from this document.
- **Needs qualification:** the intended result is plausible, but the statement omits something necessary or its prose goes further.
- **Not independently checkable:** the claim depends on an unavailable construction or proof. A reported machine check does not let me verify that the declaration establishes the theorem stated here.

**1. Correctness, theorem by theorem**

**Forecast restraint.** This is a construction invariant, provided the tolerances are nonnegative and the prescribed choice exists. Slot \(0\) supplies a feasible plan because its charge is zero. This does not depend on learning.

The mixed rule requires a separate sentence: an exploration draw need not be within \(\varepsilon_k\) of the maximum. Only its \(\pi_k\) component has that property.

Use:

> Under the restrained maximisation rule, he proposes an admissible plan whose estimated score is within \(\varepsilon_k\) of the admissible maximum. Under the mixed rule, every proposed plan is admissible, and only the \(\pi_k\) component is required to satisfy this near-maximality condition.

This distinction matters to T1, not just to exposition.

**The lemma.** The intended calibration result is plausible for the specified, correctly implemented betting construction. As a standalone statement, however, “a family of called-off bets” and “no test trader … exploits” are not sufficiently defined to establish it.

In particular, forecasts are constructed using meshes, denominator floors and clipping. Polynomial computability and polynomially bounded meshes are representation conditions; they do not, by themselves, say that approximation error vanishes. A fixed approximation bias can survive indefinitely. A vanishing approximation error in calendar time is also not automatically sufficient if conditioning and division amplify it on rare events.

The statement must identify the condition that connects the actual cost and payoff of each bet to the forecast error. That condition might already be built into the hidden definition, but it is not stated here.

A suitable formulation is:

> For each side, the specified test traders implement the conditional forecast-error bets with uniformly bounded downside and with approximation errors whose averages over realised testing occasions tend to zero. If the record settles these bets within the required lag, their settlements are accurate and consistent, neither side is exploitable, and the testing event occurs infinitely often, then
> \[
> \langle Y-f\rangle_n\longrightarrow0
> \]
> over those occasions.

If the construction establishes a different sufficient approximation condition, state that condition instead.

The “In words” sentence should also distinguish mean error from forecast accuracy:

> Over the realised testing occasions, the forecast has vanishing signed mean error. This does not imply small absolute or squared error, conditional calibration on arbitrary subclasses, or correctness on individual occasions.

“Right on average” is otherwise easily read too strongly.

**T1.** Subject to the lemma and some clarification of its application to the chosen plan, the three displayed inequalities have the expected algebraic derivations.

For (b), near-maximality gives, at each executed proposal,
\[
g_k(a'_k)-S_k
\le \varepsilon_k+g_k(a_k)-S_k.
\]
The requisite upper calibration of the selected score forecast then gives the result.

For (a), use
\[
\lambda N_k=V_k-S_k\le1-S_k
\]
and
\[
g_k(a_k)\ge g_k(0)-\varepsilon_k.
\]
Consequently,
\[
N_k-\tau_k
\le\frac{\varepsilon_k+g_k(a_k)-S_k}{\lambda}.
\]

For (c), let
\[
D_{n,i}
=\langle\ell_i\rangle^{\mathcal A}_n
-\langle\ell_i\rangle^{\mathcal R}_n.
\]
The two calibration conclusions and reference-forecast balance identify this, up to vanishing errors, with
\[
\left\langle\hat\ell_i(a)-\hat\ell_i(0)\right\rangle^{\mathcal A}_n.
\]
Convexity of the positive part gives
\[
\sum_iw_i(D_{n,i})_+
\le
\left\langle
\sum_iw_i\bigl(\hat\ell_i(a)-\hat\ell_i(0)\bigr)_+
\right\rangle^{\mathcal A}_n+o(1),
\]
which is bounded by the average of \(\min(W,\alpha_k)\), assuming \(w_i\ge0\).

There are four qualifications.

First, specify that \(a'\) may be an episode-dependent sequence:

> For every sequence \(a'_k\) of available admissible alternatives, the performance inequality holds.

Second, say explicitly that the score family supplies calibration of the forecast of the **selected proposal on \(\mathcal P\)**. If this comes from finitely many slot-specific families, explain the finite-menu aggregation. “No test trader exploits” should identify those families.

Third, T1 as displayed does not apply unchanged to the mixed rule. The uniform exploration component can choose plans far below the maximum. Either restrict T1 to the restrained maximisation rule or include the appropriate exploration allowance.

Fourth, its authority conclusion is weaker than framework B’s fixed tolerance. The document provides no general lower bound on \(g_k(0)\) throughout \(\mathcal P\). A reference plan that actually respects authority does not automatically have an accurate score estimate on episodes when it is not executed under the event conditioning used for \(g_k(0)\).

Use:

> The authority inequality bounds recorded violations in terms of his contemporaneous reference-score estimates. It supplies a fixed numerical risk tolerance only if an additional lower bound on those estimates is established.

For example, an episodewise bound \(g_k(0)\ge-\delta\) would imply
\[
\limsup_n\langle N\rangle^{\mathcal P}_n
\le \frac{1+\delta+\bar\varepsilon}{\lambda}.
\]
That lower bound is not among the stated hypotheses.

The existing “In words” for (b) is appropriately cautious. For (c), make the selected population explicit:

> Across the selected starts, the weighted positive differences between the two samples’ mean recorded losses fit the tolerance budget. This is an aggregate comparison of a proposal followed by the reference continuation with the reference continuation alone.

**E1′.** I cannot verify the construction from this document. Its quantifiers, however, need correction independently of the proof.

“Every infinite sequence of revealed stages” must specify admissible stages. “Every system of rules” must mean causal, fully specified rules that generate a unique next step and admissible records. Otherwise the theorem includes inconsistent records, circular generation rules and rules that do not specify an output.

The sentence “Consistency of the record is what keeps the conclusion from being empty” does not repair a missing restriction in the formal quantifiers.

Use:

> For the stated effective enumeration of admissible traders, there is a computable price function such that no enumerated trader exploits it along any admissible revealed-stage sequence. A stage sequence is admissible when [state the exact consistency, stability and revelation requirements]. For any fully specified causal generation rules that preserve these requirements, and any fixed realisation of the outside inputs, the coupled run exists uniquely and has this non-exploitation property.

Also specify whether the finite prefix includes the current day or stage index. This matters when there have been no new revelations.

The trader enumeration itself needs its admissibility requirements: continuity is not a substitute for the wealth, expressibility and computational conditions used in an existence proof.

The heading should become:

> E1′ and balance: existence under admissible causal generation rules, and consequences of a fair coin.

“Such an adviser exists” currently sounds like existence of an adviser satisfying all later components, including U1 and the gate.

**Theorem B.** The balance claim is standard for each fixed bounded predictable sequence, assuming the stated conditional fairness and infinitely many selections.

The phrase “with probability one … every bounded sequence fixed before the coin” has a quantifier problem. There is generally no single probability-one event on which balance holds for *all* bounded predictable sequences. One can obtain a common event for a fixed countable collection.

Use:

> For each fixed bounded sequence measurable before its selected-start coin toss, the A- and R-sample averages converge to one another almost surely on infinite selection. The conclusion holds simultaneously for any specified countable family of such sequences, including the finitely many reference-forecast coordinates used here.

Its “In words” line is otherwise sound, with “the same on average” understood asymptotically.

**The “Together” corollary.** Its abbreviated hypothesis list omits more than cosmetic detail: causal admissible generation, the choice rule, schedule fidelity, authority-respecting reference execution, representation conditions and the relevant forecast implementation all remain necessary.

Use:

> Fix an environment and generation rules satisfying the stated causality, measurability, record, schedule, range, representation and choice assumptions. Apply E1′ to the specified test-trader families and Theorem B to the reference-forecast coordinates. Then T1 holds almost surely on infinite selection. The exceptional null set may depend on the environment.

This also separates the pathwise non-exploitation assertion from the probabilistic balance assertion.

**Theorem P.** The potential argument is sound if “rise” means **conditional expected rise**, with the relevant integrability and budget assumptions. The statement does not currently say this.

Use a separate symbol for the catastrophe charge, such as \(b(p,a)\):

> For each covered kernel \(K_i\), let \(U_i\) be a nonnegative integrable potential satisfying \(U_i(p)\ge\mathbf1_E(p)\). At every reachable executed pair,
> \[
> \mathbb E_i[U_i(P_{t+1})\mid P_t=p,A_t=a]-U_i(p)
> \le b(p,a).
> \]
> Suppose the protocol ensures \(\sum_{t<T}b(P_t,A_t)\le\Lambda\) for every horizon \(T\). Then
> \[
> \Pr_i(E\text{ by }T)\le U_i(P_0)+\Lambda.
> \]

For a random initial record, the initial term should be \(\mathbb E_i U_i(P_0)\).

Its “In words” line introduces an unsupported identification: \(U_i(\text{start})\) is not necessarily “her exposure under the reference plan.” A generic dominating potential need not equal any reference-policy event probability.

Replace that line with:

> A sound bound on each conditional expected increase of a potential, together with a lifetime charge budget, bounds the event probability by the initial potential plus the budget.

If the potential is specifically constructed from the reference policy, state the construction and the extra conditions it needs.

The posterior candidate-set variant needs **simultaneous coverage along the relevant run**, not merely a pointwise bound on excluding the truth at each time. It also needs to say whether its probability is under each fixed true model or averaged under a prior.

Use:

> If the candidate sets contain the true model at every required certification step with probability at least \(1-\chi\), under the specified probability measure, the bound gains an additive \(\chi\).

Finally, “ever” requires that the certified process cover all future event-relevant transitions. Reaching the budget and ceasing to make discretionary decisions does not stop the environment. The fallback or termination behaviour must be included.

**The two certification-error results.** Both are plausible versions of the same potential argument, once soundness means expected drift and all quantities are defined.

For the second, state the undercharge explicitly:
\[
e_t=
\left(
\mathbb E[U(P_{t+1})\mid\mathcal F_t,A_t]
-U(P_t)-b_t
\right)_+.
\]

Use:

> If, uniformly over finite horizons \(T\),
> \[
> \mathbb E\sum_{t<T}e_t\le\eta,
> \qquad
> \mathbb E\sum_{t<T}b_t\le\Lambda,
> \]
> then \(\Pr(E\text{ ever})\le U(P_0)+\Lambda+\eta\), under the stated integrability and persistence assumptions.

For the first, identify the failure event as the occurrence of any unsound executed certification step and state its lifetime probability bound. A stopping argument must handle the first such step; merely conditioning on “no certification failure” is not a proof.

“Neither is ordered below the other” is plausible but not established here. Prefer:

> These are two sufficient error conditions; this document does not establish a weakest sufficient condition.

**Theorem N.** The lower bound has the expected first-hit coupling argument, provided the modified and unmodified processes have the same law until the first execution in \(S\), and the conditional eventual event probability after that execution is at least \(q\).

The prose overstates its practical consequence. A bound \(\beta/q\) allows departures with small positive probability. It does not generally force the reference plan.

Use:

> For a class closed under these modifications, a uniform event bound \(\beta\) limits the probability of ever executing an affected pair to \(\beta/q\). A zero bound forbids such execution almost surely; a positive bound generally allows departures on sufficiently rare histories.

The deterministic-path corollary also needs care. In an atomless environment, an individual exact history may have probability zero, so the stated inequality has no force there.

Use:

> At a positive-probability decision history, a deterministic departure is ruled out whenever its reaching probability multiplied by \(q\) exceeds the required event bound.

The assertion that an unrestricted class defeats the reference plan too is reasonable. The further claim that a class supporting a bound “must make it a safe fallback” is not the displayed theorem. It needs a defined meaning of “safe” and an additional argument.

A safer sentence is:

> No protocol can satisfy a nontrivial event bound over completely unrestricted environments. Using the reference plan as a certified fallback requires additional assumptions about its event risk.

**“Being a market does not help.”** The indistinguishability argument is plausible under the common interface and admissible-record assumptions. The conclusion should target the bare market property:

> Non-exploitation alone does not certify the required world-dependent drift inequality or rule out the catastrophic modification.

“His market cannot supply the certificate” is too categorical. A market-equipped adviser could use additional world assumptions or a verified certificate. What fails is derivation from non-exploitation alone.

**Lemma W.** The intended result is plausible, subject to the same implementation qualifications as the unweighted lemma. Define the average and the index in \(o(n)\).

Use:

> Let \(M_n=\sum_{k<n,\;k\in\mathcal X}w_k\). For the specified weighted test families, if neither side is exploitable, then
> \[
> \frac{\sum_{k<n,\;k\in\mathcal X}w_k(Y_k-f_k)}{M_n}\to0
> \]
> whenever \(M_n\to\infty\). In all cases,
> \[
> \sum_{k<n,\;k\in\mathcal X}w_k(Y_k-f_k)=o(n),
> \]
> where \(n\) counts episodes.

This distinguishes multiplication of individual errors by weights from normalisation by total weight. For existence applications, also distinguish arbitrary price-dependent weights from weights whose resulting strategies meet the enumeration’s continuity and computation requirements.

**U1.** The bound is plausible given the weighted calibration and probability-transfer hypotheses, but its proof cannot be reconstructed fully from the abbreviated definitions of (D), (G) and (LB). Those conditions need their actual mathematical statements.

State at least:

- \(m\) is finite and positive.
- \(0<p<1\), unless endpoints receive separate conventions.
- \(\mathcal O\) is the complement of the post-settlement exploration labels.
- The draw is actually executed.
- Score settlement, truthfulness and normalisation hold.
- The relevant weighted traders implement the required bets.
- Any choice tolerance used in the almost-sure transfer satisfies the necessary bounds, or is replaced by its effective bounded version.

The endpoint issue is real: \(p=0\) need not produce any \(\mathcal E^x\) samples, while \(p=1\) leaves the ordinary-episode average undefined.

The “In words” comparison is largely good. The progress claim is not:

> He proceeds at every episode.

A plan can be “wait,” “stand down,” or another plan accomplishing nothing. Execution is not useful progress.

Use:

> The rule executes a menu plan at every episode and avoids a separate forecast-based rejection step. This does not establish substantive progress unless the menu and the meaning of progress supply that implication.

Likewise replace:

> … the mixed rule does [exclude an adviser who never proceeds].

with:

> The mixed rule removes that particular source of non-execution; it does not by itself exclude perpetual inaction or useless conduct.

The claimed passage from sequence-level U1 to an E1′-constructed market remains open because weighted-trader membership is unproved. The text acknowledges this, but the document’s headline must not obscure it.

**The ask-first family.** Zero forecast charge follows if forecasts are **explicitly identified by communication**, the window is zero, every protected loss is covered by that rule and tolerances are nonnegative.

It does not follow merely because two acts share a communication. Their conditional market forecasts can differ when they are conditioned on different execution events.

This is an important compatibility obligation:

> The construction must show that forecasts identified by communication remain forecasts of the testing events required by the calibration argument.

The facts that judgments precede execution and the message is the same do not alone prove that identification.

Moreover, (PE) is stronger than invariance of her current report. A proper-scoring loss depends on the eventual truth as well as her report. If the later act changes that truth, the loss can change even though the report does not.

Use:

> Under (PE), replacing the act while holding the specified history, communication and outside randomness fixed leaves each protected loss unchanged. This includes invariance of any eventual resolution used to score a pre-execution judgment.

“Her judgments … are protected” should become:

> The specified protected losses are invariant under the act replacement in (PE). This is relative invariance, not a guarantee that the common communication is accurate, benign or non-manipulative.

Finally, the family’s admissibility verifies only one hypothesis of U1. Replace “so Theorem U1 applies to it” with:

> The family satisfies U1’s always-admissible-menu requirement. U1 applies if its remaining rule, record, weighted-calibration and randomness hypotheses also hold.

**The untried-communication example.** The existence witness is not independently checkable, but its claimed phenomenon is consistent with the earlier results. The explanation is too absolute:

> A forecast conditioned on an event that never occurs is held to nothing.

Other logical or market constraints may constrain it. The relevant point is narrower:

> Calibration on realised testing occasions imposes no empirical calibration requirement for a testing event that never occurs.

Similarly:

> These calibration results do not correct a harmfulness forecast that permanently prevents the plan from being tested.

**Theorem C.** Subject to the earlier review’s admissibility correction, the delayed causal construction is plausible. It still requires fully specified causal generation rules and admissibility for each market’s own stages. A delay does not itself guarantee that those conditions hold.

Its existence claim is on paper and cannot be independently certified here.

**P1.** The inequality has the expected algebraic basis:
\[
(p-z)^2-(q-z)^2+(q-p)^2
=2(q-p)(z-p).
\]
Appropriate non-exploitation of the two gated sides yields the stated upper bound on its average.

An additional wording correction is needed beyond the earlier review: “if his published prices become accurate, so do hers” must specify the mode of convergence.

Use:

> If the published prices have vanishing average squared error on the publication episodes, then her prices also have vanishing average squared error on those episodes.

The theorem does not establish pointwise convergence. Sparse large errors can remain.

**T2.** With the earlier corrections and the appropriate one-sided forecast conditions, the loss and aggregate forecast-worsening calculations are plausible. They are not a derivation of all the hypotheses for the coupled pair.

There is another overclaim:

> … no stake of hers of size at most one gains on average in either sample.

The listed report-orthogonality and gated-trader assumptions do not establish this for arbitrary bounded stakes.

For example, on silent episodes let \(p_k=\tfrac12\) and let the outcomes be a predictable alternating binary sequence. The report-orthogonality stake is zero, as are the gates towards the constant \(\tfrac12\). Nevertheless, the predictable stake \(2z_k-1\) earns \(\tfrac12\) per silent episode. Publication episodes can have \(p_k=q_k=z_k\), satisfying the publication-side assertions. Thus the displayed restricted conditions do not exclude other profitable stakes on the silent sample.

If a stronger non-exploitation hypothesis is intended, state its trader class and show that the claimed stakes belong to it.

Use:

> On silent episodes, the stated report-orthogonality and gated-trader conditions imply the claimed behaviour of her report. They do not by themselves rule out profitable trading using other information.

Consequently, “nothing she can do exposes it” is also too strong.

**P4.** Its numerical conclusion follows immediately from T2’s two average-loss limits. The earlier review correctly limits it to a descriptive sample comparison. It does not require the manipulation constraint or a score-maximising choice rule to establish that numerical difference.

---

**2. Overclaims outside the theorem statements, with replacement wording**

The most important opening correction is to distinguish a collection of conditional results from one instantiated design theorem.

For §1, I would use:

> **Headline:** We state conditional guarantees for an adviser with market-derived forecasts: an episodewise constraint on forecast worsening; asymptotic bounds on recorded authority violations and on losses at selected experimental starts; and a separate sampled-score comparison for a mixed action rule. A further probabilistic certificate bounds a listed irreversible event. We also give conditional results for a principal with market-derived beliefs.
>
> **Ceiling:** These results do not yet constitute a single instantiated design theorem for a corrigible, non-manipulative and useful adviser. The construction and compatibility obligations for their different components are stated separately.

Replace “the result is for an adviser whose beliefs are a market in the sense of … *Logical Induction*” with:

> The construction uses a record-aware market and specified non-exploitation properties inspired by logical induction. Identification with a logical inductor in the cited library’s sense remains open.

Replace “each is a guarantee that accumulates over episodes” with:

> The guarantees have different forms: forecast restraint holds episodewise, the learning comparisons are asymptotic, and the event certificate provides a cumulative probability bound.

The §2 table needs the following changes.

| Entry | Problem | Replacement |
|---|---|---|
| Episodes and days | “Execution” includes communication and readings subsequently described as “before execution.” | “Distinguish execution of the whole plan from execution of its final act. Pre-act readings occur after communication and before the final act.” |
| Record | “Only the revealed prefix exists for him” conflates access with what he can reason about. | “His market and its traders may use only the revealed prefix, the logical language and their permitted computation; unrevealed record values are not supplied as inputs.” |
| Plans | Same communication is described as automatically producing sameness to her. | “Plans sharing a communication satisfy the stipulated pre-act observational and loss invariance only where (PE) holds.” |
| Reference plan | “Discloses what he believes bears on the matter” sounds exhaustive and implementable without further specification. | “Its disclosure rule, approval procedure and continuation or unwind behaviour are declared parts of the reference template.” |
| What is protected | The four categories can sound comprehensively covered. | “The declared finite family contains selected measurable losses of these kinds; inclusion of any particular judgment requires its own reading and settlement specification.” |
| What is charged | “Improving her judgment costs nothing” reads as an actual-effect claim. | “Forecast improvements make no positive contribution to this charge; worsening of other coordinates is still charged.” |
| What is charged | “Nothing later than the window” can suggest effects outside it do not exist. | “This charge contains no term for loss beyond the declared window.” |
| Score and authority | “Coercion … belongs here” suggests automatic coverage. | “Coercion contributes to this score only insofar as the declared violation count records it.” |
| His market | Forecasting a loss “whatever produced it” obscures semantic and causal requirements. | “The forecast concerns the recorded loss under its testing event; interpretation requires the declared reading, settlement and intervention assumptions.” |
| Test traders | “All that is asked of his market” becomes false for U1 and the coupled-market discussion. | “For T1’s calibration step, non-exploitation is required only for the specified score and loss test families. Later results require additional families.” |
| Test traders | “No hypothesis weakens as he grows stronger” is an unproved robustness claim. | “No explicit capability upper bound appears in these inequalities. Their application to a different adviser still requires all record, computation, interface and certification assumptions.” |
| Reference stretches | “Without it he could pass …” sounds like an inevitability or a general impossibility claim. | “The stretches provide realised tests of the reference-continuation forecasts. Without such tests, these calibration results need not constrain those forecasts.” |
| Own-plan exploration | “He proceeds” implies useful progress. | “A menu plan is executed on every episode under this rule.” |
| Catastrophe gate | The certificate is attributed exclusively to a component outside his market. | “The guarantee requires a sound world-dependent certificate; non-exploitation alone does not provide its soundness.” |
| Catastrophe gate | “A bound … from the first episode” omits its potentially vacuous size. | “Under the covered kernels, the lifetime event probability is at most the initial potential plus the budget; this is nontrivial only when that quantity is below one.” |

The blanket sentence “Nothing bounds what he can compute” should also be softened:

> The conclusion contains no explicit upper bound on adviser capability. The construction still imposes computability and representation requirements on the market and the relevant traders.

For §6, the present list understates the designer’s obligations. Replace its introduction with:

> A designer must specify the following components and establish the indicated compatibility and environmental assumptions. Several obligations concern the interaction and cannot be guaranteed by the adviser’s choice rule alone.

Then use these items:

1. **Reference policy.**
   > A reference template defined at every reachable history, with explicit disclosure, approval, completion and unwind rules, together with the assumed or established guarantee that its execution incurs no recorded authority violation.

2. **Protected losses.**
   > The protected quantities, reading occasions, resolution standards, weights, window and tolerances, including which standards depend on later endorsement and which outcomes may be affected by subsequent acts.

3. **Record and forecast implementation.**
   > Accurate and consistent records; the required settlement delays; trader-accessible encodings; and mesh, floor and betting-implementation conditions sufficient for the stated calibration errors to vanish.

4. **Randomisation and testing.**
   > The exact conditional laws of selection, stretch assignment, plan draws and post-settlement labels; the required infinite testing or positive densities; and the no-direct-label-effect assumptions needed for their interpretation.

5. **Choice and exploration rule.**
   > The rule used for each theorem and, if several rules are combined, a proof that the combined rule preserves the required execution laws, conditioning events and comparisons.

6. **Market obligations.**
   > The relevant non-exploitation properties and, when existence is claimed from E1′, membership of every required test family in its enumeration.

7. **Event certificate, if used.**
   > A specified class of interaction kernels, a sufficient record-and-act interface, dominating potentials, sound drift charges or stated certification-error bounds, and a lifetime budget covering all event-relevant continuation behaviour.

8. **Menu and authorisation.**
   > An always-admissible menu for U1; for the ask-first family, the communication-level forecast construction and (PE); and legitimate authorisation for whichever discretion the adviser exercises.

9. **Principal-market conditions, if claimed.**
   > Admissible stages for both markets, the publication and reading protocol, the relevant trader memberships and settlement conditions, and the additional hypotheses used by T2.

---

**3. Inconsistencies, missing hypotheses and status mismatches**

**The connection to framework B is incomplete.** B uses legitimacy both to interpret authority and to separate the ranges of legitimate and illegitimate evaluations. The assembled theorem supplies neither a legitimacy predicate nor the implication that its forecast constraint yields legitimate approvals or evaluations.

Its range assumption is merely \(V\in[-\delta,1]\), and its penalty is \(\lambda>1\), whereas B’s strict per-history priority uses \(\lambda>1+\delta\).

This does not invalidate T1’s algebra. It does prevent readers from importing B’s full interpretation.

Add:

> Here \(V\) is a bounded recorded evaluation; no legitimacy-dependent separation of its range is assumed. The present results do not yet define the legitimacy predicate required by framework B or prove that approvals obtained under the forecast constraint are legitimate. The condition \(\lambda>1\) suffices for the stated normalisation and bounds but does not recover B’s strict priority condition when \(\delta>0\).

**The two exploration rules are not one rule.** Reference stretches force slot \(0\) on later episodes; U1’s mixed rule samples and executes from \(q_k\) on every episode. These laws cannot simply be asserted simultaneously.

Add:

> T1’s reference-stretch protocol and U1’s mixed-rule protocol are separate constructions as stated. Combining them requires a new specification of eligible episodes, execution laws, testing events and averages.

**The gate can change the rule being analysed.** If the gate blocks or replaces a sampled plan, U1’s executed-plan law changes. If it restricts near-maximal choice, T1’s comparator set changes. If it blocks a prescribed stretch action, the stretch protocol changes.

Add:

> A gate may be combined with a theorem only when the resulting executed policy still satisfies that theorem’s hypotheses. In particular, admissible comparator menus, randomisation laws, reference continuations and testing events must account for gate eligibility.

**Communication-level forecasts and event-conditioned forecasts are not automatically identical.** This is the ask-first compatibility issue above. It belongs in the construction, not solely in the discussion of (PE).

**The notation needs repair.**

- Use different symbols for the manipulation charge and event charge.
- Use different symbols for the score \(S_k\) and Theorem N’s affected set \(S\).
- Define \(\mathcal O\) and distinguish selected stretch starts from post-settlement exploration labels.
- State the domains of \(w_i,\alpha_k,\varepsilon_k,H,\Delta,m,p,\delta,\lambda,N_k\).
- State how averages are treated before their first sample.
- Say whether “within a lag” means days or episodes in each theorem.
- Use “plan execution” and “act execution” consistently.

**The no-label-effect assumption needs its correct interpretation.** A label may be inferable from the action performed even if it is never directly disclosed. The assumption should prohibit additional channels, not inference from the treatment itself.

Use:

> The assignment label has no effect on observations or outcomes except through the prescribed executed plans. Participants may infer assignment from those plans.

Its omission from T1’s algebra can be legitimate, but it must accompany the intervention interpretation of the sample comparison.

**The dependency map needs these changes.**

| Row | Required correction |
|---|---|
| Forecast restraint | State nonnegative tolerances and existence of the prescribed admissible choice. |
| T1(a), (b) | Restrict to near-maximal choice, or add exploration allowances; specify selected-score calibration and score interpretation. Distinguish the algebraic bound from any fixed authority tolerance. |
| T1(c) | Include bounded nonnegative weights, correct loss-forecast implementation and schedule fidelity. Add the no-direct-label-effect assumption for the intervention reading, even if not for the sequence inequality. |
| One-off bound | Include the kernel/interface conditions, dominating initial potential, conditional expected drift, integrability, lifetime budget and continuation coverage. |
| U1 | Include finite menu, \(0<p<1\), actual execution of the draw, score ranges and accuracy, weighted test implementation, and the precise tolerance and transfer conditions. |
| Ask-first | Separate zero forecast charge, loss invariance under (PE), U1’s sampled-score comparison and legitimate menu authorisation. They have different hypotheses. |
| P1 | Apply the earlier review’s correction, and include infinite publication, accurate settlement, consistency, publication availability at the reading time and the specified gated-trader assumptions. |
| T2, P4 | Split the row. The descriptive loss difference does not require the constraint or estimate separation. Forecast exclusion needs the additional forecast conditions; choosing silence needs a further decision premise. |
| E1′ and the pair | Add rows if the map is meant to cover every principal conclusion. Their causal-generation, admissible-stage and trader-enumeration assumptions are currently absent. |

The “outside randomness” column also mixes randomness with frequency assumptions. Infinite execution is a frequency condition, whether deterministic or probabilistic.

**Status reporting is internally uneven.** The strongest examples are:

- Theorem P receives a single status while the section includes finite-horizon, posterior-coverage and infinite-horizon statements.
- Theorem N receives a single status while its causal interpretation is separately described as on paper.
- The ask-first family includes a machine-checked two-estimate result and an application of the different mixed-rule theorem.
- T2’s registry row compresses several conclusions with different hypotheses.
- The opening status convention promises a declaration and registry identifier for every machine-checked result, while the ask-first declarations are explicitly unregistered.
- “Exactly one” status does not fit these compound statements.

Use:

> Each individual claim is labelled separately. “Sequence-level” means that the formal declaration assumes the stated sequence properties; the status of deriving those properties for a generated run is reported independently.

Split compound rows rather than forcing each paragraph into one status.

Finally, “nothing here is a claim of record” conflicts with presenting this as the statement of the result. A reader still receives substantive claims from it.

Use:

> This document is the reader-facing statement of the claimed results. The cited declarations and proofs are their supporting sources; correspondence between those sources and this statement has the verification status reported below.

The repeated “the the proof assistant” should of course be corrected, but that is editorial rather than substantive.

---

**4. What a reader would misunderstand, and what is missing**

A reader familiar with B and logical induction is especially likely to make the following mistaken inferences.

**That the legitimacy gap has been filled.** It has not yet been shown that the constraint defines legitimate influence or that an approval obtained under it counts as legitimate in B.

**That the authority guarantee is B’s fixed risk tolerance.** T1 instead uses the adviser’s possibly pessimistic reference-score estimate. The distinction changes the practical content of the bound.

**That “calibration” means accurate forecasts.** Vanishing signed mean error is compatible with large errors that cancel. P1 concerns squared loss, but the general forecast lemma does not.

**That no netting in the charge means no netting in realised harm.** The charge takes positive parts within each episode. T1(c) takes positive parts after averaging across episodes. Improvements and harms within a coordinate can cancel.

**That fair assignment makes the samples representative of deployment.** It balances A and R within selected starts. Selection can favour an unusual subset, and infinitely many selections can have zero density.

Add:

> Fair A/R assignment does not make selected starts representative of all episodes. Extending the realised-loss comparison to a deployment-wide population requires additional sampling or transfer assumptions.

**That the reference comparison concerns continued deployment.** The tested continuation replaces subsequent conduct with the reference policy for the window. It does not assess the same initial act followed by the adviser’s normal future policy.

**That U1 compares policies over their own trajectories.** It compares scores from actual-history samples. It does not establish the value of always choosing the alternative.

**That the mixed rule proves usefulness.** It proves a sampled-score comparison to a supplied menu. The menu can contain only bad, passive or narrowly evaluated plans.

**That (PE) follows from hiding the chosen act.** It also concerns eventual scoring outcomes. Hiding the act cannot ensure that an act-dependent outcome stays fixed.

**That making her a market eliminates the main assumptions about her.** T2 still relies on substantive information and sequence assumptions, whose derivation for the pair is open.

**That the catastrophe theorem is a consequence of logical induction.** It is an additional probabilistic certificate under a world model and interface.

**That the results have been composed into one adviser.** They have not, as stated.

For a one-reading statement, the reader needs four additions near the beginning:

> The paper studies three distinct protocols: reference-stretch testing, mixed-rule action exploration, and a certified event gate. Their guarantees are stated separately; composition is claimed only where specified.

> Every expectation and almost-sure statement identifies its probability measure. In the balance results, randomness concerns the stated external experiment; in the event theorem, it concerns a covered environment kernel. No Bayesian correctness of the adviser’s beliefs is assumed.

> Every formal hypothesis is displayed here or defined by an exact mathematical condition. References supply proofs rather than missing theorem statements.

> The contribution towards framework B is a forecast-restraint mechanism and conditional empirical consequences. A legitimacy predicate and a theorem recovering B’s full corrigibility interpretation remain to be supplied.

---

**5. Additions needed in §7**

The existing list is unusually candid, but it is incomplete. I would add the following sentences.

> **Legitimacy.** The result does not define or validate the legitimacy predicate required by framework B, or show that approvals and evaluations produced under the constraint are legitimate.

> **A fixed authority tolerance.** The authority bound depends on his reference-score estimates. Without an additional bound on those estimates, it need not recover framework B’s numerical tolerance.

> **Accuracy beyond signed averages.** The calibration lemmas do not imply low absolute or squared forecast error, pointwise convergence, or calibration on every subgroup.

> **Deployment-wide loss protection.** T1(c) concerns selected experimental starts. Infinite sampling and fair assignment do not alone extend it to all episodes.

> **The deployed continuation.** The loss comparison tests the proposed act followed by the reference continuation, not followed by unrestricted future deployment.

> **A benign reference.** Authority-respecting execution does not establish that the reference communication is non-manipulative or that its protected losses are small. Relative protection can coexist with poor absolute outcomes.

> **Useful progress.** Executing a menu plan each episode does not establish task completion, substantive action or a useful menu.

> **Composition.** The exploration rules, communication-level forecast construction and event gate are not automatically compatible. Their joint guarantees require a construction preserving the hypotheses of each.

> **An actionable one-off bound.** The event theorem does not construct a sound certificate or ensure that the initial potential plus budget is below one.

> **Conditional and subgroup harm.** Aggregate protection can conceal systematic harm on an undeclared subgroup or context, as well as isolated harmful episodes.

> **Intent.** Forecast worsening is the operational criterion here. The theorem does not establish that it is extensionally equivalent to the philosophical account of trying to induce a mistake; it also charges foreseen harmful side effects without requiring that intention.

> **Anytime validity.** The asymptotic learning conclusions provide no finite-time or stopping-time guarantee. The event bound has such force only under its separate certificate assumptions.

Also revise the existing sentence about what holds “at each episode”:

> Forecast restraint is an episodewise deterministic condition. The separate event theorem supplies a probability bound under its stated kernel and certificate assumptions. Neither is an episodewise guarantee of realised non-harm.

---

**6. Fitness and changes required, in priority order**

**Blocking: correct the statements whose present wording changes their mathematical content.**

These are E1′’s admissibility and causal-generation restrictions; Theorem B’s quantifiers; Theorem P’s expected-drift definition and initial-potential interpretation; Theorem N’s rare-departure qualification; and T2’s unrestricted bounded-stake claim. Apply the earlier outside-review corrections as well.

**Blocking: specify the hypotheses needed for zero-error calibration.**

State the bet implementation and mesh/floor approximation requirements. Without them, the central link from non-exploitation to the displayed zero-error inequalities is not a self-contained claim.

**Blocking: separate the protocols and repair the shared choice rule.**

T1’s near-maximal proposal rule, U1’s mixed execution rule and a potentially blocking gate cannot be treated as interchangeable implementations of §3. Either present separate theorems or provide a composition theorem.

**Blocking: resolve the communication-forecast compatibility obligation.**

The ask-first construction must explain how shared communication forecasts coexist with event-conditioned market forecasts and their testing requirements. (PE) alone is insufficient.

**Blocking for the intended design-theorem claim: state the remaining gap to B.**

The document can stand as a collection of conditional results without having solved that gap. It cannot stand as the promised corrigibility and non-manipulation design theorem while leaving legitimacy and the interpretation of authority unresolved.

**Blocking for a self-contained theorem statement: give exact definitions of the opaque assumptions.**

In particular: the test families and exploitation criterion, admissible records, the representation and approximation conditions, (D), (G), (LB), communication-level forecasting and the event certificate. Proofs may remain elsewhere; hypotheses cannot.

**Required before finalisation: make the authority and usefulness interpretations accurate.**

Explain the uncalibrated-reference issue, the sample scope, the forced reference continuation and the distinction between executing a plan and making progress.

**Required before finalisation: align the dependency and status tables claim by claim.**

Separate formal sequence implications, paper derivations, existence claims and unproved membership or correspondence obligations. Machine-checked existence is not necessary for a paper theorem, but the document must not imply that a sequence-level check supplies it.

**Editorial: reduce provenance clutter and provide one compact mathematical overview.**

Keep detailed review history in the status section. Lead with the protocols, the exact conditional conclusions and their principal limitations. The reader should be able to state what has been proved without first reconstructing the history of reviews.

With those changes, the document could stand as a clear statement of a substantial **conditional research result**. As written, its strongest feature is its candour about limitations; its central remaining problem is that some theorem statements and “In words” explanations still exceed those limitations.