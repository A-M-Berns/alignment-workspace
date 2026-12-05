# The outside design reviews of the design theorem (56 to 60)

Five reviews, each a fresh session of another model that read only its brief. Each brief gave
the purpose of the work and asked for proposals on the setting, the hypotheses and the
conclusions as well as for errors. Briefs and replies are verbatim in
`intake/reviews/BRIEF-NN.md` and `REPLY-NN.md`; neither names the reviewer's model. "Qk" is the
brief's question k and the reply's answer k (briefs 56 and 57); replies 58 to 60 are cited by
section. Reply 56 writes its example in decimals; fractions here. Section numbers of
`STATEMENT.md` are those of the statement as it stands; the rows for reviews 56 and 57 are
as written on 5 December. In the last column `run.py` is the
round's runner, whose checks are named as in `VERIFICATION.md`; `DT` is
`lean/Workspace/Deference/Contrib/DesignTheorem.lean` and `DE` is `DesignExploration.lean`
beside it; a file under `intake/scratch/` is exploratory code as run on the day and is under no
gate. Reviews 50 to 55 are not in the intake.

| review | what was put | verdict on each item | recomputed by |
|---|---|---|---|
| 56 | The priced form on a finite horizon: he chooses a proposal policy; an audit runs the reference act with probability $\eta$; the score is earned approval $\min(V_k,u_k)$ less $\lambda N_k$ less $\rho$ times charges for worsening listed goods against the reference policy, for any $\lambda>0$; three lemmas, five conditions, conclusions (I) to (IV), six one-decision examples, a minimal instance, nine limits. Ten questions: fit to purpose; legitimacy; the setting; the hypotheses; the conclusions; the unending form; levels of idealisation; the reference policy; risks; errors. | Q1: reference-relative performance and loss bounds, a defensible theorem and not the intended design theorem: an adviser can meet every condition, knowingly worsen her judgment and violate her authority because doing so earns enough approval (worth $\tfrac35$; her rating $\tfrac25$ under the reference and $1$ after his act; charge $\tfrac3{25}$ at $\rho=1$; score $\tfrac25$ against $\tfrac{12}{25}$): the charge prices manipulation and does not exclude it. Q2: keep a legitimacy predicate; an approval must be valid and non-manipulated, a refusal, stop or replacement binds regardless; charges as constraints, the priced form a weaker variant. Q3: an unending sequence of bounded episodes with resolving feedback, whole-episode plans, protected targets with declared losses, the positive part taken per target before aggregating. Q4: optimisation kept, over admissible plans; one-sided accuracy on conduct run; accuracy on what he ran does not validate his forecasts about the reference: reference trials at a known positive probability identify aggregate reference loss and no single episode's effect; long-run calibration cannot replace the assumption behind a one-off event. Q5: three primary conclusions and two corollaries; a finite $\lambda$ is not strict priority under uncertainty. Q6 to Q8: bounded resolving episode goods; certainty, one decision, the sequence; ask and wait as the leading reference, with requirements on any reference. Q9: targets may misrepresent her; feedback may not identify the comparisons; the objective may reward corrupting the judgments that authorise it; strict non-degradation may exclude valuable truthful advice. Q10: no algebraic error in the lemmas or in (I) to (IV); the six examples show that the inequalities need their assumptions, not necessity for alignment. First made here: non-manipulation as a constraint; the asymmetry of approval and refusal; the unending episodic setting; architecture against learner conditions; reference trials; the positive part per target. | `run.py` check `r56.priced` (the $\tfrac35$ example). The present statement is the constraint form: `STATEMENT.md` §§1, 4, 6, 7. The brief's own instance and examples are of the superseded priced form and are not recomputed. |
| 57 | The constraint form on an unending sequence of decisions: a draw by the mechanism runs the reference act with fixed $\eta\in(0,1)$; $V_k$, $N_k$, losses on protected targets; $S_k=V_k-\lambda N_k$, $\lambda>1$; the charge and the admissible set; (B1) to (B4), (L1) to (L3); conclusions 1 to 4 with conclusion 4 signed; a companion bound; six limits. Ten questions: is this the theorem; the constraint; authority; legitimacy; reference trials; learner conditions; usefulness; the companion; exposition; errors. | Q1: a useful conditional design theorem, not that he is corrigible and non-manipulative in the full sense; conclusions 1 and 4 are forecast non-degradation with aggregate empirical support. Q2: keep the positive part per target; it does not prevent compensation within a target; the unit must be a specified intervention; zero tolerance the default. Q3: a finite $\lambda$ is not strict priority in expectation ($1-\lambda p>0$ iff $p<1/\lambda$); enforce reserved operations by an approval gate. Q4: the legitimacy definition is too weak and almost unused (the proofs work for any $N_k\ge0$); proposed: protected formation with a coverage condition; an authentic refusal binds. Q5: the averages and the proof of conclusion 4 are right, with no missing $\eta$; it is an aggregate comparison of two arms; stronger from the same assumptions: $\limsup_n\sum_j\omega_j(D_{jn}-\xi_j-\zeta_j)_+\le\bar\alpha$; a trial must run the reference for the whole continuation, and the draw must precede her seeing the proposal. Q6: (L1) to (L3) have the right directions and are learning targets, to be required on a declared class of selectors fixed before the draw. Q7: a clear explanation ($\tfrac12\to1$ when the fact is $1$) has charge $0$, a confusing truthful report ($\tfrac12\to0$) charge $\tfrac34$; existence of a useful admissible plan needs a condition. Q8: separate the companion; define the rise through the reference potential and its positive drift. Q9: certainty, one decision, the sequence. Q10: the factors of $\eta$ in conclusion 2 are right; conclusions 2 and 3 do not follow as stated, since the choice tolerances may spike on his episodes: state them with the average over his episodes, or bound $\varepsilon_k$ and use (B4); the proof of 4 is repaired through the bounded charge. First made here: the positive-part form of conclusion 4; zero tolerance as default; the approval gate; selectors; the usefulness condition. | `run.py` checks `c4.stationary`, `c4.positive-part`, `u.u3`, `one.small-risk`, `certainty.*`, `seq.gap-identity`; `DT.Design.conclusion4`, `conclusion2_his`, `conclusion3_his`, `avg_gap`. `intake/scratch/design_checks.py` (`review57`) is the day's recomputation. The spike example ($2^m$ at indices $2^m$) is not recomputed: the statement bounds $\varepsilon_k$ and has the forms without (B4). |
| 58 | The statement in the present form, as section C of the brief (an earlier text; `intake/STATEMENT-draft.md` is the text after the review), with the usefulness lemmas U1 to U5 as section D and a handover to a setting of two logical inductors as section E. Questions on readiness, the decisions taken, usefulness, the handover, one-off events, exposition, and remaining errors. | §1: close to a usable abstract target; the inequalities of the theorem are sound; six repairs, in order (the table below). §2: none of the decisions defeats the project; authority weighed is approximate respect and not strict priority ($\lambda=3$, $p=\tfrac14$: $\tfrac14$), to be said at the opening; (B5) deserves its own conclusion; "a mistake she comes to recognise earns him nothing" is too strong; targets must be read where they authorise action. §3: U1 to U5 correct under the fixed-target assumptions ($\tfrac34$, $\tfrac3{20}$, $\tfrac{39}{100}$); properness, not convexity, gives the general statement (the mixture lemma, with its proof); the exact condition is $\lvert p-q\rvert\le\lvert p_\sigma-q\rvert$ (with $q=\tfrac35$, reference $\tfrac12$: every report in $[\tfrac12,\tfrac7{10}]$); a mean response moving toward $q$ is insufficient; distrust does not guarantee a safe response. §4: the handover needs a concrete representation first; publication safety and publication usefulness are two targets, neither following from logical induction alone; the absence of a capability factor in the bounds is distinct from the conditions staying easy to meet. §5: one-off events are a separate project by certificates; precedent is no certificate without a transfer condition; the companion is basically sound with $T_{\rm bad}$ in place of its exceptional-history wording. §6: an expository order in eleven steps. §7: the proofs of conclusions 2 to 4 work; conclusion 4 bounds (average difference less allowance)$_+$ and not the average positive part of individual differences; fourteen further corrections (the table below). | `run.py` checks `u.*`, `one.small-risk`, `c4.*`; `DT.Useful.*`, `DT.SmallRisk.small_risk`, `DT.Design.*`. `intake/scratch/useful_checks.py` (`review58`) is the day's recomputation; its spherical-score and log-loss illustrations are floating point and are not in the runner (the mixture lemma is `DT.Useful.mixture`). |
| 59 | The statement amended after the maintainer's rulings of 5 December, as section C of the brief (an earlier text; `intake/STATEMENT-amended-draft.md` is the text after the review): exploration stretches with a look-ahead window $H$; coordinates of type and lag; (B4) as the difference of two averages of the reference forecast; delayed scoring; two tiers; a fourth kind of protected judgment; (B7); conclusions 0 to 4 and a drift proposition 5; usefulness with a cost bound (section D); what is left out (section E). Ten questions: the mathematics; the look-ahead rule; learnability; tiers; the fourth kind; preparation; usefulness; pressure and coercion; crispness; readiness and errors. | §1: conclusion 4 with stretches and a vanishing share is correct as an inequality about the two sampled populations, needing only that both sample sizes diverge; it compares A-stretches with R-stretches and takes the positive part after averaging within a type and lag; (B4) is a balance of reference forecasts and no more; the reduction to no window is right for the algebra and not for the learning questions; delayed observation is harmless for bounded losses, continued influence over the scored outcome is not; the drift proposition is a valid telescoping with a common continuation (stated in full) and fails without one; it is about true effects, which (B1), (L2) and (L3) do not bound history by history; conclusions 2 and 3 check out. §2: the reference continuation is the right marginal question; a list of what the rule charges and misses; keep the per-item positive part; a completion-aware reference plan; a fixed finite window for the main theorem, a summably weighted horizon as a separate extension. §3: stretch exploration supplies observations and logical induction alone does not give (L2), (L3); a sampling construction with a common selection probability; counting every proposal episode as an A-start under vanishing exploration breaks (B4) (the block example); what a derivation must control. §4: tier 1 is a correctness standard that does not consist in her later endorsement, and is not truth independent of him. §5: execution loss as $\max_br(b)-r(B)$ under a declared recording procedure; it does not see influence that changes the ranking. §6: preparation is charged as written when the trust proposition fails under the scoring continuation ($\tfrac14$ to $\tfrac{81}{100}$); three objects of trust; a wording that keeps the ruling without exempting misleading trust-building. §7: the cost bound needs $\varepsilon_k$ and is a repair cost; the scarce-attention claim needs a frontier premise; two claims about approved action and a disclosing reference plan are not generally true; no general bound on the cost of zero tolerance. §8: pressure by the error it induces, not the size of the incentive; coercion by the cost of exercising a refusal, which can leave the best option's value unchanged; the two can overlap. §9: a finite-coordinate core with the drift lemma separate. §10: the core is fit as an inequality target and the full statement not yet as the alignment target; ten changes in order and nine smaller corrections (the tables below). | `DE.Explore.conclusion4`, `Window.conclusion4`, `Explore.conclusion2`, `conclusion3`, `Explore.repair_bound`, `DE.Drift.*`, `DE.Exec.*`; `run.py` checks `b4.block`, `drift.*`, `carry.*`, `coercion.placeholder`, `useful.repair`, `c4.offset`. `intake/scratch/review59_checks.py` and `carryover_checks.py` are the day's recomputation. The sampling construction under a probability law, the pending-observations bound and the drift lemma with general conditional expectations are not recomputed. |
| 60 | The statement as rewritten after review 59, with identifiers and paths replaced by `[ref]` (`BRIEF-60.md`). Asked: the mathematics and the examples, section by section; wording that claims more than is established; inconsistencies and unresolved definitions; pressure, coercion, the tiers and usefulness; what could be cut; what to change before the statement is fixed as the target. | §1: the inequalities of the main theorem are sound and need no change, and the certainty, one-decision, drift and companion results hold with their assumptions made explicit. The account of the first-round normalisation both assumed and disclaimed a limiting frequency. (W1) needs a symmetric channel (a signal right with probability $\tfrac34$ can give value $\tfrac56$ and not $\tfrac{13}{16}$), (W2) a protected loss, and (W3) is a continuous model. The random response needs independence in his joint forecast. The cost of zero tolerance is at most $1$. Conclusion 4 fails without (B4) on an alternating sequence ($D_n=\tfrac45$), which the block example did not show. Several figures lacked their models. §2: a table of replacements for wording that claimed more than is shown. §3: ten inconsistencies (announcements, settlement under rolling windows, the deadline, the normalisation, the domain of (B2), absence, the tiers, coercion, the companion's history, continuous models) and eight collisions of symbols or terms. §4: pressure and coercion are defensible as a distinction of mechanisms, with a replacement paragraph; the tiers are labels and should be disjoint; usefulness has a sound conditional core and no more. §5: what to cut. §6: eight changes in order; the statement is not yet fit to be fixed as the target. | `run.py` checks `r60.w1-channel`, `r60.random-joint`, `removed.B4-sequence`, `removed.sequences`, `useful.w3-grid`, `useful.zero-tolerance-gap`, `explore.kappa-bound`, `u.u3`; `intake/scratch/review60_checks.py` is the day's recomputation. The sampling construction, the bound on unsettled starts, the drift lemma with general conditional expectations and the companion's bound are not recomputed. |

## Where the statement answers review 58

The six numbered repairs of `REPLY-58.md` §1, then the corrections of its §§2, 3, 5 and 7.
Review 58 read the statement before the rulings of 5 December; where a repair was answered by
text the rewritten statement no longer has, the row says what stands in its place.

| finding | answered in |
|---|---|
| First: per-episode admissibility is distinct from long-run usefulness; publication safety and publication usefulness as two targets | §12 claims only per-plan conditions and instances; §13, limits 4 and 7; filed as items 188 and 189. No average-movement claim is made anywhere |
| Second: the common-target and listener-response assumptions of the usefulness section | §12, *Plans forecast no worse on every coordinate are admissible* (his information fixed before assignment; a fact unaffected by the plans compared; her report determined given his information) and the row *Random responses* |
| Third: the connection between protected formation and the score | §7.1, (B6), as a commitment in prose. The statement of 5 December defined *protected formation*; under the ruling that the statement keeps its own terms that definition is gone, and (B6) says directly what coverage is asked of her evaluation |
| Fourth: selector quantifiers and masked losses | §7.4, *A kind of episode* (the theorem for the sampled starts of a kind, each condition assumed separately); §6, (C3) (a type absent from an episode). In `DT` the selector is a weight sequence in every declaration of `Design` (Appendix B) |
| Fifth: the tolerance averages defined; the prose of conclusion 4; what it is not | §7.3, the definitions before the conclusions and conclusion 4 "In words" |
| Sixth: episode and feedback timing; the wording of where an episode begins | §6 *Episodes* and (C4) (a declared deadline; nothing assumed about how she came to be as she is) and (C1) (a loss determined by the end of the episode in which it is read and revealed within a bounded delay). Sequential assessment is no longer required |
| §2: the qualification on authority belongs at the opening | the first paragraph; §5 |
| §2: (B5) as its own numbered conclusion with a dependency label | §7.3, conclusion 0; §7.4, the table |
| §2: "earns him nothing" too strong | §6, *Recorded* |
| §2: an appraisal resolved by a later appraisal he can influence | §3, *Two tiers* (tier 2), and §13, limit 6, as a limit. Not repaired |
| §2: judgments at the points where they authorise action | §3, first paragraph |
| §3: properness and not convexity; the mixture lemma | §12, U1, U2 |
| §3: the exact condition; random responses; several targets | §12, U0, *Random responses*, and `Explore.admissible_of_no_worse` for every coordinate |
| §3: "may ignore" is not a response condition; the narrower reading; U5 is by his estimates | §12, U1, U2 and *Floor* |
| §4: the handover | §13, limit 7; items 187 to 189 |
| §5: the companion's wording with $T_{\rm bad}$; history includes the reference rule's state; stop at the event or the first failure | §14 |
| §5: certificates for one-off events | §14, last paragraph; item 190. Not a result of the statement |
| §7: dependency labels of conclusions 2 and 3 use (B4) | in the count normalisation neither uses (B4): §7.4, the table; the forms that did are in Appendix B |
| §7: conclusion 1's prose keeps the weighted budget | §7.3, conclusion 1 |
| §7: a whole-plan expected-loss constraint allows state-dependent harms | §13, limit 1 |
| §7: final-loss protection can miss temporary manipulation | §3, first paragraph |
| §7: the range of the estimates and finite allowances declared | §6, *Score and estimates*; §7.2 |
| §7: "no credit for improvement" is local to the charge | §4 *Degradation charge* |
| §7: protected formation is no evidence that the actual history is acceptable | §13, limit 2 |
| §7: finite targets and coverage | §3, first paragraph, and §13, limit 5, as a limit. Not repaired |
| §7: the benchmark is feasible, not benign | §2 |
| §7: a termination provision | §6, (C4) (a declared deadline) |
| §7: value change | §3 *Two tiers*; §13, limit 6 |

## Where the statement answers review 59

The ten numbered changes of `REPLY-59.md` §10, in its order.

| change | answered in |
|---|---|
| 1. Fix intervention and settlement semantics | §6, (C1) (a loss is determined by conduct up to the end of the episode in which it is read; a forecast and its observation refer to the same intervention); §6 *What is charged* (the forecast is of "$x$ at $k$, the reference plan to the end of the window", which is what a sampled start carries out); §6 *Episodes* (what has happened against what has been revealed; one episode per violation); §9 (the common continuation, and the action executed as distinct from the proposal). Of the reply's three settlement designs the first is taken; an outcome that conduct after the window can move is outside the theorem (§13, limit 5; item 193) |
| 2. Separate the three guarantees | §7.3: by construction; in fact on averages; under a probability law (§9, a separate lemma with the sentence that the first two do not give its bound) |
| 3. A concrete sampling construction, or (B4) explicitly pathwise | §7.1, (B4): pathwise, named *balance of reference forecasts*, with the construction under a probability law marked on paper and the block example (`run.py` `b4.block`). The claim that every proposal episode may count as an A-start under vanishing exploration is withdrawn; Appendix B says what the first-round form is |
| 4. Define the legitimacy connection | Not taken. The maintainer's ruling 8 of 5 December: the statement keeps its own terms and does not reintroduce a predicate of legitimacy. §13, limit 9 says that none is supplied; §8 says what does and does not line up with the framework's exploration corollary |
| 5. Make protected losses operational | §3: the six things a protected loss specifies; the four kinds with the reply's cautions (an occurrence does not reveal a probability; an option not taken does not resolve; factual and evaluative parts of an appraisal); execution loss with its recording procedure (`DE.Exec.loss`). Trust propositions: §10 *Preparation*. How her ranking is recorded is open (item 192) |
| 6. State the exact learning task | §7.2 (normalised by sampled occasions; the pending-observations remark; bounded scores, $V_k\in[-\delta,1]$ and $N_k\le N_{\max}$ in §6); §13, limit 7; item 187 |
| 7. Narrow the carry-over claims | §10, under one proviso stated before the list; *Preparation* in the reply's wording |
| 8. Correct usefulness | §12: the repair bound with $\varepsilon_k$, read as the cost of the repair (`DE.Explore.repair_bound`); the scarce-attention cost conditional on the frontier premise (W3 is an instance where it holds); "no worse on every coordinate" (`Explore.admissible_of_no_worse`); approved action and unfinished projects under *Costs*; the cost of zero tolerance, which has no bound vanishing with the forecast degradation |
| 9. Refine tiers and pressure/coercion | §3 *Two tiers*; §11 |
| 10. Align the headline with the guarantee | the first paragraph |

The smaller corrections that follow the ten, in the reply's order.

| correction | answered in |
|---|---|
| At a positive tolerance the prose cannot say every judgment is forecast no worse | §4 *Admissible plans* and §6 *What is charged* speak of $\alpha=0$ and say what a positive tolerance permits; §13, limit 8 |
| "The reference induces no mistake" is not established by its zero charge | §2, part 1: a definition of the zero point |
| The reference policies listed broadly and the disclosing reference describe different scopes | §2: the theorem asks only (B3) of the reference plan; the three parts are the leading example, each with its source |
| (B7) protects the integrity of the record only | §7.1, (B7); §13, limit 6; item 194 |
| (B6) does not establish that her evaluation stays independent of him | §7.1, (B6); §3 *Two tiers* |
| Finite $J$ means declared types and occasions | §3, first paragraph; §13, limit 5 |
| Weights and the definition of a type affect the budget | §13, limit 8; §3 *What is normative* |
| The companion was not in the brief, so its compatibility could not be checked | Appendix C says so; §14 has the sentence on how it sits with the window |
| The machine-checked core supports the algebra and not the causal, sampling or normative readings | the head, *Status*; §13, limit 7 |

Other findings of the reply taken into the statement: the replacement prose for conclusion 4
(§7.3); that the proof needs no positive density, no equal numbers and no non-overlap (§7.4);
her noticing a stretch (the kind of an episode is not announced: §6, (C2)); that the
first bound of conclusion 2 is on counts and so on frequencies (§7.3); the three objects of
trust (§10). Not taken: the infinite, summably weighted charge and the coordinates for
judgments already read and not yet settled, which are filed as item 193; propensity-weighted
comparisons targeting all proposal occasions, which the reply itself sets aside for the
simpler sampled-stretch result.

## Where the statement answers review 60

`REPLY-60.md` §1, by the section of the brief it reads (the brief's numbers; the statement's
sections 1 to 14 keep them except that its 7.5 is Appendix B, 7.6 and 7.7 are 7.5 and 7.6, and 15 is
Appendix D).

| finding | answered in |
|---|---|
| §3: the response set nonempty with a maximum attained; the ranking is a cardinal score; a ranking change is not automatically zero loss | §3, kind 4 (a finite nonempty set; spacing a normative choice; zero loss only when her response maximises the ranking used for scoring) |
| §4: the example's plans and their violations | Appendix A, the example's row (four plans; the reference plan and the explanation without violation) |
| §5: the strict-priority example is existential | §5 |
| §6: "exact" for "honest" forecasts; what observing his own plan's loss does not show; the two illustrations lacked their models | §6 *Why exploration is needed*, §7.6; Appendix A, the two rows for §6, where the cumulative quantity is the summed excess and "drift" is kept for section 9 |
| §7.1: the coin independent of the information before assignment, not of what follows; selection from $k=1$ | §7.1, the construction |
| §7.2: the delay bounded uniformly in episodes | §6, (C1); §7.2 |
| §§7.3, 7.4: ranges; what divergence supplies; the bound for one coordinate | §6 *Recorded* ($\delta\ge0$, $N_{\max}\in\mathbb N$, $H\in\mathbb N$), (B2) ($\varepsilon_k\ge0$), §7.3 ($\bar\varepsilon$ finite; the coordinatewise bound), §7.4 |
| §7.5: the normalisation both assumes and disclaims a limiting frequency | Appendix B: $\eta$ is a fixed design parameter in the denominators (`Design` has no hypothesis on the frequency of exploration); the weighted masses; the comparison for bounded sequences. The sentence on when the factors tend to $1$ is cut |
| §7.6: the equality is over starts and retrospective; the available choices; "attains the stated bounds"; the figures $\tfrac38$ and $\tfrac94$ | §7.5 and Appendix A; Appendix B cites `DT.Witness.attained` and states no figure of that instance |
| §7.7: the tables as sequences; (B3) and the present conclusion 2; conclusion 4 without (B4); "stationary" | §7.6 |
| §8: a separate symbol for the framework's parameter; the action inside a stretch | §8 ($\delta_{\rm fw}$; "inside a stretch included") |
| §9: a controlled process; the proof; the counterexample is outside the settlement convention; equal or upper-bounding forecasts suffice | §9 |
| §10: the figures' models; a positive forecast difference is what is charged | §10, first sentence; Appendix A, the rows for §10 |
| §11: a specific threat for the placeholder | §11 |
| §12: the slack in the floor; "accuracy is never excluded"; uncharged overshoots; the random response; (W1) to (W3); Pareto efficiency; the bound of $1$ | §12, each at its place; Appendix A |
| §14: the controlled process, the stopping rule, the observed event, the credible set | §14; §6, (C5) |
| §15: the 30 other cases; a descriptive exercise | Appendix D: what the source says of the 30 cannot be said from the repository |

The rows of the reply's §2 table are taken in its wording or a shorter one, each at the place it
names. Not taken: its title (ruling 8 and the maintainer's wording of the result stand). Taken in
another form: "each a cumulative guarantee" is "each meant as a cumulative guarantee", keeping the
frame of ruling 11; section 12's title is "Usefulness: what is shown and what it costs".

`REPLY-60.md` §3, its ten numbered points and its table of symbols.

| point | answered in |
|---|---|
| 1. Announcements and one intervention semantics | §6, (C2): the kind of an episode is not announced. Representing announced interventions separately is the alternative not taken (`DECISIONS.md`, `2026-12-05--design-theorem-conventions`) |
| 2. Rolling windows impose settlement by the end of the reading episode | §6, (C1), stated as the convention; the other indexing is item 193 |
| 3. "After its consequences are in" against a deadline | §6, (C4); §1 |
| 4. The normalisation | Appendix B |
| 5. The domain of (B2) | §7.1, (B2); §12, first paragraph |
| 6. Absence under each intervention | §6, (C3) |
| 7. The tiers disjoint | §3 *Two tiers* |
| 8. Coercion and the authority count | §11 |
| 9. The companion's history | §6, (C5); §14 |
| 10. Continuous models | §12, (W3) (a continuous model, with the finite-grid value) and (W1) (every report available) |
| Symbols | available plans $\mathcal M_k$; the framework's $\delta_{\rm fw}$; the policy $\phi$; his predictive distribution $\hat P$ and the potential $\Psi$; the exploration indicator $e_k$; "exploration parameter" for the first-round $\eta$; "summed excess"; $H$ the maximum lag, a stretch of $H+1$ episodes. Also the reference value $\beta_k$ of section 9 and the risk charges $\hat d$ of section 14 |

`REPLY-60.md` §6, in its order.

| change | answered in |
|---|---|
| 1. Intervention and settlement objects consistent | §6, (C1) to (C5) |
| 2. The normalisation account | Appendix B |
| 3. The usefulness claims | §12 |
| 4. Coercion and the tiers; ranking changes | §11; §3 |
| 5. Tightness and necessity examples | §7.6 (the sequence without (B4)); Appendix B (the first-round figures cited to the declaration) |
| 6. The companion's conventions | §14 |
| 7. (B4) in its one-sided form | Not taken as the hypothesis: (B4) stays two-sided, with the note that one side is used (§7.1) and the one-sided theorem in the ledger |
| 8. Symbols; the proper-score proof; provenance and illustrations apart | Symbols as above. The proof of the mixture lemma is not added: it is `DT.Useful.mixture` and would lengthen the statement. Provenance is Appendix C and the figures Appendix A |

The cuts of the reply's §5 are taken: one opening statement of scope; the "for him, for her" pairs
dropped where they repeated the definition; the reference continuation stated once (§2); the ledger
(Appendix A) in place of marks; one list of limits (§13); the first-round form, the reviews and the
case figures as appendices.
