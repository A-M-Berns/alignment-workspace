# The formal work nearest to the statement

**Standing.** A reading note; it proves nothing. For each work the title, authors, year and identifier were read on 2026-12-25 off its arXiv abstract page
and PDF (for the ninth, the publisher's page and the authors' PDF), by a reading subagent of this round; publisher DOIs and proceedings pages were not
opened except where given. The summaries are this round's words. "The statement" is `STATEMENT.md`; its definition is the charge and constraint of its §3,
its reference the declared reference message. Provenance `ci-only`.

## 1. The works

**1. Stuart Armstrong and Xavier O'Rorke, *Good and safe uses of AI Oracles*** (arXiv:1711.05541; first posted 2017, the version read is of 2018).
*Definition.* A counterfactual oracle is rewarded only on randomly chosen erasure episodes, in which nobody reads its answer and an automated system later
scores it by a proper scoring rule; on every other episode its reward is zero. Its best answer is therefore its expectation of the quantity given that the
answer is never read. *Needs:* an erasure mechanism outside the oracle, an automated scorer that cannot be influenced, a fully specified quantity. No causal
model, intent or utility of the reader. *Against the statement.* The erasure episodes are the nearest ancestor of the reference stretches: both are randomly
assigned occasions on which the system's ordinary output does not reach the person. They differ in what the occasions are for. There they are the only
source of reward, so that the incentive to steer through a read answer is removed and nothing is said of what read answers do; here they test his forecasts
about the reference, his messages are constrained by those forecasts, and the two samples are compared (Theorem A). On the paper's own example (predicted
profits that the prediction itself moves when read) the oracle's error vanishes on erasure episodes and not on read ones, which the paper counts as the
design working; the statement would charge a read answer he forecasts to leave her further from the truth than the reference. The paper has no window and no
protected family.

**2. Francis Rhys Ward, Francesco Belardinelli, Francesca Toni and Tom Everitt, *Honesty Is the Best Policy: Defining and Mitigating AI Deception***
(NeurIPS 2023; arXiv:2312.01350). *Definition.* In a structural causal game, one agent deceives another about a proposition when it intentionally causes the
other's decision, the other believes the proposition and it is false, and the first does not believe it; belief is read from how an agent would act on
observing the proposition, and intention by a counterfactual test on the agent's utility (work 3). *Needs:* the causal game with both utilities and a
common, correct prior; a reference set of alternative policies. *Against the statement.* Its intention clause makes the paper's side-effect example no
deception; the statement charges a forecast side effect (Remark 1). Its example of deception by not revealing is, for the statement, uncharged against "he
refrains" and charged against "he discloses". It asks for a false belief in a proposition; the statement uses graded losses on her report and has no clause
about what he believes. The paper says it cannot treat an agent that intends to deceive under a false belief that it can; the statement's Remark 2 is the
matching gap from the other side.

**3. Francis Rhys Ward, Matt MacDermott, Francesco Belardinelli, Francesca Toni and Tom Everitt, *The Reasons that Agents Act: Intention and Instrumental
Goals*** (AAMAS 2024; arXiv:2402.07221). *Definition.* An agent intends an outcome of its policy when, were a minimal set of outcomes containing it
guaranteed in a minimal set of settings, some alternative policy would do at least as well by the agent's own utility: the outcome is among the reasons for
the choice. The graphical criterion coincides with that of an instrumental control incentive. *Needs:* the agent's subjective causal model, its utility, a
reference set of alternative policies; one decision. *Against the statement.* On the paper's side-effect examples the outcome is not intended; the
statement's constraint does not ask. This is the formal intention condition the mistake account would need for "tries to"; the statement replaces it by his
forecast and says so (§4).

**4. Sebastian Farquhar, Ryan Carey and Tom Everitt, *Path-Specific Objectives for Safer Agent Incentives*** (AAAI 2022; arXiv:2204.10018). *Definition.* A
part of the state is declared delicate (hard to specify a reward for, and vulnerable to motivated action); the agent is trained on the path-specific effect
of its action on utility along the paths that avoid that part, which equals evaluating it with the delicate part set to the value it would have had under a
default action or baseline policy. The agent then has no instrumental control incentive over the delicate part. *Needs:* a causal influence diagram, the
split of the state, a default action or policy. *Against the statement.* The baseline policy plays the part of the reference. The paper removes an incentive
and permits side effects (in its gridworld the agent still uses the short path when the person has fallen in the river by accident, and nothing forbids an
unmotivated push); the statement constrains the forecast effect whatever the incentive. The paper's guarantee is about the objective, and holds with an
exact causal model; the statement's Theorem A is about realised outcomes on sampled stretches and assumes no model of her.

**5. Micah Carroll, Alan Chan, Henry Ashton and David Krueger, *Characterizing Manipulation from AI Systems*** (EAAMO 2023; arXiv:2303.09387, version 3).
*Content.* Four axes on which notions of manipulation differ: the incentive the system has to change a person, its intent, the covertness of the influence,
and harm. The version read gives no formal definition and states the difficulty of including each axis; a definition quoted in the listing's abstract ("acts
as if it were pursuing an incentive to change a human intentionally and covertly") is not in that version's text. *Against the statement.* The statement
uses none of the four as such: it has a forecast in place of incentive and intent, no covertness clause, and a comparative loss against a declared reference
in place of harm. On the paper's example of true facts chosen to deter, the statement's verdict turns on whether he forecasts a protected judgment of hers
to be worse than under the reference, and on which reference.

**6. Micah Carroll, Anca Dragan, Stuart Russell and Dylan Hadfield-Menell, *Estimating and Penalizing Induced Preference Shifts in Recommender Systems***
(ICML 2022, PMLR 162; arXiv:2204.11966). *Definition.* The paper does not say which preference shifts are bad; it names shifts it trusts (the user's initial
preferences, and the preferences the user would have under a random recommender, standing in for an unattainable "natural" evolution) and penalises a policy
by how far the preferences it induces are from those, as estimated by a learned model of preference dynamics. *Needs:* that learned model, a baseline
policy, an engagement function. *Against the statement.* The baseline policy is a reference in the statement's sense. The paper's object is her preferences,
which the statement brackets (§10); its penalty is a price in the objective, where the statement's charge is a limit on what may be sent; and its
counterfactual is computed in a model, where the statement's is sampled.

**7. Ryan Carey and Tom Everitt, *Human Control: Definitions and Algorithms*** (UAI 2023; arXiv:2305.19861). *Definition.* A policy is shutdown instructable
when it always obeys a shutdown request, ensures the human is vigilant (requests shutdown whenever that is better by the human's own utility given what the
human knows), and is cautious; the paper relates this to shutdown alignment and to non-obstruction. *Needs:* a causal model containing the human's utility
and request policy. *Against the statement.* The paper states that instructability leaves room for manipulation offset by beneficial acts; it is defined on
behaviour and consequences. Vigilance is a condition on her decisions against her utility; the statement assumes no utility of hers and compares her
judgments under his messages with those under the reference. In the paper's running example the policy that manipulates and then infers her values is
shutdown aligned; the statement would charge the manipulating step where it is forecast to worsen a protected judgment, whatever follows. This is the
nearest formal work to the composition the line intends (corrigibility with non-manipulation).

**8. *User Tampering in Reinforcement Learning Recommender Systems*** (arXiv:2109.04083, first posted 2021, listed under Charles Evans and Atoosa
Kasirzadeh; published at AIES 2023, DOI 10.1145/3600211.3604669, with the authors in the order Kasirzadeh, Evans). *Definition.* User tampering is learnable
when the algorithm has an instrumental goal to affect the user's preference variables; it is exploited when the learned policy differs somewhere from the
policy the same learning process would have produced in a world where its actions have no causal link to the user's later preferences. *Needs:* a causal
influence diagram of the recommendation process; for the second definition, the counterfactual learned policy. *Against the statement.* The comparison is
between two learned policies; the statement compares two messages at the same history. Its object is preferences; in its polarisation example the statement
is silent unless a protected judgment is worsened.

**9. Emir Kamenica and Matthew Gentzkow, *Bayesian Persuasion*** (American Economic Review 101(6), 2011, 2590–2615; DOI 10.1257/aer.101.6.2590). *Result.* A
sender who commits to a signal about a state, facing a Bayesian receiver who knows the signal, can induce any distribution of posteriors whose mean is the
prior, and the sender's best value is the concave closure of the sender's payoff as a function of the receiver's posterior, at the prior. *Needs:* a common
prior, commitment, both utilities. *Against the statement.* It is not a definition of a wrong; it is the standard model of steering by selective truth. In
its example (a prosecutor, prior $0.3$ of guilt, conviction in $60\%$ of cases under the optimal signal against $30\%$ under full information) the receiver
is better informed than with no signal: the statement does not charge it against "he refrains" and charges it against "he discloses" (`STATEMENT.md` §8, the
same structure with other numbers).

**10. Atulya Jain and Vianney Perchet, *Calibrated Forecasting and Persuasion*** (arXiv:2406.15680, first posted 2024, the version read is the third, of
2026; an extended abstract at EC 2024). *Result.* A sender whose forecasts must pass a calibration test, facing a receiver with no prior who acts on
forecasts that pass, can implement in the long run exactly the forecast distributions that are mean-preserving contractions of the distribution of truthful
forecasts, and for a stationary ergodic process attains the Bayesian persuasion value; against a mean-based learner the sender guarantees at least that.
*Needs:* a state process the sender knows, a calibration test with vanishing margins. *Against the statement.* It is the result `STATEMENT.md` §9 cites: a
receiver's calibration, by a test or by her own traders, does not stop strategic coarsening. What the statement's long-run conclusions add to calibration is
the comparison with a reference, and against "he discloses" coarsening is charged.

**Dropped.** None of the ten failed verification. Two descriptions in the dispatch were corrected: the eighth work's authors appear in different orders in
its listing and its published version, and its venue year is 2023; the published version of the fifth withdraws the definition its listing still quotes.

## 2. Side by side

| work | object protected | counterfactual | intent used | kind of guarantee |
|---|---|---|---|---|
| 1 counterfactual oracle | none: an incentive is removed | unread answer, sampled | no | best answer is the unread-world expectation |
| 2 deception | a belief in a proposition | alternative policies, in a causal game | yes | a definition; graphical criteria |
| 3 intention | none | alternative policies | defines it | a definition; graphical criteria |
| 4 path-specific objectives | a declared delicate state | default action or policy, in a causal model | no (incentive) | no control incentive over the delicate state |
| 5 characterising manipulation | none fixed | none fixed | an axis | none; a map of the options |
| 6 induced preference shifts | preferences | baseline policy, in a learned model | no | a penalty; simulation |
| 7 human control | her control over shutdown | interventions on her request | no | implications between definitions |
| 8 user tampering | preferences | a policy learned without the causal link | no (incentive) | a definition; simulation |
| 9, 10 persuasion | none | none | no | the sender's attainable value |
| the statement | declared judgments that settle | a declared reference message, sampled by a coin | no: his forecast | a constraint at each step; long-run bounds on realised losses and on decision regret |

## 3. What the statement adds, and what it lacks

*Adds.* A constraint stated on forecasts that a market supplies, with no causal model of her and no utility of hers; a randomised comparison that makes
those forecasts answerable to outcomes (the erasure device of work 1, used to test forecasts about a reference and extended by a window and a matched coin);
a measure of mistake that covers every decision on a protected question, where works 2 and 9 show that one belief or one accuracy score does not; and an
explicit statement that the wrong excluded depends on the reference, with the persuasion example of works 9 and 10 as the case that separates the two
references.

*Lacks.* An intention condition, which works 2 and 3 have and the mistake account asks for: the statement is stricter and weaker than the account in the two
directions of its §4. Any treatment of preferences or values (works 6, 8). A finite-time guarantee other than the cap on a listed event. A causal reading of
its samples without the invariance hypothesis. Composition across advisers. No formalisation of the mistake account itself was found in three searches
(terms: the account's name with "formal model"; the author's name with "formalization" and "game theory"; "formalizing manipulation" with "mistake" and
"decision-theoretic"); that is a thin basis for a claim of absence, and philosophy indexes were not searched.
