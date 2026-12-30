# The formal work nearest to the decomposition theorem

**Standing.** A reading note; it proves nothing. "The page" is `STATEMENT.md`, whose statements are cited by the names it gives them; their proofs are in
`PROOFS.md`. Works 1 to 11 were read on 2026-12-29 by a reading subagent of this round, which reported for each what it opened; works 12 to 19 on 2026-12-25,
off their arXiv abstract pages and PDFs. For each work the note says what was opened: **full** (the whole text), **sections** (every numbered result listed,
the named passages read), **listing** (a bibliographic record or abstract only). A theorem number is given only where the theorem was read; where a number
rests on another paper's citation of it, the note says so. The summaries are this round's words. Work 20 (§5) was not opened by this round; §5 says on what
its section numbers rest. Works 21 and 22 (§6), and the theorems of work 3 on quantiles and expectiles, were read on 2026-12-29 by a reading subagent off
public texts. **A statement is cited by its name; it is found on the page or, where the page no longer carries it, in `FRONTIER.md`.** Provenance `ci-only`.

## 1. The two works read in full

**1. Joel Sobel, *Lying and Deception in Games*** (Journal of Political Economy 128(3), 2020, 907–947, DOI 10.1086/704754). *Opened:* the author's manuscript
of 11 January 2019, deposited under the journal citation, **full**; a copy of the typeset article, for the numbering, which agrees (Propositions 1 to 10,
Lemmas 1 to 3).

*Setting.* A sender who **observes the state**; a receiver who holds **one posterior per message** and best-responds to it; the receiver's payoff is evaluated
by the sender **in the state the sender knows**. A message $m$ is *deceptive* given the state when its belief is a mixture of another message's belief and a
distribution giving the true state no weight (Definition 4.1), and *strongly deceptive* when another message $n$ induces a different belief lying on the
segment from the belief of $m$ to the point mass on the true state (Definition 4.2). It is *damaging* when some other message leaves the receiver better off
in the true state (Definition 7). Lemma 2: moving the receiver's belief along a segment toward the point mass on the truth weakly raises his payoff in the
true state, whatever his preferences. Lemma 3: a belief off that segment is strictly better for some preferences. Proposition 7, stated as a consequence of
the two: a message that is *influentially* deceptive (strongly deceptive, with the two beliefs' best-reply sets disjoint) is damaging; and a message damaging
for every specification of the receiver's preferences is influentially deceptive. With two states every deceptive message is strongly deceptive (§4.1). **No
message is privileged**: the comparison message is quantified existentially over the feasible messages, and §5.4 considers and rejects a benchmark at the
prior. The extensions (§8) name a sender with imperfect knowledge of the state and extend to it the definition of *lying* only; a message that reaches the
receiver with noise is replaced by the **average** of the beliefs it induces.

*Against the page.* (i) *That result:* none of the page's statements is a proposition of the paper as stated. (ii) *An adaptation:* Proposition G3 **for a
known answer and one belief per message**. There the condition "her report lies between the reference's report and the truth" is the negation, up to ties, of
"the message is strongly deceptive with the reference as the other message", and its two halves are Lemma 2 (such a message leaves every decision at least as
well) and Lemma 3 with two states (any other message leaves some decision worse). The changes: the comparison message is **fixed to a declared reference**
where the paper's is existential, so the page's guard is "not damaging against the reference" where the paper's notion is "not damaging against anything he
could have said"; decisions are the covered decisions on a grid where the paper's are all preferences on a finite action set; and the page needs no
disjointness of best replies because it asks for no strict damage. (iii) *Not in it:* a sender who holds a non-degenerate probability; evaluation by his
expectation; a message inducing a distribution of reports, kept as a distribution (the coupling form); the half "not past his probability", which has no
content when the truth is an extreme point; any reference; anything over time.

**2. Dean P. Foster and Sergiu Hart, *Proper Calibeating*** (arXiv:2605.26703; first version 26 May 2026, the version read is the third, of 12 September
2026). *Opened:* **full**, appendix included.

*Setting.* Finite states; forecasts in the simplex; **a worst case over all sequences** of states and of reference outputs, with expectations over the
learner's own randomisation only. The reference's output $b_t$, in a finite set, **is announced before the learner's forecast in every period**, and every
past state is seen. *Results.* Theorem 11: for a finite reference range and a finite grid of mesh $\delta$ there is a randomised procedure whose expected
score is at most the reference's refinement score plus $\delta+O(\sqrt{\ln t/t})$, uniformly over sequences and over all 1-bounded proper scoring rules; in
utilities (Corollary 35), best-replying to the learner's forecast earns at least what best-replying to the reference's earns, plus the reference's own regret,
less the error, for every bounded decision problem. The simple deterministic procedure (Theorem 14) achieves this only for Lipschitz rules, and Example 17
shows it failing for the rule of a decision with a threshold at $\tfrac12$: the threshold losses of the page are of the excluded kind. Proposition 21 and
Theorem 22 with Theorem 5: a forecast's regret in a decision problem, against every map from forecasts to decisions, equals its calibration score for the
induced rule, so calibration is equivalent to no regret for every bounded decision-maker.

*Against the page.* (i) *That result:* none. (ii) *An adaptation:* none is claimed. The second route to the hypothesis of the page's conditional proposition
on deference (§6) is the merged `REFVALUE.md` Theorem R, and the paper is the nearest result in the literature to it; they differ in what is assumed. The
paper constructs a procedure and proves a worst-case bound with a rate; Theorem R **assumes** of her that her market is not exploited by one comparison trader
per decision and rule, and concludes a limit with no rate, for the rounded report, with the term $H/(4G)$ in place of $\delta$. (iii) *Whether an inductor
principal meets the paper's assumptions:* not as they stand. The paper's learner sees the reference **every period**; under the page's design she sees his
price on the reference stretches only, a randomly selected set that may have density zero. Coding "not shown" as one more reference value gives, by the
paper's theorems, calibration within that bin and no comparison with the forecasts not shown. The step from the sampled stretches to his messages is the
page's own (Theorem B with the balance of his price between the samples), and it is not in the paper. Theorem R is therefore the statement used.

## 2. The representation and the informativeness order (classical)

**3. The mixture representation of proper scoring rules for a binary event.** The regret of a decision taken by best response to a probability is a
non-negative mixture of cost-weighted threshold losses. Andreas Buja, Werner Stuetzle and Yi Shen, *Loss Functions for Binary Class Probability Estimation and
Classification: Structure and Applications* (manuscript, 3 November 2005; **sections**): the loss $L_c(y\mid q)=y(1-c)\mathbf 1[q\le c]+(1-y)c\,\mathbf
1[q>c]$, and their Theorem 1′, that the proper scoring rules of their Theorem 1 are the mixtures $\int L_c\,\omega(dc)$; they attribute the result to Shuford,
Albert and Massengill, to Savage and to Schervish. $L_c$ at $c=\tfrac iG$ is the page's $\lambda_{i,t}$ at $t=\tfrac iG$; the page's family with the threshold
and the price separate is not in the manuscript. Werner Ehm, Tilmann Gneiting, Alexander Jordan and Fabian Krüger, *Of quantiles and expectiles: consistent
scoring functions, Choquet representations and forecast rankings* (Journal of the Royal Statistical Society B 78(3), 2016, 505–562; arXiv:1503.08195, second
version, **sections**): Theorems 1a and 1b give the mixture representation for quantiles and expectiles; the binary case is its specialisation in §2.2,
equations (13) and (14), with the elementary score $\theta$ if $y=0,\ p>\theta$ and $1-\theta$ if $y=1,\ p\le\theta$; §2.3 reads an elementary score as the
regret, against an oracle who knows the outcome, of a bettor who enters a bet exactly when the forecast exceeds a threshold; Corollaries 1a and 1b: dominance
under every elementary score gives dominance under every consistent score. *Listings only, texts not opened:* Emir Shuford, Arthur Albert and Edward
Massengill, *Admissible probability measurement procedures* (Psychometrika 31(2), 1966, 125–145); Leonard Savage, *Elicitation of Personal Probabilities and
Expectations* (Journal of the American Statistical Association 66(336), 1971, 783–801); Mark Schervish, *A General Method for Comparing Probability Assessors*
(Annals of Statistics 17(4), 1989, 1856–1879), whose Theorem 4.2 is described by Buja, Stuetzle and Shen as the integral representation with its converse; the
theorem was not read. *Against the page:* Lemma 0 is this representation on a grid (merged as `TRUST.md` Lemma T1, in Lean), and Proposition G1's first half
follows from it as Ehm and co-authors' corollary does. *For a quantity* (Ehm and co-authors, §§2.1 to 2.3 and 3.2 of the second arXiv version, read in full on
2026-12-29). Theorem 1a, equations (9), (10): a consistent scoring function for the $\alpha$-quantile is a mixture $\int S^Q_{\alpha,\theta}\,dH(\theta)$ of
the elementary scores $S^Q_{\alpha,\theta}(x,y)=(\mathbf 1(y<x)-\alpha)(\mathbf 1(\theta<x)-\mathbf 1(\theta<y))$, equal to $1-\alpha$ if $y\le\theta<x$,
$\alpha$ if $x\le\theta<y$, and $0$ otherwise. Theorem 1b, equations (11), (12): the same for the $\alpha$-expectile with $S^E_{\alpha,\theta}$ equal to
$(1-\alpha)|y-\theta|$ if $y\le\theta<x$, $\alpha|y-\theta|$ if $x\le\theta<y$, and $0$ otherwise; the mean is the level $\tfrac12$, and the binary score is
twice it (equations (13), (14)). §2.3 reads the expectile score as the regret, against an oracle, of an investor who pays $\theta$ for a payoff $y$ exactly
when the forecast exceeds $\theta$, the mean being the case of equal tax rates on gains and losses. The outcome ranges over the reals; the classes are those
generated by a non-decreasing, respectively convex, function, which the paper identifies "for all practical purposes" with the regular consistent scores;
Corollaries 1a and 1b are stated as sufficient conditions. *Against `FRONTIER.md` §3:* the representation for a mean with finitely many acts is Theorem 1b at
level $\tfrac12$ with a measure of finite support, $S_\theta=2S^E_{1/2,\theta}$, and its reading as a bet is §2.3's; the quantile reduction to a yes-or-no
question is the round's, from the formula of Theorem 1a, for the lower quantile of one coherent belief. The use on a declared finite set of thresholds, with a
reference and a guard, and the form at his information, are not in the paper.

**4. Dominance for calibrated forecasts is the convex order.** Fabian Krüger and Johanna Ziegel, *Generic Conditions for Forecast Dominance* (Journal of
Business & Economic Statistics 39(4), 2021, 972–983; arXiv:1805.09902, fourth version, **sections**). Theorem 3.1: for two auto-calibrated forecasts of a
mean, one dominates the other under every consistent scoring function if and only if it is greater in convex order. They state that for a binary outcome and
finitely many forecast values this coincides with Theorem 1 of Morris DeGroot and Stephen Fienberg, *The Comparison and Evaluation of Forecasters* (The
Statistician 32(1/2), 1983, from page 12; **listing**, text not opened). *Against the page:* the calibrated corollary to Proposition G1 (`FRONTIER.md` §5) is
Theorem 3.1 for a binary outcome on a grid. That the convex order of posterior means is Blackwell's order of experiments for a binary state with a common
prior is not stated in one place in anything opened; the nearest is Lemma C.2 of the first version of work 6 (a mean-preserving contraction is a garbling with
the same mean). The page says "at least as informative" and gives the convex order as its definition.

**5. Emir Kamenica and Matthew Gentzkow, *Bayesian Persuasion*** (American Economic Review 101(6), 2011, 2590–2615; **sections**). The sender's value is the
concave closure of his payoff as a function of the receiver's posterior, at the prior (Corollary 2). Remark 1 and an unnumbered sentence of §III: if that
payoff is convex full disclosure is optimal, if concave no disclosure is. §IV orders preferences by alignment. *Against the page:* these are sufficient
conditions on the sender's indirect payoff for a given receiver; Theorem I1 is a characterisation, for one decision, of the expected objectives with no
incentive to harm it, and Theorem I2 concerns all decisions at once.

**6. Atulya Jain and Vianney Perchet, *Calibrated Forecasting and Persuasion*** (arXiv:2406.15680; **sections** of its three versions). A sender whose
forecasts must pass a calibration test can induce exactly the long-run forecast distributions that are mean-preserving contractions of the truthful ones:
Lemma 3.2 **of the first version** (June 2024), which is Lemma 1 of the second and third, the third with an added assumption and a converse for finite
support. *Against the page:* it is why a calibrated principal is no protection (the persuasion instance of the page's §6); the dispatch's "Lemma 3.2" is the
first version's number.

**7. Robert Kleinberg, Renato Paes Leme, Jon Schneider and Yifeng Teng, *U-Calibration: Forecasting for an Unknown Agent*** (arXiv:2307.00168, 2023;
**sections**). A forecaster's U-calibration error is the largest regret, against the best fixed action, of an agent who best-responds to the forecasts, over
bounded proper scoring rules; it is within a factor two of the same supremum over V-shaped rules (Theorem 8, by the threshold decomposition), and at most four
times the calibration error (Theorem 6); calibration is sufficient for it and not necessary (Lemma 7). *Against the page:* the aggregate clause of
`FRONTIER.md` §5 (pooled calibration bounds her regret by the best fixed act's) is Theorem 6's kind of statement, exact in the limit.

**8. Alexander Frankel, *Aligned Delegation*** (American Economic Review 104(1), 2014, 66–83; **listing**) and **9. Shota Ichihashi, *Limiting Sender's
information in Bayesian persuasion*** (Games and Economic Behavior 117, 2019, 276–288; working-paper abstract and list of results). Frankel: against an agent
of unknown preferences, max-min optimal mechanisms make every type act as if aligned. Ichihashi: the receiver-optimal cap on what a sender of one given
objective may learn. *Against the page:* both restrict an agent for the principal's sake; Proposition G2 differs in asking that **every** maximiser of
**every** objective leave **every** covered decision no worse than a reference, and its answer is a set of messages.

**10. Searches for prior statements of the page's new results** (eleven queries, generic terms). For Theorems I1 and I2: nothing; the nearest are work 5,
Sobel's Proposition 9 (in an equilibrium of a common-interest game the message is not damaging: sufficiency), and Emiliano Catonini and Sergey Stepanov, *On
the optimality of full disclosure* (arXiv:2202.07944; **listing**). For Proposition G2: nothing; the nearest are work 8 and Ricardo Alonso, Tan Gan and Ju Hu,
*Robust Delegation* (CEPR Discussion Paper 21382, 2026; **listing**). For the coupling form of Proposition G3: nothing; the nearest are Sobel's §§8.1 and 8.2
and the coupling in work 4. The absence is of evidence only.

**11. Did not check out, of the dispatch's listings.** Sobel's Proposition 7 is for influential deception; "strongly deceptive if and only if damaging for
every specification of her preferences" is the paper's own loose paraphrase in §5.4 (work 1). "Lemma 3.2" of work 6 is a first-version number. Schervish's
Theorem 4.2, DeGroot and Fienberg's paper, Savage's and Shuford, Albert and Massengill's were verified as bibliographic records and not opened. Buja, Stuetzle
and Shen is a manuscript, not a journal article. Kamenica and Gentzkow's convexity statement is a remark and an unnumbered sentence. "Calibration is
equivalent to no regret for every decision-maker" is Foster and Hart's statement, under regret against every map from forecasts to decisions; under regret
against the best fixed action (work 7) calibration is not necessary. Nothing was dropped as non-existent.

## 3. Formal work on manipulation, deception and incentives in AI safety

**12. Stuart Armstrong and Xavier O'Rorke, *Good and safe uses of AI Oracles*** (arXiv:1711.05541). An oracle rewarded only on randomly chosen episodes in
which nobody reads its answer has no incentive to steer through a read answer. The unread episodes are the nearest ancestor of the reference stretches. There
they remove an incentive; here the incentive is left in place (line I), the messages are constrained by forecasts (line III), and the stretches make the
forecasts answerable to outcomes (line IV).

**13. Francis Rhys Ward, Francesco Belardinelli, Francesca Toni and Tom Everitt, *Honesty Is the Best Policy: Defining and Mitigating AI Deception*** (NeurIPS
2023; arXiv:2312.01350), and **14. Ward, Matt MacDermott, Belardinelli, Toni and Everitt, *The Reasons that Agents Act: Intention and Instrumental Goals***
(AAMAS 2024; arXiv:2402.07221). Deception as intentionally causing a false belief one does not share, in a structural causal game, with intention defined by a
counterfactual test on the agent's utility. The page has no intention clause (its §7: no notion of purpose); it quantifies over his objectives, where these
works read the wrong off one given objective.

**15. Sebastian Farquhar, Ryan Carey and Tom Everitt, *Path-Specific Objectives for Safer Agent Incentives*** (AAAI 2022; arXiv:2204.10018). Training on the
effect of an action along paths that avoid a declared delicate part of the state, evaluated with that part at its value under a baseline policy, removes the
instrumental incentive to control it. This is removal of the incentive at its source, by changing the objective, with an exact causal model; line I says how
far an objective must be changed for the incentive to be absent (to her payoff, or to a constant), and line III removes the practice with the objective left
alone.

**16. Micah Carroll, Alan Chan, Henry Ashton and David Krueger, *Characterizing Manipulation from AI Systems*** (EAAMO 2023; arXiv:2303.09387). Four axes on
which notions of manipulation differ: incentive, intent, covertness, harm. The page's four lines use the first and the fourth, each as a defined quantity:
incentive as a property of an objective on laws, harm as regret in a covered decision against a reference.

**17. Micah Carroll, Anca Dragan, Stuart Russell and Dylan Hadfield-Menell, *Estimating and Penalizing Induced Preference Shifts in Recommender Systems***
(ICML 2022; arXiv:2204.11966) and **18. *User Tampering in Reinforcement Learning Recommender Systems*** (arXiv:2109.04083, Charles Evans and Atoosa
Kasirzadeh; AIES 2023). A penalty on, and a definition of, induced shifts of preference against a baseline policy. Their object is her preferences, which the
page leaves outside.

**19. Ryan Carey and Tom Everitt, *Human Control: Definitions and Algorithms*** (UAI 2023; arXiv:2305.19861). Shutdown instructability: obedience to a
shutdown request, vigilance of the human, caution. The paper notes that this leaves room for manipulation offset by beneficial acts. The conditional
proposition of the page's §6 is its tie to that programme: on protected decisions whose state is observed whatever she does, deferring to her costs nothing
against deciding by a rule of his published number, given a hypothesis about her; it bounds no single decision, a shutdown decision included (item 215).

## 4. The page's statements, classified

"Adaptation": a known result in another setting, with the changes named. "New here": not found in the reading; "(elementary)" where short. "Merged": proved in
an earlier round of this line.

| statement of the page | class | basis |
|---|---|---|
| Lemma 0, the representation by cell bets | classical; merged, in Lean | work 3; `TRUST.md` Lemma T1 |
| Proposition G1, zero charge iff no covered decision forecast worse | adaptation | Ehm and co-authors, §2.3 and Corollary 1b, with a reference and a grid |
| its corollary for calibrated reports: the convex order | classical | work 4, Theorem 3.1 |
| Proposition G2, the admitted set is the largest safe menu | new here (elementary) | an observation; nearest works 8, 9 |
| Proposition G3 for a known answer and one belief per message | adaptation | Sobel, Definition 4.2, Lemmas 2 and 3 |
| Proposition G3 in general, with the coupling form | new here (elementary) | nothing found |
| Proposition G4, the guard beforehand against the guard when he sends | new here (elementary) | Jensen's inequality |
| Theorem I1, one decision: no incentive iff her payoff up to constants | new here (elementary) | nothing found; nearest work 5 |
| Theorem I2, every decision: a continuous harmless objective is constant | new here (elementary) | nothing found |
| Proposition II, a learner harms iff every maximiser is harmful | new here (elementary) | folklore in kind; no listing found |
| its aggregate clause for a calibrated principal | classical | work 7, Theorem 6; work 2, Theorem 22 |
| Theorems A and B | merged | `STATEMENT.md` §4.IV |
| Proposition L, what the samples speak for | new here (elementary) | on the merged balance theorem |
| Proposition Am, the amendment rule | new here (elementary) | on the merged lemma and balance theorem |
| Proposition V, deference costs nothing, conditionally | new here | an assembly of Theorem B, a hypothesis about her and balance; the hypothesis by Lemma 2 or by `REFVALUE.md` Theorem R; nearest work 2 |
| Proposition D, belief, execution and a third term | merged identities; the reading of the third term new here (elementary) | `GUARDS.md` Lemma S, Proposition P |
| Proposition Inv, invariance to the analysis, and its second form | new here (elementary) | three queries in generic terms on 2026-12-29 found no formal statement of it (the absence is of evidence only); its subject is work 20's neutrality between two accounts of acting against judgment |
| what a narrower family protects (`FRONTIER.md` §3) | new here (elementary) | Farkas's lemma; nearest work 3's Corollary 1b |
| Lemma 1, securities right on average for actions taken | merged, in Lean | `CalledOffBet.Bet.unbiased`; in kind, work 21's unbiasedness from feedback |
| Lemma 2 (`FRONTIER.md` §1), with exploration no fixed act does better on a class her traders pick out | new here (elementary), under (Fix) and a hypothesis that is not derived | no proved public statement found (work 22); nearest in Lean `InductorUseful.Explorer.useful` |
| linearity of expectations in the limit (`FRONTIER.md` §4) | cited | work 21, Theorem 4.8.4 |
| Corollary I1′, her payoff and her opportunity | new here (elementary) | from Theorem I1 and the definition of an incentive |
| Proposition II′, the forecast worsening is the realised worsening | new here (elementary) | Lemma 1 and the merged balance theorem |
| comparative strengths (`FRONTIER.md` §2) | new here (elementary); (ii) cited | the two-inductor notes, with their own standing |
| her action values against her belief; arbitrage on average (`FRONTIER.md` §1) | new here (elementary) | Lemma 1 for her conditional price |
| the representation for a mean (`FRONTIER.md` §3) | classical | work 3, Theorem 1b at level one half |
| the quantile reduction (`FRONTIER.md` §3) | new here (elementary) | from work 3, Theorem 1a's formula |

## 5. The mistake account: the sections behind the page's §5

**20. Robert Noggle, *Manipulation: Its Nature, Mechanisms, and Moral Status*** (Oxford University Press, 2025). *Opened:* **not by this round.** The section
numbers and titles below, and what is said of their content, are as the dispatch of the second follow-up gives them
(`prompts/2026-12-25-nonmanipulation-statement/PROMPT-followup-2.md` §3), where the dispatching session reports having checked them against the published book
at first hand; the executor verified none of them. The dispatch lists the sections and the contents separately: **the pairing of a section with a row is this
round's inference from the titles.** The wording is this round's; no case of the book is restated here or on the page.

| sections | what the page takes from them | where on the page |
|---|---|---|
| §4.5 "A Puzzle about Manipulative Pressure"; §4.9 "Is Non-Optimalizing Pressure Always Manipulative?" | pressure of the manipulative kind does not make the solicited act her best option; an incentive that does is coercion or bargaining; the pressure works when she responds to an incentive as though it were larger than its true magnitude, which her own utility fixes | §5, the second form and the line between coercion and pressure; her declared payoff as an input (§§3, 7) |
| §4.7 "Accommodating Two Accounts of Akrasia"; §7.9 "Akratic Mistakes" | such a response may come about by a temporary, mistaken change of judgment or by an act against a judgment she keeps; the account is neutral between the two, which are hard to tell apart even for her, and counts that an advantage over an account of induced faulty mental states only | §5, Proposition Inv and the second form |
| §4.8 "Paternalistic Manipulative Pressure" | pressure that leads her to act against a mistaken judgment, and so to choose better, is still manipulation | §5, the inverse case: it passes on the regret coordinate and is charged on the execution coordinate, which is protected by default, where the occasion is recorded as an act against her read judgment |
| §5.6 "Manipulating versus Acting Manipulatively"; §6.2 "Defining 'Acting Manipulatively'"; §6.4 "Defining 'Manipulated'" | to act manipulatively is to try to influence her by causing what is, from his perspective, a mistake; she has been manipulated when it really is a mistake, she makes it, and it has the intended effect | §7, against the account's own definitions |
| §6.3 "Indirect Manipulation and Pre-existing Mistakes" | a statement that is no mistake, used to set off a mistake she already has, counts | not on the page; the guard charges it through the protected coordinate it worsens |
| §7.6 "Mistakes of Attention and Weighting" | mistakes of attention and of weighting are measured against what matters to the decision at hand | not on the page; covered only through a protected coordinate |

*Against the page.* (i) *That result:* none; the book states no theorem. (ii) *An adaptation:* none is claimed. (iii) *Not in it:* the three-term identity;
the condition (NI) under which the two descriptions of an occasion of pressure are charged alike, and the instances in which they are not; the execution gap
as the line between coercion and pressure; the placing of the "by" in his objective. The page's object has no "tries to" (its §7).

## 6. Expected values of logically uncertain variables, and choosing by them with exploration

**21. Scott Garrabrant, Tsvi Benson-Tilsen, Andrew Critch, Nate Soares and Jessica Taylor, *Logical Induction*** (arXiv:1609.03543, fifth version, 7 December
2020). *Opened:* **sections** (§§4.3, 4.7, 4.8, 4.12, 7; a keyword search of the whole text). Definition 4.8.1: a logically uncertain variable is a formula
that provably defines a unique value. Definition 4.8.2: its expectation at precision $k$ under a valuation is $\sum_{i<k}\tfrac1k$ times the value of
"$X>\tfrac ik$", with $\mathbb E_n$ the day-$n$ prices at precision $n$. Theorem 4.8.4 (linearity of expectation): for bounded coefficient sequences generable
from prices and efficiently computable sequences of variables with $Z_n=a_nX_n+b_nY_n$ provable, $a_n\mathbb E_n(X_n)+b_n\mathbb E_n(Y_n)-\mathbb
E_n(Z_n)\to0$; asymptotic only. Theorems 4.8.15 and 4.8.16 (expectation unbiasedness, recurring and from feedback): the average of expectation less value,
weighted by a divergent weighting generable from prices, has $0$ as a limit point, and tends to $0$ when the values are computable along a deferral function.
The fifth version's statements of the two carry slips that the sentence versions (Theorems 4.3.6, 4.3.8) do not. §4.7 defines conditional probability only;
**no conditional expectation of a variable given an event or an action is defined, the word "exploration" does not occur, and the paper says its algorithm is
not a decision-making algorithm** (§7 lists decision rationality as open). *Against the page:* the page's unconditional security is Definition 4.8.2 (in the
pinned library, `LogicalInduction.LUV.expect`); the cited linearity statement of `FRONTIER.md` §4 is Theorem 4.8.4; Lemma 1 is of the kind of Theorem 4.8.16
with the weighting the indicator of a recorded condition, proved in the merged Lean for a floored ratio of prices and an arbitrary price history, which the
paper does not treat. Conditional securities given an action, and everything about choosing, are not in the paper.

**22. Choosing by conditional expected value with exploration: the public sources.** No proved public statement was found that such an agent's average reward
is at least that of each fixed action. *Opened in full:* Scott Garrabrant, *Two Major Obstacles for Logical Inductor Decision Theory* (17 April 2017,
`lesswrong.com/posts/5bd75cc58225bf06703753d4`): an agent that takes the action with the highest expected utility conditional on the action, exploring when
its own probability of an action is below a fixed $\varepsilon$; asserted without proof, for one two-action problem, that it takes the better action all but
an $\varepsilon$ share of the time; and two failures, where the reward depends on the market's probability of the agent's action (the market cannot tell
whether she will explore) and against an imitator. Diffractor, *Asymptotic Decision Theory (Improved Writeup)* (27 September 2018,
`lesswrong.com/posts/yXCvYqTZCsfN7WRrg`): a dominance notion in averages, with no exploration; its one proved theorem is about the agent's expectation of its
own utility; it reports the optimality theorem of the original 2016 paper wrong and leaves optimality a conjecture. Tsvi Benson-Tilsen, *Training Garrabrant
inductors to predict counterfactuals* (27 October 2016): per-action belief states, no exploration, no theorem. *Body opened:* Abram Demski, *Comparing LICDT
and LIEDT* (21 October 2017, `alignmentforum.org/posts/5bd75cc58225bf06703754ba`): exploration on a self-referential pseudorandom sentence gives each action a
limiting frequency of at least $\varepsilon$ over the number of actions; theorems there are negative (Newcomb's problem against an equally powerful
predictor); it defines a **fair decision problem**, in which the limiting expectations per action do not differ between an explored and a chosen action. *Main
text opened:* Caspar Oesterheld, Abram Demski and Vincent Conitzer, *A Theory of Bounded Inductive Rationality* (arXiv:2307.05068; TARK 2023): not
expected-value maximisation; an agent with estimates that do not overestimate and that covers each hypothesis in a class; Theorem 3: if an efficiently
identifiable option guarantees at least $L_t$ when taken, the agent's average reward is in the limit at least the average of $L_t$; comparisons are with what
hypotheses promise for options actually taken, not with counterfactual rewards, and its §8 notes that no-regret against fixed actions needs independent
randomisation. *Body opened:* "berns", *Deconfusing Corrigibility* (17 October 2026, `lesswrong.com/posts/f8R3B2zqqTJZjSAsm`), the public text of the merged
`DeconfusingCorrigibility.lean`: an agent maximising an inductor's estimate over a menu that always holds an authority-respecting alternative, with estimates
unbiased from feedback, has a bounded long-run violation rate and a realised average score at least its own estimate of any available sequence; with
exploration steps the bounds degrade by their share and are unchanged at density zero. *Against the page:* (i) *that result:* none. (ii) *An adaptation:* none
claimed. (iii) Lemma 2 differs from each: it compares realised rewards with those of a fixed act, class by class, with an outside draw at a constant rate on
the class, and it assumes (Fix), which is the fairness condition of Demski's post stated for one history and which excludes exactly Garrabrant's first
failure. Its hypothesis (N2), in either form, is not derived, and nothing is claimed in plain averages at a vanishing rate (`FRONTIER.md` §1; item 219).
