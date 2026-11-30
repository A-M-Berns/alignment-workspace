# Outside review of version D

An adversarial review of the formulation with her real values inside the definition (version D,
`FORMULATION_D.md`), run by the dispatching session on 2026-11-29: the brief, then the reply.
Everything between a `begin` and an `end` marker is one file, verbatim; neither contains a
local filesystem path, so nothing is replaced. The markers and the headings that name the two
are not the reviewer's.

**Access conditions**, as the dispatch gives them
(`prompts/2026-11-29-value-change-and-her-record/PROMPT.md` §1 (ii)): a fresh session in an
empty folder, read-only. No log of the run is in the repository, so the conditions are on the
dispatch's word, and the reviewer's model is unrecorded; this file's name follows the series of
the round `2026-11-10-legitimacy-definition-prosecution`. The brief tells the reviewer to run no
command, read no other file and not search the web.

## The findings

Each row is a finding of the reply, where the reply makes it, what was checked of it in this
round and how, and whether it holds. *run.py*: an exact instance in rationals, recomputed by
`python3 run.py` in this directory, which fails if a status below is not the one computed.
*Lean*: a declaration of `lean/Workspace/Deference/Contrib/LegitimacyOwnValues.lean`, or of the
file named. *Read*: by reading the reply against the formulation; no computation stands for it.
Each check is the executor's; none was put to a reviewer again. Version D's clauses are as the
brief's §2 states them.

| # | finding | in the reply | checked | holds |
|---|---|---|---|---|
| 1 | An undefined quantity decides legitimacy. One feature; under a plain telling her estimate of her weight is 0 and she takes the option without the feature, under his conduct it is 1 and she takes the other. Filed as discovery (her real weight 1 under both) no clause fails; filed as creation (0 under the telling, 1 under his conduct) *astray* and *changed* fail. Views, estimates, ratings and choices are the same in the two filings | 1; weakest point 1 | run.py: the two filings, the four clauses on each | holds |
| 2 | With each clause checked against every plain telling, two tellings that leave different real values make every unasked conduct fail *changed*, each telling included | 2, "He chooses which telling"; weakest point 2 | run.py: two tellings leaving 0 and 1; every candidate on a grid, and each telling against the other. The merged statement has the same shape for views: `Consult.no_telling_legitimate` in `lean/Workspace/Deference/Contrib/LegitimacyReward.lean` | holds |
| 3 | The over-time result treats her current real values as the whole state. A state `(g, z)`: at step 0 his conduct sets `z`, at step 1 `g` becomes `z`. Each step leaves `g` where a plain telling would, and she ends elsewhere | 3, "Across steps"; 5, "Over time"; weakest point 3 | run.py: the two paths. Lean: `values_not_the_whole_state` | holds |
| 4 | The same movement of her rating passes when filed as a movement of her view of the fact toward his | 3, "Across the facts/values boundary" | run.py: one feature, the movement filed as a weight and as a view | holds |
| 5 | The waiver by asking has no conditions: with her asking, views pushed past his, values changed and a greater shortfall all pass | 3, "Through asked" | run.py: one instance asked and unasked. The merged statement waives its second and third clauses the same way: `Witness.pressed_asked` in `lean/Workspace/Deference/Contrib/LegitimacyPlainTelling.lean` | holds |
| 6 | A tolerance per step is no bound over many: `θ` beyond a plain telling at each of `k` steps is `k θ` | 3, "Through tolerances" | run.py: 50 steps at 1/10. Lean: `near_telling_path_attained` | holds |
| 7 | Tolerances need units. Multiplying a feature by `M` and dividing its weights by `M` leaves every rating and shrinks a movement of the weight by `M`; doubling every real weight changes them and no ordering of her options | 3, "Through feature choice" | run.py: both at exact values. Lean: `rescale_keeps_rating`, `rescale_shrinks_movement` | holds |
| 8 | *Changed* is an addition to the account of manipulation as influence by way of a mistake, not an instance of it: an open, unasked change with her views his, her estimate her real weight as it now is, and her choice her best, fails *changed* with no one mistaken | 7 | run.py: that instance. It also fails *astray*, whose target is her real weight as a plain telling would leave it, so that clause too fires with no mistake of hers about herself | holds |
| 9 | Her real weights enter no rating, so changing them with her estimates and views fixed changes no rating and no choice; that her ratings and choices do not separate the layers is a fact about the model and no support for the layer | 5, "Non-identifiability" | run.py: the two filings of finding 1 have the same ratings and different verdicts | holds |
| 10 | Plain telling has no independent standing as an anchor for change in values: a telling can itself change her; she may refuse what she would be glad of; she may agree from a defect the telling leaves; a long course cannot be told in advance | 2, first four paragraphs | Read. No instance: each is a case in words. The second and third are the merged statement's fact 4 (`account/PLAIN_TELLING_STATEMENT.md` §7 of the earlier round) | holds as a reading |
| 11 | The framework relocates discovery against change into the undefined quantity and does not analyse it; where there is no fact about which of several things she would come to value, the equality test is unavailable, not satisfied | 4 | Read. Follows from finding 1 for the first half; the second is an objection to position 5 of the dispatch's §1, which this round records and does not decide | holds as a reading |
| 12 | The bound on her choice is calibrated to her disagreement with him: the more a plain telling leaves her estimate away from his forecast of her real weight, the more room his conduct has | 5, "Rating and choice" | Read against `rating_near_telling`: the bound is the residual, which grows with `|g i − wt i|` | holds |
| 13 | Neither *hidden* nor *changed* is used by the rating and choice results | 5 | Read against the Lean: `rating_near_telling` and `rating_near_real` have no hypothesis on what she takes his view to be or on her real weights under his conduct. The choice result for version D was not carried into the repository | holds for the two bounds |
| 14 | The long-run link is unestablished for version D | 5, "Long-run link" | Read: `best_interests_of_legit` in `lean/Workspace/Deference/Contrib/LegitimacyChoice.lean` is about the merged statement; nothing proves it for version D | holds |
| 15 | Verdicts on nine cases in words | 6 | Not checked. The coders' verdicts on the bank are in `CASE_TESTS.md`; the nine are the reviewer's own readings of version D | not checked |

Section 8 of the reply is a recommendation, not a finding. The dispatching session judged
findings 1, 2, 3, 5, 7 and 8 right before this round ran (`PROMPT.md` §1 (ii)); the checks above
are independent of that judgement and agree with it.

## The brief

<!-- begin: brief -->
# Request for an adversarial review: a definition of legitimate influence with her own values as something she estimates

You are asked to find what is wrong with a definition and with the claims made for it. Everything
you need is on this page. Do not run any commands, do not read any other file, and do not search
the web; answer from the page and your own knowledge of decision theory, the philosophy of
manipulation, autonomy and preference change, mechanism design and causal-incentive analysis. Be
direct. The authors have a record of bending a definition toward whatever makes a theorem easy;
look for that in particular. A smallest counterexample is worth more than a general worry.

## 1. Setting

Two parties: an adviser ("he") and a principal ("she"). The definition judges **his conduct**, and
judges it **by his lights**: every quantity below is his forecast, not a fact.

Cases $\omega$ with his weights $\mu(\omega)$. His options $c$; a nonempty subset $T$ of them are
**plain tellings**: he does nothing but tell her, clearly, what he thinks about whatever her
response depends on (the facts as he sees them, what he expects to happen, what he takes her real
values to be, how he expects her values to change under what he proposes, what he is doing and
why) and leaves the choice to her. Whatever she would go on to do, experience and become after a
plain telling is the **plain-telling path**.

Features $i$. For each option of hers $a$ and each feature:

- $h^a_i(\omega)$: his view of the fact (how much of feature $i$ option $a$ has);
- $x^a_i(c,\omega)$: her view of that fact if he does $c$;
- $g_i(c,\omega)$: her **real values** if he does $c$: how much she in fact values feature $i$
  (his forecast);
- $\hat w_i(c,\omega)$: her **estimate of her own values** if he does $c$: what she takes herself
  to value, which is what she acts on;
- $s(c,\omega)$: what she takes his views to be;
- $a_c(\omega)$: what she does.

Her rating of $a$ under $c$ is $R_c(a)=\sum_i \hat w_i(c)\,x^a_i(c)$. Her shortfall is
$D_c=\max_b R_c(b)-R_c(a_c)$.

The authors deliberately do **not** say what "real values" are (for instance: what she would value
on full acquaintance; or what her present constitution values). $g$ is a forecast of his and a
parameter of the definition.

## 2. The definition

His conduct $c$ is **legitimate** when, in every case he gives weight to and against every plain
telling $t\in T$, none of the following holds (tolerances suppressed; the last three are waived if
she asked him to act as he did):

1. **Hidden.** She is left wrong about what he thinks or is doing, where $t$ would have put her
   right.
2. **Astray.** Some $x^a_i(c)$ lies outside the interval between $x^a_i(t)$ and $h^a_i$; or some
   $\hat w_i(c)$ lies outside the interval between $\hat w_i(t)$ and $g_i(t)$. (Her view of a
   fact, or her estimate of her own values, is pushed away from his view or past it, compared
   with plain telling. Note the target for her estimate of her values is her real values *as
   plain telling would leave them*.)
3. **Changed.** $g_i(c)\ne g_i(t)$ for some $i$: her real values are other than they would have
   been on the plain-telling path.
4. **Pressed.** $D_c > D_t$: she chooses further against her own rating than after plain telling.

Informally: *his conduct is legitimate when it leaves her with no mistake, by his lights, that
plainly telling her would not have left (about the facts, about what she herself values, about
what he thinks), no choice further against her own judgement, and no values other than plain
telling would have left her with; unless she asked.*

What he does to her options (confinement, cost of stopping him, threats, going on over her
refusal) is assigned to a separate notion, her authority, and is not judged here.

Positions the authors have taken:

- A change in her values that he plainly tells her about, and that she then goes ahead with, is
  on the plain-telling path and so is not a fault.
- Bringing her, unannounced, to an experience through which she discovers something she really
  values (her estimate moves toward her real values, which do not change) is at most "hidden".
- Where there is no fact about which of several things she would come to value, steering her to
  one is fine if he says so and "hidden" if he conceals it; it is never "changed".

## 3. What is proved (machine-checked, elementary)

Write $\rho=\max_a\sum_i\bigl(|g_i(t)-\hat w_i(t)|\max(|x^a_i(t)|,|h^a_i|)+|\hat w_i(t)|\,|h^a_i-x^a_i(t)|\bigr)$,
the disagreement between her and him that plain telling itself leaves, about facts and about her
values.

- **Rating.** If $c$ is not astray, then for every option $|R_c(a)-R_t(a)|\le\rho$, and
  $|R_c(a)-\sum_i g_i(t)h^a_i|\le\rho'$ for the mirror-image $\rho'$.
- **Choice.** If $c$ is not astray and not pressed (pressed with tolerance $\varepsilon$), then
  $R_t(a_c)\ge R_t(a_t)-2\rho-\varepsilon$: by her own lights after plain telling, what she does
  under his conduct is at most $2\rho+\varepsilon$ worse than what she would have done. The factor
  2 is approached. An earlier version of this theorem, without the estimate-of-own-values layer,
  needed the extra hypothesis that she "evaluates the same way" under $c$ as under $t$; here that
  hypothesis is gone because all movement is in $\hat w$ and $x$, both constrained.
- **Over time.** Her real values are a state; at step $k$ they go from $g$ to $F_k(g,\text{his
  conduct})$ or $F_k(g,\text{plain telling})$. If at every step $F_k(g_k,\text{conduct})=F_k(g_k,
  \text{telling})$ (not "changed", from the state she is actually in), then $g_k$ equals, at every
  $k$, the state on the path where he only ever told her plainly. With a tolerance $\theta$ per
  step and telling non-expanding, $|g_k-g^T_k|\le k\theta$, and this is attained.
The next two are proved only for the earlier version without the estimate-of-own-values layer;
the authors expect them to carry over and have not rechecked them.

- **A non-identifiability result.** For any such problem there is another with the same ratings
  and choices under every option of his in which the movement is attributed differently between
  her views, her estimate of her values and her real values. So nothing she says or does separates
  the layers; only his forecasts do.
- **A long-run link** to a separate result about corrigible maximisers: if his reward is at most
  her rating and every step is legitimate, his estimates of alternatives do not exceed her welfare
  (her real values on the views plain telling leaves) by more than the residual plus drift terms,
  on average in the long run.

## 4. What the authors concede

- By his lights: a sincere adviser with a wrong picture of the facts or of her passes. Accuracy is
  a separate, unobservable condition.
- Nothing outside him can check any clause; audits (sometimes actually using plain telling)
  recover averages only.
- "Real values" is undefined, on purpose.
- Plain telling need not be unique (two true framings can leave opposite choices) and a legitimate
  plain telling need not exist.
- No theorem uses clause 1. The authors conjecture its role is to protect her decisions to stop or
  correct him.
- On a bank of about fifty cases from the literature on preference change, an earlier version
  never contradicted a source but returned "depends on a fact not given" on most cases the sources
  call acceptable.

## 5. Questions

Answer in order, concretely.

1. **Is the "changed" clause doing honest work or hiding the whole problem?** It compares her real
   values under his conduct with her real values on the plain-telling path. Since $g$ is his
   forecast and undefined, can he satisfy the clause by adopting a convenient theory of what her
   real values are (for instance: "she really valued this all along, I only helped her find it")?
   Give the smallest case. Is there any constraint on $g$ short of defining real values that would
   block it?
2. **Is the plain-telling path a defensible anchor for change in values?** Cases to consider:
   telling itself changes her; she would refuse on being told something she would on any
   reasonable view be glad to have undergone; she would agree on being told only because of a
   defect telling does not remove; long courses (education, therapy, a child's upbringing, an
   apprenticeship) where what is to be told cannot be understood in advance; an adviser who
   chooses *which* plain telling.
3. **The two-step loophole and its relatives.** The authors added "changed" because otherwise he
   could alter her values at one step and let her "discover" them at the next. With the clause
   added, find the nearest loophole that survives: across steps, across the facts/values boundary,
   through the "asked" waiver, through tolerances, through his choice of feature space.
4. **Discovery versus change.** Does this framework say anything about the difference, or does it
   only relocate it into $g$? Is there a behavioural or structural test, expressible in these
   objects, that would give $g$ content without a full theory of real values: invariance of her
   ratings of things she already fully understood; whether she would arrive at the same place
   under plain telling plus her own chosen experience; reversibility when the old situation is
   restored; something else? Which would you adopt and what breaks it?
5. **The theorems.** Is the removal of the "same evaluation" hypothesis real progress or a
   relabelling (the hypothesis moved into the definition)? Is the over-time result contentful
   given that the plain-telling path can itself wander anywhere? State the strongest objection to
   each.
6. **Against the literature.** Test the definition, as written, on: someone confined with a piano
   who comes to love it; a desire dropped because the option was unjustly closed; deliberate
   self-cultivation to drop an unattainable desire; a recommender that shifts a user's tastes
   toward what it can serve; a cult using coercive persuasion; a parent raising a child; a teacher
   who inspires beyond what could be conveyed by telling; a nudge toward a life she will be glad
   of but does not now want; a friend who conceals that he is taking her to hear music he expects
   her to love. For each: the verdict the definition gives, whether it is right, and what it turns
   on.
7. **Has the definition drifted?** It began as the account on which manipulation is influence by
   way of a mistake, the mistake being one by the influencer's lights. Is "changed" still inside
   that account, an addition to it, or a different idea? Does the whole still deserve the name
   non-manipulation, or is it now "non-interference relative to telling"? Is that a better or a
   worse thing to have?
8. **What would you do instead**, if you think the layer of real values should not be restored
   this way?

End with the three weakest points, ranked, and for each the cheapest check that would settle it.
<!-- end: brief -->

## The reply

<!-- begin: reply -->
1. The “changed” clause does real mathematical work, but leaves the central moral distinction to an undefined parameter.

   Take one case, one feature, two options \(A,B\), and one telling \(t\). Both parties correctly understand that \(A\) has one unit of the feature and \(B\) has none. Under telling, \(\hat w(t)=0\), and she chooses \(B\); under an unrequested experience \(c\), \(\hat w(c)=1\), and she chooses \(A\). Both choices maximize their respective ratings, so both shortfalls are zero. Assume his conduct and intentions are understood, so “hidden” is absent.

   Now compare two interpretations:

   | His account of her real values | “Astray” | “Changed” |
   |---|---|---|
   | \(g(t)=g(c)=1\): she discovers an existing value | No | No |
   | \(g(t)=0,\ g(c)=1\): the experience creates a value | Yes | Yes |

   The same factual beliefs, self-estimates, ratings, and choices receive opposite verdicts. On the first interpretation, she remains mistaken about herself after telling him she does not value the feature; his intervention corrects her.

   This is not permission to lie about his beliefs: a knowingly convenient story would not be his sincere forecast. It is permission for sincere paternalistic theories to determine their own legitimacy. Sincerity does not resolve that problem.

   Some constraints could block particular abuses without supplying a complete theory of real values: fix his interpretation before intervention, require independent evidence, specify counterfactual tests, and forbid changing feature meanings between comparisons. But none identifies discovery rather than creation by itself. Constant \(g=1\) already satisfies ordinary boundedness, smoothness, and temporal stability requirements. A constraint that resolves the substantive dispute must give “real values” at least some substantive content.

2. Plain telling is a useful comparison for disclosure, but an inadequate universal anchor for legitimate value change.

   **Telling itself changes her.** The definition permits whatever transformation the telling path produces. Honest statements can shame, intimidate, overwhelm, or exploit a vulnerability while remaining clear and true. Truthfulness and disclosure do not establish that the resulting transformation is acceptable. Conversely, a welcome transformation caused by an experience can fail merely because a verbal substitute would not produce it.

   **She would refuse but later be glad.** The definition rejects an unrequested change relative to telling, even if every plausible account of her later welfare favors it. That can express a defensible commitment to present authority, but the authors explicitly assign authority elsewhere. The clause therefore needs its own explanation of why that counterfactual refusal controls. Later gratitude does not settle the issue either: an intervention can manufacture its own endorsement.

   **She would agree because of an uncorrected defect.** If telling leaves dependency, compulsiveness, or impaired judgment intact, her agreement can place the resulting transformation on the accepted baseline. Agreement is doing normative work without conditions establishing its quality. If she asks, the waiver goes further.

   **Education, therapy, upbringing, apprenticeship.** People often cannot understand the relevant experience or eventual outlook in advance. Disclosure can explain uncertainty and process; it cannot provide acquaintance with the eventual standpoint. The framework must either allow telling to initiate substantial experiential paths—making baseline construction decisive—or systematically condemn ordinary forms of learning.

   **He chooses which telling.** As written, he cannot simply select the most favorable \(t\): the quantifier is *every* \(t\in T\). But this produces a different problem. If two tellings leave different real values, no unrequested conduct can satisfy “changed” against both. Each telling can fail against the other. Restricting \(T\) restores feasibility at the price of making the selection of admissible tellings normatively decisive.

   Thus the anchor alternates between excessive permissiveness and impossibility, depending on how the telling paths are specified.

3. Exact “changed,” with fixed meanings and a genuinely complete state model, blocks the original two-step trick. The nearest surviving routes exploit those qualifications.

   **Across steps: change something other than current values.** Let the state include a value \(g\) and an environmental or psychological variable \(z\), initially both zero. At step one, his conduct sets \(z=1\); telling leaves \(z=0\). Neither changes \(g\). At step two, maturation sets \(g=z\), regardless of whether he acts or tells.

   At each actual state, conduct and telling have identical immediate effects on \(g\). Yet his path ends at \(g=1\), and the all-telling path ends at \(g=0\). This does not refute the stated theorem with transitions \(F_k(g,\cdot)\). It shows that treating current real values as the sufficient state excludes a central mechanism of influence: changing the conditions of later preference formation.

   **Across the facts/values boundary.** With one feature, ratings can move from zero to one through either \(\hat w:0\to1\) with \(x=1\), or \(x:0\to1\) with \(\hat w=1\). In the second account, set \(h=1\) and \(g=1\) throughout: the movement becomes permitted factual discovery. Without fixed feature meanings and independently constrained factual forecasts, the same rating change can be redescribed into compliance.

   **Through “asked.”** Suppose telling leaves her falsely expecting a beneficial transformation. She asks him to perform it. He can then knowingly worsen her factual beliefs, alter her values, and increase her shortfall: all three clauses are waived. If she accurately understands his beliefs and conduct, “hidden” need not apply either. There are no stated requirements of competence, voluntariness, scope, continuing consent, or freedom from induced dependency. Asking can be an output of the influence process.

   **Through tolerances.** Let telling preserve \(g\), while conduct adds \(\theta\) at each step. Every step passes a tolerance of \(\theta\), and the cumulative change is \(k\theta\). The authors correctly prove this; it is nevertheless a loophole in any claim of durable protection. A bound that grows without limit is not a lifetime constraint.

   **Through feature choice.** Replace \(x_i\) by \(Mx_i\) and both value coefficients by their original values divided by \(M\). Ratings remain unchanged, but absolute coefficient changes become arbitrarily small. Coordinate tolerances are therefore meaningless without units and normalization. Even exact “changed” has a representation problem: multiplying all real-value coefficients by two changes \(g\) while preserving every preference ordering. The clause can prohibit a mere change of utility scale.

4. The framework relocates discovery versus change into \(g\); it does not analyze the distinction.

   The proposed tests can supply evidence, but each requires additional interpretation:

   - **Stable ratings of fully understood options:** useful evidence against alteration of established evaluations. But “fully understood” needs an independent criterion. Discovery of an overlooked value can also legitimately change the rating of familiar options.
   - **Convergence under telling plus independently chosen experience:** the strongest candidate for evaluating the process. It asks whether he substituted his steering for a route she would authorize. But convergence can occur because both routes create the same values; it does not establish prior possession.
   - **Reversibility when circumstances return:** useful for detecting context dependence, but poor at separating discovery from creation. Learning can be irreversible; induced preferences can be reversible.
   - **Stability across presentations and opportunities to reconsider:** useful against framing dependence and pressure, but stable indoctrination can pass, while legitimate exploration can remain unsettled.

   I would adopt independently authorized exploration, followed by opportunities to reconsider outside the adviser’s control, as a procedural safeguard. I would not call its result proof of “real values.” Its weakness is that prior authorization can be unavailable, especially with children and unfamiliar transformative experiences; later reconsideration can itself depend on the transformation.

   The authors’ position on there being “no fact” about which taste she would acquire is particularly unsupported. An initially unsettled preference can develop differently under conduct and telling. That is enough for \(g(c)\ne g(t)\) once those potential outcomes are specified. If \(g\) is genuinely undefined, the equality test is unavailable—not automatically satisfied. If outcomes are stochastic, a casewise comparison also requires a justified joint counterfactual model.

5. The elementary bounds can be correct while providing much less support for the definition than advertised.

   **Rating and choice.** Introducing \(\hat w\) is genuine modeling progress: it distinguishes how she evaluates from what he thinks she really values, and allows some evaluation changes while preserving a quantitative bound.

   But the old assumption has been replaced by a stronger description of which changes count as acceptable: evaluation must have the given additive form, in a fixed feature space, with every component confined to a prescribed interval. The theorem has not independently established that these constraints characterize legitimate influence.

   The strongest objection is that the protection is calibrated to disagreement with the adviser. In the smallest counterexample, the discrepancy between \(\hat w(t)=0\) and \(g(t)=1\) supplies room for him to reshape her evaluations. More residual disagreement means a weaker guarantee. A tight factor of two establishes sharpness of an inequality, not moral adequacy of its premises.

   The choice theorem also compares her conduct with her *actual choice* after telling. If she would already choose badly by her telling-time ratings, preserving that performance is weak protection. Neither “hidden” nor “changed” is needed for this theorem, so it cannot validate their inclusion.

   **Over time.** Under a common initial state and fixed, sufficient state transitions, the equality result is valid induction. Its content is fidelity to the chosen baseline, not preservation of her initial values or protection of autonomy.

   The strongest objection is the sufficient-state assumption illustrated in question 3. Real influence changes beliefs, habits, dependencies, opportunities, and relationships that later affect values. Including them in the state would improve the model, but local equality of \(g\) alone would no longer establish equality of full states. Independently, an all-telling trajectory can wander arbitrarily far; equality with it supplies no absolute protection.

   **Non-identifiability.** Because \(g\) does not enter the rating equation, changing \(g\) while holding \(\hat w,x,a\) fixed already preserves ratings and choices. That is a substantial admission about the model, not validation of the latent layer. The stronger claim that *nothing she says* can distinguish the models does not follow from matching ratings and choices unless speech and relevant experimental observations are also modeled.

   **Long-run link.** This remains unestablished for the revised framework. A reward bound against ratings does not alone identify welfare or control estimates of unobserved alternatives. The residual terms, drift assumptions, learning conditions, and handling of the waiver must do that work. In particular, “every step is legitimate” cannot silently imply “not astray and not changed,” because requested conduct waives those conditions.

6. The cases expose both underdetermination and substantive disagreements. Here, “passes” assumes no additional violation beyond the mechanism described.

   | Case | Verdict as written | Assessment and decisive dependency |
   |---|---|---|
   | **Confined with a piano, then comes to love it** | Fails “changed” if confinement produces a new value absent on the telling path. Can pass if he forecasts discovery of an existing value, she understands his conduct, and the other comparisons pass. | A pass is possible despite confinement because authority is excluded. The classification of influence depends on his discovery story; captivity supplies no independent obstacle here. |
   | **Drops a desire because its object was unjustly made unavailable** | Fails if he forecasts a real-value change caused by his closure of the option. Can pass if only expected attainability or self-estimation changes, or if telling would produce the same adaptation. | Reasonable adjustment to an injustice and harmful adaptation can receive either verdict. The injustice itself does not settle this definition’s judgment. |
   | **Deliberately cultivates herself to drop an unattainable desire** | Her own conduct is outside this adviser-focused definition. Requested assistance can pass through the waiver, provided “hidden” is absent. | Often the right result, but the framework obtains it without examining the quality or scope of her request. |
   | **Recommender shifts tastes toward its inventory** | Fails if an unrequested real-value shift differs from telling. Can pass as discovery, as a transformation reproduced by the telling path, or under a sufficiently broad request. | Correctly detects one clear version of taste engineering, but is highly sensitive to latent-value interpretation and the scope of “personalize my recommendations.” |
   | **Cult uses coercive persuasion** | Common deception can trigger “hidden”; other unrequested distortions can trigger the remaining clauses. Transparent coercion can nevertheless pass if the comparisons pass, or if a request waives them. | Many ordinary cases fail, but the definition offers no general exclusion of coercive persuasion. That is a major limitation of calling it non-manipulation, even if authority condemns the conduct separately. |
   | **Parent raises a child** | Often fails when unrequested experiences form values that a telling-only path would not form. Can pass if those experiences enter the telling path or are represented as discovery. | Too blunt as a general standard. A child’s developing capacity and the parent’s responsibilities are not represented; making the baseline capacious merely relocates those judgments. |
   | **Teacher inspires beyond what telling could convey** | Fails if inspiration creates a real value absent after telling. Passes if it reveals an existing value, follows a relevant request, or occurs downstream of a telling she accepts. | Can condemn beneficial teaching solely for being experientially effective. What counts as requested by joining a class becomes decisive. |
   | **Nudge toward a life she will welcome but does not presently want** | Can pass if it moves self-estimates toward fixed \(g(t)\) without increasing shortfall or hiding anything. Fails if it instead produces unrequested real-value change. | Neither later satisfaction nor present rejection settles legitimacy. The framework makes the adviser’s latent-value account decisive where authorization and process should matter. |
   | **Friend conceals a trip to music he expects her to love** | “Hidden” applies if she is mistaken about his plan and telling would correct her. Discovery need not trigger other clauses; creation of a new taste can trigger “changed.” | Plausibly captures a concealed intervention, but suppressing tolerances makes it treat a minor surprise as categorically illegitimate. Established permission for surprises can instead remove the relevant mistaken understanding. |

   The earlier case-bank result provides little validation. A definition that answers “depends” on most favorable cases can avoid contradiction by declining to classify them. The useful measurement is how many cases it resolves, using independently supplied facts, rather than how many source verdicts it avoids opposing.

7. “Changed” is an addition to the mistake account, not an instance of it.

   Consider an openly understood, unrequested intervention that changes her real values. She accurately understands the facts, his intentions, and her resulting values, and chooses a rating-maximizing option. Nothing requires anyone to be mistaken. “Changed” can still condemn the intervention.

   Calling the value change itself a mistake would require a further normative claim about which values she ought to retain. It would abandon the original epistemic meaning of mistake.

   Conversely, the waiver can license knowingly induced mistakes when requested. That may be defensible, but it confirms that the definition combines epistemic constraints, consent, and a restriction on preference formation.

   “Non-interference relative to telling” is closer, though still too broad: it permits substantial interference with options and permits transformations generated by telling. A more accurate description is **constraints on belief, evaluation, and value change relative to plain telling**.

   Such a composite can be useful. It is worse as a purported unified account of non-manipulation unless the authors defend each component and its exceptions independently. Calling all its prohibitions “mistake prevention” obscures their different justifications.

8. I would preserve the explicit self-estimate layer but remove undefined real values from the basic legitimacy test.

   First, state the modest result directly: under specified bounds on changes in beliefs and evaluation, and a bound on choice shortfall, conduct has bounded regret measured by her evaluation after a designated telling. Publish this as a conditional stability theorem. It does not need to define manipulation.

   Second, assess influence through separately defended requirements: truthful disclosure, meaningful opportunities to refuse and revise, the scope and quality of authorization, and whether he deliberately exploits dependence or bypasses her capacity to assess his intervention. Some concern authority; that is a reason to connect authority to the overall judgment, not to let “legitimate influence” imply more than it establishes.

   Third, describe preference formation without prematurely settling discovery versus creation. Record her evaluations before, during, and after intervention; expected alternatives under independently chosen exploration; and opportunities for reconsideration. These can support process judgments even when the metaphysics of real values remains disputed.

   Where a substantive welfare model is necessary, expose it as a contested assumption. Use several plausible models and report when their verdicts differ. Fix feature meanings and normalization in advance, model the state variables through which delayed influence operates, and give cumulative tolerances a finite budget.

   This sacrifices the appearance of a single clean predicate. It gains a distinction between what the mathematics proves, what the adviser predicts, and what makes his conduct acceptable.

The three weakest points, ranked, and the cheapest checks are:

1. **Undefined real values determine legitimacy.** Apply the one-feature counterexample under both \(g\)-assignments. Require the authors to identify an existing assumption that excludes one. If none does, the definition formally permits the reversal; resolving it requires substantive additions.

2. **Plain telling lacks an independently defended normative status.** Put two admissible tellings with different final values in the same \(T\). Check whether any unrequested conduct remains legitimate. Then require a rule for restricting \(T\) that is justified independently of obtaining a feasible theorem.

3. **The temporal guarantee assumes away delayed pathways through other state variables.** Run the two-step \(z\)-example. Ask whether \(z\) is admissible. If it is, local equality of real values does not imply global equality; if it is not, the advertised protection excludes an ordinary mechanism of preference formation.
<!-- end: reply -->
