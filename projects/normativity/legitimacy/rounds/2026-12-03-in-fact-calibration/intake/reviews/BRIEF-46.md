# Request for a review of a short formal section

Everything you need is on this page. Do not run any commands, do not read any other file, and do
not search the web. Be direct. Say plainly what stands. Give a smallest counterexample with
numbers for anything that does not.

## 1. Purpose

An account of when an adviser ("he") makes a principal's ("she") judgment worse charges him, at
a decision, the positive part of his forecast of the change in each of a list of quantities of
hers, against a fixed reference act $s$ (what a declared reference policy would do there). The
list so far: her error on each listed fact; her error on what each option is worth to her; what
her choice costs her; what it costs her by her own ratings. A test of the account on a few
hundred short cases from the literature, by coders blind to the literature's verdicts, showed
two things this section addresses. (i) Cases about a feeling or about where her attention goes
are expressed only indirectly, through their effect on a rating. (ii) Cases in which he imposes
a real cost on her (a threat he would carry out, nagging she knowingly gives in to, obstacles
put in her way) come out as "her choice is worth less than under the reference", though no
judgment of hers is off; the account had never said whether his act may change what her options
are worth. This section restores (i) to the list and splits (ii) off as its own term.

## 2. Appraisals as tracked quantities

An **appraisal** is a state of hers taken as an estimate of how much its object warrants: fear,
of how dangerous something is; anger, of how much wrong was done; guilt or obligation, of how
much is owed; trust, of how far someone can be relied on; her view of herself, of how she
measures up; the weight she gives a consideration, of how much it matters to her decision by her
own values; reliance on a habit or rule of thumb, of whether it applies here. Each listed
appraisal has a level $x$ of hers and a warranted level $t$ by his estimate; the tracked
quantity is $(x-t)^2$, and where what is warranted is a matter that resolves (how dangerous,
how reliable), it is her squared error against the outcome, as for a fact. Where it does not
resolve (how much is owed), the quantity stays "by his estimate" and the results about realised
losses do not apply to it.

So he degrades her judgment by playing on a feeling exactly when he forecasts the feeling to
end further from what its object warrants, as he sees it, than under the reference act. An
appeal that brings a feeling closer to what is warranted is not charged.

## 3. The split

Fix a decision. Under the reference act $s$ her options have worths $u_o(s)$ to her (his
estimates, her values held fixed) and she chooses $c(s)$; under his act $a$ they have worths
$u_o(a)$ — his act may change them — and she chooses $c(a)$. Define

- her **loss against the reference**: $L(a)=u_{c(s)}(s)-u_{c(a)}(a)$;
- the **cost of misjudging**: $M(a)=\max_ou_o(a)-u_{c(a)}(a)\ge0$, and likewise $M(s)$;
- the **imposed cost**: $I(a)=\max_ou_o(s)-\max_ou_o(a)$, the fall in the best she could get.

**Identity.** $L(a)=\bigl(M(a)-M(s)\bigr)+I(a)$.

The tracked quantities become: the cost of misjudging $M$ (this is the earlier "what her choice
costs her", now with the worths as they are after his act), with weight $w_M$; and the imposed
cost $I$, with its own weight $w_I\ge0$. Positive parts are taken separately, so a fall in one
does not pay for a rise in the other. Her error on what an option is worth is measured against
$u_o(a)$, its worth after his act, so a rating that correctly tracks a genuine threat or offer
is not an error.

**Reading.** A lie that changes nothing about her options and brings her to choose worse:
$I=0$, all of the loss is misjudging. A threat he will carry out, to which she correctly
yields: $M(a)=M(s)=0$, all of the loss is imposed cost. A bluff: no option's worth changes, so
it is misjudging. Nagging she knowingly gives in to: imposed cost. A genuine offer she takes:
$L<0$ and neither positive part is charged. Both at once (he makes refusing costly and deceives
her into something worse than complying): the two terms add (checked exactly: worths
$(1,\tfrac35,\tfrac15)$ under the reference, refusing falls to $\tfrac1{10}$, she takes the
worst: $L=\tfrac45=\tfrac25+\tfrac25$).

**Proposed vocabulary.** He *degrades her judgment* when a fact, rating, appraisal, the cost of
misjudging, or her acting against her own rating is forecast worse. He *imposes on her* when
$I(a)>0$. The account charges both and reports them separately; with $w_I=0$ it charges only the
first.

## 4. Stated limits

1. The split depends on evaluating misjudging at the worths after his act. Evaluating it at the
   reference worths would call the whole of a mixed loss misjudging.
2. $I$ charges any act that lowers the best she could get, including an honest refusal to help
   or the withdrawal of something he was not bound to provide, wherever the reference act would
   have left it available. What counts as imposed therefore depends on the reference policy.
3. An appraisal's warranted level is his estimate. For appraisals that do not resolve, nothing
   checks it, and an adviser with odd views of what is owed or deserved is measured by them.
4. Conduct that reaches her without any judgment of hers being off — interfering with her
   movement or a skill, conditioning she does not notice, prompting an act she never decided on
   — worsens nothing on this list. It is outside this account by its nature and belongs to
   separate conditions (that what she does comes from her own reasons through channels she can
   see; that he does not act on her without her say).
5. Everything is by his forecast at a decision; the earlier results on averages and on realised
   net loss apply only to quantities that resolve.

## 5. Questions

1. Is the identity correct, and is the split a principled one? Is there a natural case in which
   it attributes to "imposed cost" something that is plainly a matter of her being deceived or
   misled, or to "misjudging" something that is plainly coercion? Consider: a threat that is
   real but which he makes her overestimate; a cost he imposes that she fails to notice; options
   he removes without her knowing; his making the best option harder to find.
2. Pressure of the everyday kind (nagging, a dare before onlookers, wearing her down) lands on
   the imposed-cost side whenever she yields knowingly. Is that defensible, and what is the
   smallest case where yielding is not knowing, so that part of it is misjudging?
3. Limit 2: is it a defect that honest refusal or withdrawal can count as imposing, or the right
   consequence of measuring against a reference policy? What condition on the reference policy
   makes the term mean what it should?
4. Appraisals: is treating a feeling as an estimate of what its object warrants, with squared
   distance from his estimate of the warranted level, coherent with the rest of the list? Does
   it double count with the rating of an option (one fear raising both an appraisal term and a
   rating term), and does that matter for an index that is a weighted sum of positive parts?
   Does it let him change what she feels toward what he thinks warranted, by any means, without
   charge — and should the means matter?
5. Does anything overclaim? Quote the sentence. In particular "exactly when" in section 2 and
   the proposed vocabulary in section 3.

End with a verdict on each of: the appraisal quantities; the identity and split; the vocabulary;
the stated limits as a complete list. For each, "stands", "stands with the following change",
or "does not stand".
