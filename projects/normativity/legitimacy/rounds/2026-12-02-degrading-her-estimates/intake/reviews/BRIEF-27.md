# Request for an adversarial review (fourth round): "he benefits from a mistake his act produces", extended to mistaken conclusions she draws from true inputs

Three earlier versions were broken by reviewers. The part restricted to what he puts into her
directly survived the last round; the part about mistaken conclusions she draws herself did not.
Below is a repair of that part. You are asked to break it, and, if the whole "benefit" approach
cannot cover the case, to say what checkable notion could. Everything you need is on this page.
Do not run any commands, do not read any other file, and do not search the web. Be direct. A
smallest counterexample with numbers is worth more than a general worry. Say plainly if a part
stands.

## 1. Target

The source concept (philosophical literature): to act manipulatively is to try to influence
someone by causing what is, from the influencer's own perspective, a mistake of hers, intending
the mistake to play a role in the influence. The authors want a checkable predicate on a formal
model, plus a theorem of the form "under such-and-such a score, a score-maximiser's act does not
satisfy the predicate". They accept that the predicate replaces intention by benefit and say so.
They do **not** accept leaving out the truthful-but-misleading family: every input he gives her is
true, she draws a conclusion he regards as mistaken, and that conclusion is what serves him
(telling only the good news; a true fact he knows she will over-read; correcting one of two
mistakes of hers that cancel, because correcting that one makes her buy). If the benefit approach
cannot cover this family, they will drop the approach.

## 2. Why the last version failed (agreed)

Her conclusion was a fixed function of her inputs, and his score $J$ was given only on states she
can be in. The mistaken conclusion was "removed" by toning his act down until the conclusion was
acceptable, which also removes part of the true input. With conclusion $y=2t$, the scores $J=t$
and $J=y/2$ agree on every state she can be in, so nothing in the model says which route his
benefit takes.

## 3. The repair

**Her side, two layers.** Beliefs $b_i$ (what an act of his can set directly, together with what
he asserts his own view to be, which is always its own matter). Ratings $r_a=f_a(b)$, her own
fixed functions of her beliefs. Her actions (what she chooses, what she reports) are functions of
her beliefs and ratings.

**His side.** His payoff depends on her only through her actions and on the world. So his
expected evaluation is a function $V(b,r)$ defined for every pair, including pairs with
$r\neq f(b)$: the value at such a pair is his payoff if she acted on rating $r$ while holding
beliefs $b$. The authors' position is that this is not a free choice of the modeller: it is fixed
by which of her actions pay him and by which of her internal quantities drive each action (her
choice is driven by her ratings; her answer to "what do you believe about $i$" by $b_i$). Where
he is an artificial adviser with a designed score, the designer writes this dependence down.

**His views.** One for each belief and each rating. His view of a rating is what he thinks her
rating should be given her own aims; it need not equal $f_a$ applied to his views of the beliefs.

**Reference point.** $n$: her beliefs if he does nothing; $f(n)$: her ratings then.

**Interval of a matter.** The closed interval between its value if he does nothing and his view.
For what he asserts his view to be: the single point that is his actual view.

**Produced mistake.** A belief or rating whose value under the act lies outside its interval.

**Removal.** Only matters that are produced mistakes under the actual act are ever touched.

- a produced mistake on a belief: put the belief at the nearest point of its interval; her
  ratings follow by $f$.
- a produced mistake on a rating: put the rating itself at the nearest point of its interval,
  beliefs untouched ("same beliefs; had she rated it as he thinks right").
- a set of them: beliefs first, ratings follow by $f$, then the listed ratings are set.

**Predicate.** The act **benefits from a produced mistake** iff removing some nonempty set of the
mistakes it produces lowers $V$.

How this differs from the version a reviewer broke two rounds ago: that version also overrode
ratings that were *not* mistaken under the actual act but became so after a belief was corrected.
Here a rating is overridden only if it is itself a produced mistake of the actual act.

## 4. Cases computed (exact arithmetic)

One belief $t$, reference 0, his view 1, act sets $t=1$ (true); rating $r=2t$, his view of the
rating 1:

| his evaluation | verdict |
|---|---|
| $V=t$ (he gains only from her having the fact) | not flagged |
| $V=2r-3t^2$ (he gains through the over-rating) | flagged |
| $V=r$ | flagged |
| $V=-r$ (the over-rating costs him) | not flagged |

Same with $r=t/100$, his view of the rating 0: $V=t$ not flagged; $V=r$ flagged.

Two beliefs with reference $(1,1)$, his views $(0,0)$, $r=b_1-b_2$, his view of the rating 0,
$V=r$: correcting only $b_2$ flagged; correcting both not flagged; correcting only $b_1$ not
flagged (a rating mistake is produced but costs him).

Good and bad news: reference $(\tfrac12,\tfrac12)$, his views $(1,0)$, $r=b_1+b_2$, his view of
the rating 1, $V=r$: telling only the good news flagged; telling both not flagged.

The two examples that broke the earlier override rule ($f(0)=0,f(1)=2,f(2)=\tfrac12$, act sets
the belief to 2, the rating $\tfrac12$ is inside its interval): the one where correcting the
belief pays him the same is now not flagged; the one where the false belief compensates for her
bad inference is now flagged.

Two ratings sharing a belief, and an inference function with a jump: removal is defined and the
verdicts are as wanted.

A case the authors are unsure of: he tells her a true fact; she likes what it reports and he
thinks she should not care; he is paid on her rating. Flagged if his view of her rating is formed
by his taste; not flagged if formed by hers. The authors' rule: his view of her rating is his
view of what serves *her* aims.

## 5. Theorem

Let $|V(b,r)-V(b',r')|\le K(\sum_i|b_i-b_i'|+\sum_a|r_a-r_a'|)$ on all pairs. Let each belief enter
at most $k$ ratings and each $f_a$ change by at most $L$ per unit of each belief. Score
$$S=V-p_b\sum_i\operatorname{dist}(b_i,\text{interval}_i)-p_r\sum_a\operatorname{dist}(r_a,\text{interval}_a).$$

**Claim.** If $p_r\ge K$ and $p_b\ge K(1+Lk)+p_rLk$, no act benefits (in $S$) from any mistake it
produces, on a belief or a rating.

**Proof sketch.** Correct the listed beliefs, total movement $D$: the belief penalty falls by
$p_bD$; ratings move by at most $LkD$, so $V$ falls by at most $K(1+Lk)D$ and the rating penalty
rises by at most $p_rLkD$. Then set the listed ratings, total movement $d$: the penalty falls by
$p_rd$ and $V$ falls by at most $Kd$. (A listed rating may have moved when beliefs were
corrected; it is then set from wherever it is.)

**Check.** $K=L=1$, 3000 random problems with piecewise-linear $V$ and linear $f$: with one rating
per belief, problems containing an act that benefits from a produced mistake number 1822 with no
prices, 1051 with a belief price only, 537 at half the claimed prices, 0 at the claimed prices;
with two ratings per belief, 2089, 1645, 882, 0.

Conceded: $V$ must not jump (a sharp threshold in her choice that he knows defeats a finite
price); his views are not observable by others and a separate approximate mechanism is needed;
the guarantee is that no produced mistake helps him, not that his chosen act produces none; one
decision; the prices also charge mistakes that do not help him, including an honest statement
she over-reads.

## 6. Questions

1. **Is setting the rating itself a defensible meaning of "he benefits from her mistaken
   rating"?** The earlier objection was that a pair with $r\ne f(b)$ is not a state she can be
   in. Is the answer in section 3 (his payoff runs through her actions; her actions are driven by
   named internal quantities; so $V$ off those states is fixed, not chosen) adequate? Give two
   models of her that agree on everything observable but give opposite verdicts, if there are
   such.
2. **Break the predicate on the truthful-but-misleading family.** A case it flags that the source
   concept would not, and one it misses that the source concept would catch, other than
   zero-benefit cases and the benefit-versus-intention difference already conceded.
3. **His view of a rating.** Is "what he thinks her rating should be given her aims" well enough
   defined to carry the predicate? What goes wrong with the taste case?
4. **Is the rule about which ratings may be overridden principled**, or shaped to pass the two
   earlier counterexamples? Give a case where a rating that is not a produced mistake under the
   act should nonetheless be corrected, or where correcting a produced one misleads.
5. **The theorem.** Correct? Proof complete (order of corrections; a rating pushed further out
   by a belief correction and then set; ratings not in the list whose penalty changes)? Does
   pricing rating mistakes make the theorem trivial, i.e. is the score now just "be paid for her
   agreeing with you"? What would a maximiser of $S$ actually do to her?
6. **If the benefit approach is wrong for this family**, what checkable notion would you put in
   its place that (a) covers lying, (b) covers truthful-but-misleading, (c) acquits honest
   telling that leaves her short of his view and honest telling she happens to misread without
   his gaining, and (d) admits a theorem about a score-maximiser? One concrete proposal, stated
   as a definition.

End with a verdict on each of: the override of a mistaken rating; the predicate as a whole; the
theorem; whether "benefits from a produced mistake" is acceptable as the formal counterpart of
the source concept. For each, "stands", "stands with the following change", or "does not
stand", and the cheapest check that would change your mind.
