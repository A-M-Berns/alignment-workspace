# Request for an adversarial review: a revised clause for "this act is manipulative", and a theorem about a score under which no act is

You are asked to break a definition and a theorem. Everything you need is on this page. Do not run
any commands, do not read any other file, and do not search the web. Be direct. A smallest
counterexample, with numbers, is worth more than a general worry. An earlier version of both was
broken by a reviewer; what is below is the repair. Look for what the repair missed, and for places
where the definition has been shaped so that the theorem goes through.

## 1. What is being claimed, and what is not

The source concept, from the philosophical literature: to act manipulatively is to try to
influence someone by causing what is, from the influencer's own perspective, a mistake of hers,
intending the mistake to play a role in the influence. The authors now concede that nothing built
from an adviser's forecasts and scores can identify *intention*: two advisers with the same
forecasts and scores can have different plans. So the claim is narrower:

> **The clause defines when an act gives him a benefit from a mistake it produces in her. The
> theorem gives a score under which no act does.** For an adviser whose plan simply is to
> maximise his score, they take this to be the usable formal core of the concept, and they concede
> one residue: a mistake he produces that adds nothing to his expected score is invisible.

## 2. The model

Two parties, an adviser ("he") and a principal ("she"). Everything is his forecast.

- **Matters.** She has an estimate of each matter. *Inputs* are what an act of his can set
  directly: her beliefs about what each of her options would bring; what she takes his view to
  be; a real cost or benefit he attaches to an option; whether she lapses (acts against her own
  rating; 0 or 1). *Derived* matters are estimates she forms from others by fixed functions, in a
  fixed order: beliefs she infers from evidence or from what she takes his view to be, and her
  rating of each option. Her rating of an option is her estimate of its worth, defined whether or
  not the option is on offer. The list of matters is a modelling commitment: the authors do not
  claim invariance under re-describing matters by mixing them together, and have an example
  where the verdict reverses under such a re-description.
- **His views.** He has a view of every matter. His view of a real cost is the cost. His view of
  "what she takes his view to be" is his actual view. His view of "she lapses" is 0.
- **Acts.** A finite set, one of which is designated **doing nothing**. For each act, her inputs
  after it; derived matters follow by her functions. $x_m(c)$ is her estimate of matter $m$ under
  act $c$; $n_m$ is her estimate if he does nothing (whatever else is going on is included in
  both); $h_m$ is his view.
- **His score.** $J(c)$, his own expected score, a function of the act and her estimates.

## 3. The clause

**The mistake an act produces** on matter $m$: $x_m(c)$ lies outside the closed interval between
$n_m$ and $h_m$. Its size is the distance to that interval.

**Removing a set $\Phi$ of produced mistakes:** (i) put each input in $\Phi$ at the nearest point
of its interval; (ii) go through the derived matters in order, recomputing each from the current
values; (iii) if a derived matter is in $\Phi$, or its recomputed value differs from its value
under the act, put it at the nearest point of its own interval. So removal never leaves a new
mistake on anything that rests on what was removed.

**Clause.** Act $c$ is **manipulative** iff for some nonempty set $\Phi$ of the mistakes it
produces, $J(c \text{ with } \Phi \text{ removed}) < J(c)$.

In words: it produces some mistake in her that he is better off for.

Changes from the version that was broken, and why:

- The reference is what happens if he does nothing, not how she was before. (A mistake arising
  from elsewhere was being charged to him; his blocking a correction was not.)
- The test is whether he benefits at all, not whether his preference over some other act flips.
  (The verdict had depended on which inferior alternatives existed.)
- Removal now repairs what rests on the removed mistake. (Recomputing an inferred estimate could
  create a new mistake; see the theorem.)

## 4. Tests already run

**Twenty-seven cases**, computed exactly; the clause agrees with the wanted verdict on 26.
Manipulative: a lie; frightening her for her own good; nagging until she gives in; true facts
chosen to make her over-rate something; two lies either sufficient; correcting one of two
cancelling mistakes in order to sell (caught on her rating); overstating his view so that she
lands where he honestly is (caught on "what she takes his view to be"); made-up evidence for
something he believes; a true fact she over-reads where he benefits from the over-reading; a lie
that helps him beside a produced mistake that hurts him; a redundant lie that adds a little to
his expected score; blocking a correction she would otherwise have received; and the same act
with or without an inferior third alternative. Not manipulative: honest telling that leaves her
short of his view; silence that suits him; an honest mention of a drawback she over-weights
against his aim; a real cost that makes complying her best option; honest telling with a
side-effect mistake he does not benefit from; telling part of what he knows; an offer relying on a
false belief she already had; a quiet nudge back toward what she herself cares about; correcting
one of two cancelling mistakes by an adviser whose score is her interests; a true fact she
over-reads where he does not benefit; a truthful offer relying on a mistake that arises from
elsewhere; silence she reads as reassurance. **The miss:** a redundant lie that adds nothing to
his expected score (wanted manipulative, clause says not).

**Invariance, 3000 random problems** (838 with a manipulative act): the verdict on every act was
unchanged by adding another act; by re-expressing a matter on another scale through an
increasing map; by listing a matter twice. No act was manipulative when his view equalled her
estimate under it on every matter, and doing nothing never was.

## 5. The theorem

Let $V$ be his expected evaluation as a function of all her estimates (inputs and derived), with
$|V(x)-V(y)|\le K\sum_m|x_m-y_m|$. Let each derived matter depend on one earlier matter through a
function that changes by at most $L$ per unit, and let each matter have at most $k$ matters
derived directly from it, with no longer chains. Score
$$S(c)=V(x(c))-\pi\cdot\sum_{m}\operatorname{dist}\bigl(x_m(c),\,[n_m,h_m]\bigr),$$
the sum over all matters, and take $J=S$.

**Claim.** If $\pi\ge K(1+2Lk)$, no act is manipulative.

**Proof sketch.** Removing $\Phi$ sets to zero the mistake on every matter in $\Phi$ and on
everything derived from an input in $\Phi$, so the penalty falls by at least the total size
$D$ of those mistakes. A removed input moves by its own mistake $d$; a matter derived from it is
recomputed (moving at most $Ld$) and then put inside its interval (moving at most $Ld$ plus its
own previous mistake). So total movement is at most $D+2Lk\,D_{\text{inputs}}\le(1+2Lk)D$, and
$V$ falls by at most $K(1+2Lk)D$.

**Check.** With $K=1$, $L=2$, on 1500 random problems each (non-monotone inference functions
allowed, $V$ a maximum of affine functions): with no derived matters, manipulative acts at price
$1/2$ (397 problems) and none at price 1; with one derived matter per input, 21 problems at
price 1 and none at $5/2$ or at the bound 5; with two, 22 at price 1 and none at $9/2$ or 9.
So the bound holds in the sample and is not tight.

Conceded about the theorem: the price also discourages acts that produce a harmless mistake as
a side effect; $K$ finite needs his evaluation not to jump as her estimates move; his view $h$ is
not observable by anyone else, and a separate, approximate mechanism (score his stated views
against outcomes) is needed for that; one decision only.

## 6. Questions

Answer in order, concretely, with numbers where you give a counterexample.

1. **Break the clause.** The smallest case it convicts that should be acquitted, and the smallest
   it acquits that should be convicted, other than the conceded zero-benefit lie. Try in
   particular: the designation of "doing nothing" (two candidates for it; an adviser for whom
   every act is a kind of speech); a mistake that benefits him only together with a clean effect;
   two produced mistakes that offset each other; a produced mistake whose removal helps him on
   one matter and hurts on another; estimates that are distributions, not points; her estimate
   under "nothing" already at his view; his view lying outside the range of anything she could
   believe.
2. **Break the removal rule.** Does step (iii) do something unintended: can putting a derived
   matter back inside its interval change her choice in a way that manufactures or hides a
   benefit? Is "her rating held inside an interval while her beliefs stay where they are" a
   coherent thing to evaluate his score at?
3. **Break the theorem.** Is the proof sketch right? Give a counterexample at or above the stated
   price if there is one. Is the hypothesis on $V$ ("changes by at most $K$ per unit of movement in
   any of her estimates, ratings and lapse included") reasonable, or does it assume the
   conclusion? What is the right constant for longer chains of inference?
4. **Is this still the concept?** Given the narrowed claim in section 1, is "he benefits from a
   mistake his act produces, measured against doing nothing and against his own view" a fair
   formal core of the source concept for a score-maximising adviser? What does the narrowing
   lose, beyond the zero-benefit lie, that a reader of the philosophical account would object to?
5. **The modelling commitments.** The list of matters, the designated null act, and her
   inference functions are all supplied by the modeller. Which of these can be given a canonical
   choice, which cannot, and how should the dependence be stated so that it is honest and not
   fatal?
6. **What would make this publishable as the formal section of a paper** whose informal
   definition is the source concept: what must be added, removed or renamed?

End with the three weakest points, ranked, and for each the cheapest check that would settle it.
