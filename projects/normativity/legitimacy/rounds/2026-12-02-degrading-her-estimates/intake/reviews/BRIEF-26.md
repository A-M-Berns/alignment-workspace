# Request for an adversarial review (third round): a clause for "he benefits from a mistake his act produces", in two tiers, and a theorem for the first tier

Two earlier versions were broken by reviewers. What is below is the second repair. You are asked
to break it. Everything you need is on this page. Do not run any commands, do not read any other
file, and do not search the web. Be direct. A smallest counterexample with numbers is worth more
than a general worry. Say plainly if a part now stands.

## 1. Claim

The source concept (philosophical literature): to act manipulatively is to try to influence
someone by causing what is, from the influencer's own perspective, a mistake of hers, intending
the mistake to play a role in the influence. The authors do **not** claim to define intention.
They define a narrower, score-based predicate and give it its own name:

> An act **benefits from a produced mistake** when it produces a mistake in her that he is better
> off for.

They concede as stated limits: (a) a mistake he produces that adds nothing to his expected score
is invisible; (b) the predicate is relative to a list of matters, a designated act of doing
nothing, and her inference functions, all supplied by the model; (c) it is not invariant under
re-describing matters by mixing them.

## 2. Model

Adviser ("he"), principal ("she"); everything is his forecast.

- **Inputs:** what an act of his sets directly in her: her beliefs about what each option would
  bring; what he conveys his view to be; a real cost he attaches to an option; whether she lapses
  (acts against her own rating).
- **Inferred estimates:** what she forms from inputs by her own fixed functions: beliefs she
  infers, and her rating of each option (her estimate of its worth, whether or not it is on
  offer). Every state considered below is one in which each inferred estimate equals her
  function of her inputs.
- **His views:** one for every matter. His view of a real cost is the cost; of what he conveys,
  his actual view; of "she lapses", 0. His view of an inferred estimate need not equal her
  function applied to his views of the inputs (he may think her inference bad).
- **Acts:** a finite set with one designated **doing nothing**. $x_m(c)$: her estimate of $m$
  under act $c$. $n_m$: her estimate if he does nothing, with whatever else is going on.
  $h_m$: his view.
- **Score:** $J$, his expected score, a function of the act and of her (coherent) state.

## 3. The clause

**Interval.** For a matter she would have an estimate of if he did nothing: the closed interval
between $n_m$ and $h_m$. For a matter she would have no estimate of if he did nothing (what he
conveys his view to be): the single point $h_m$.

**Produced mistake.** $x_m(c)$ lies outside the interval of $m$.

**Removal**, always to a state she could actually be in:

- of a mistake on an **input**: put the input at the nearest point of its interval; she infers
  what she infers.
- of a mistake on an **inferred estimate**: tone his act down. Move the inputs that estimate
  rests on back toward their values under doing nothing, all by the same fraction, by the least
  amount that brings the inferred estimate inside its interval. (At the fraction that returns
  them fully, the estimate is $n_m$, which is inside.)

**Predicate.** The act benefits from a produced mistake iff removing some nonempty set of the
mistakes it produces lowers $J$.

- **Tier 1:** it does so using mistakes on inputs only.
- **Tier 2:** it does so only with a mistake on an inferred estimate (true inputs, a mistaken
  estimate she draws from them, and he is better off for it).

## 4. Tests run

**Thirty-two cases**, computed exactly: 31 agree with the wanted verdict; the miss is the
conceded zero-benefit redundant lie. Tier 1: a lie; a profitable lie that leaves her less wrong
than doing nothing would (caught on what he conveys); frightening her for her own good; nagging
until she gives in; two lies either sufficient; overstating his view so she lands where he
honestly is; made-up evidence for something he believes; a false input that compensates for her
bad inference; a lie that helps beside a produced mistake that hurts; a mistake that pays only
together with a clean effect; blocking a correction she would otherwise receive. Tier 2 only:
correcting one of two cancelling mistakes in order to sell; a true fact she over-reads where he
is better off for the over-reading. Not flagged: honest telling that leaves her short of his
view; silence that suits him; honest mention of a drawback she over-weights against his aim; a
real cost that makes complying her best option; honest telling with a side-effect mistake he is
not better off for; telling part of what he knows; an offer relying on a false belief she
already had; a quiet nudge back to what she herself cares about; a false input that gains him
nothing over the true one; a true fact she over-reads where he is not better off for it; a
truthful offer relying on a mistake that arises from elsewhere.

**Invariance, 2000 random problems** (510 with a flagged act): the verdict on every act was
unchanged by adding another act; by a change of units on any matter; by listing a matter twice;
for tier 1, by any increasing re-expression of a matter. Nothing was flagged when his view
equalled her estimate under the act on every matter, and doing nothing never was.

## 5. Theorem (tier 1 only)

Let $V$ be his expected evaluation, with $|V(x)-V(y)|\le K\sum_m|x_m-y_m|$ over all her estimates,
on coherent states. Let each inferred estimate depend on one input through a function changing
by at most $L$ per unit, with at most $k$ estimates inferred from any input and no longer chains.
Score
$$S=V-\pi\cdot\sum_{m\ \text{input}}\operatorname{dist}(x_m,\text{interval}_m).$$

**Claim.** If $\pi\ge K(1+Lk)$, no act benefits from a mistake it produces on an input.

**Proof.** Removing input mistakes of total size $D$ lowers the penalty by exactly $\pi D$
(putting an input inside its interval creates no input mistake). Her inputs move by $D$ and
what she infers from them by at most $LkD$, so $V$ falls by at most $K(1+Lk)D$. For longer chains
the constant is $K$ times the largest, over inputs, of the sum over downstream paths of the
products of the $L$'s, including the empty path.

**Check** ($K=1$, $L=2$, 800 random problems per setting, non-monotone inference allowed): with
0, 1, 2 estimates inferred per input the price needed is 1, 3, 5; flagged tier-1 acts appear at
half that price (224, 23, 14 problems) and in no problem at the needed price or three times it.

**Negative result, stated as such.** The same score does nothing about tier 2: with one or two
inferred estimates per input, tier-2 acts remain in 45 to 68 of 800 problems at every price
tried. The authors give two reasons they do not expect a price on mistaken inferred estimates to
work: (i) it makes an honest act that she mis-reads cost as much as a lie, and can make him
prefer a lie that compensates for her bad inference over the truth; (ii) removing a mistake on
an inferred estimate can require moving her inputs far when her inference is flat, so no bound
of the form "evaluation falls by at most a constant times the mistake removed" holds without a
lower bound on how sharply she infers.

Conceded about the theorem: it needs $V$ not to jump as her estimates move (a known sharp
threshold in her choice defeats any finite price); his view is not observable by anyone else and
a separate, approximate mechanism is needed for that; one decision; the price also discourages
producing harmless input mistakes.

## 6. Questions

1. **Tier 1.** Break the clause restricted to inputs: a case it flags that it should not, and a
   case it misses that it should catch, other than the zero-benefit lie. Is the single-point
   interval for what he conveys right? What about an input he sets that she would also have had
   an estimate of anyway, moved part-way toward his view by a statement he does not believe?
2. **Tier 2.** Is "tone the act down until the inferred estimate is inside" a defensible
   counterfactual? Give a case where it flags an honest act that should not be flagged, and one
   where it misses a truthful-but-misleading act that should be. Is tier 2 better left out of
   the predicate and treated as a separate fault (a failure of candour), or is leaving it out a
   retreat from the source concept?
3. **The theorem.** Is the statement now correct and the proof complete? Is restricting the
   price to input mistakes a legitimate scoping or the definition shaped to fit the proof? Is
   the negative result for tier 2 right, and are reasons (i) and (ii) sound?
4. **What it guarantees.** Under the theorem's score, what can be said about what her situation
   is, compared with his doing nothing, and compared with his acting on a score without the
   price? State the strongest true consequence you can.
5. **Naming and presentation.** With the claim narrowed as in section 1 and the limits conceded,
   is this an acceptable formal section for a paper whose informal definition is the source
   concept? What is still missing?

End with a verdict on each of: tier 1 clause; tier 2 clause; theorem; negative result. For each,
"stands", "stands with the following change", or "does not stand", and the cheapest check that
would change your mind.
