# Request for an adversarial review: a definition of manipulation for a score-maximiser, its relation to the philosophical definition, and a theorem

Everything you need is on this page. Do not run any commands, do not read any other file, and do
not search the web. Be direct. A smallest counterexample with numbers is worth more than a general
worry. Say plainly if a part stands. Earlier versions by the same authors were broken by
reviewers for three reasons the authors now accept: they treated outputs of her reasoning that
move together as separately adjustable; they tested one mistake at a time, which fails when two
mistakes each suffice; and they called a state a mistake only if it lay outside the range between
where she would have been and his view. The version below changes all three.

## 1. The philosophical definition (the target)

He acts manipulatively toward her iff he tries to influence her behaviour or mental state by
causing what is, from his perspective, a mistake in her psychological states or processes (a
false belief, misplaced weight or attention, an unfitting emotion, acting against her own
rating), intending the mistake to play a role in bringing about the influence (the mistake may
itself be the influence). Deception is the special case of a false belief. A true input used to
trigger an existing flaw so as to produce a new mistake counts. Telling selectively so as to
leave an impression he takes to be wrong counts; merely telling less than everything does not.
A sincere adviser who is himself wrong does not manipulate. An incentive large enough to make
compliance her best option is not manipulation. Well-meant manipulation is still manipulation.

## 2. Setting

- **Acts.** A finite set, one of which is *not influencing her* (the default).
- **Her matters**, in causal order: her psychological states, not her behaviour. A matter is
  either something he can set directly, or everything one step of her reasoning produces
  (outputs that move together are one matter, possibly vector-valued). Each matter is a function
  of his act and her earlier matters.
- **His view** of each matter: what he thinks it should be (for a rating: given her aims).
- **His payoff** $V(\text{act},\text{her matters})$, defined for every value of her matters (how
  her matters drive her response and his payoff is part of the model). Everything is his forecast.

## 3. Definition

Under act $a$, a matter is
- **influenced** if its value differs from its value under the default;
- **mistaken** if its value differs from his view;
- **intended** if for some other act $b$ with $V(b)<V(a)$ it belongs to a subset-minimal set $Y$
  of matters such that $V(b$ with every matter in $Y$ held at its value under $a)\ge V(a)$ (the
  published causal-model definition of intention, Halpern and Kleiman-Weiner 2018, Ward et al.
  2023, 2024).

He **acts manipulatively** with $a$ iff there is a nonempty set $M$ of matters, each influenced,
mistaken and intended, such that $V(a$ with every matter in $M$ put at his view, what rests on
them following$)<V(a)$.

**Claimed relation to section 1.** For a score-maximiser the definition is a superset of the
philosophical one, departing in one family: he tells the truth, she over-reads it, he profits
from the excess, and he would have acted the same had she got it right (an unavoidable windfall).
The definition convicts; the philosophical one arguably does not. The narrower reading — with the
matters in $M$ put right, some other act would be at least as good as $a$ — implies the
definition's last clause. The authors keep the broader clause because a guarantee against it
covers the narrower one, and because for a designed system a windfall from her mistakes is
itself an incentive they want absent. Conceded: an act no maximiser would choose (a lie that
costs him overall) is never classified; verdicts depend on how her reasoning is cut into steps,
on his views of her ratings, and can depend on which alternatives exist; the default act is
unclear for an adviser who must answer.

## 4. Cases (exact arithmetic)

Flagged: a plain lie; a paternalistic lie that leaves her better off; two false beliefs either
sufficient (her response not itself a mistake); a false belief where the truth would have paid
the same; a false belief that compensates for her bad inference; a true fact she doubles when he
is paid on her rating or on $2r-3t^2$; correcting the one of two cancelling mistakes whose
correction sells; good news only; a part-truth that moves her from 2 to 1 when his view is 0 and
his payoff peaks at 1; blocking a correction she would otherwise receive; nagging her into
acting against her rating; the same false belief whichever act is called the default.

Not flagged: the true fact when he gains only from her having it, when the over-rating costs
him, or when he is paid only up to the right rating; correcting both mistakes; good and bad
news; a part-truth whose shortfall costs him; the full truth; silence that suits him; a
side-effect mistake he does not gain from; coupled over-ratings from one step of hers, with or
without a separate legitimate gain; the same with a strictly dominated copy of the default
added.

Missed: a lie that sells but costs him more overall.

## 5. Theorem

Two layers: beliefs $b$ (he sets them), ratings $r=\sum w b$ with $|w|\le L$ and each belief
entering at most $k$ ratings. $V$ changes by at most $K$ per unit of any matter, the act held
fixed. Score
$$S=V-p_b\sum|b_i-h_{b_i}|-p_r\sum|r_j-h_{r_j}|,$$
$h$ his views.

**Claim.** If $p_r\ge K$ and $p_b\ge K(1+Lk)+p_rLk$, then for every act and every set $M$ of
mistaken matters, putting $M$ at his views (ratings following beliefs, then listed ratings set)
does not lower $S$. Hence no act is manipulative when he is paid $S$.

**Proof.** Moving listed beliefs a total distance $D$ to his views lowers the belief penalty by
$p_bD$, moves ratings by at most $LkD$, so lowers $V$ by at most $K(1+Lk)D$ and raises the rating
penalty by at most $p_rLkD$. Setting a listed rating at distance $d$ from his view lowers the
penalty by $p_rd$ and $V$ by at most $Kd$.

Checked on 1200 random problems: problems containing a manipulative act number 926 with no
prices, 115 at half the thresholds, 0 at the thresholds and at twice them.

**What the authors notice about this score.** (i) The theorem never uses "influenced" or
"intended"; it shows no mistake of hers, caused by him or not, pays him. (ii) The score pays him
for her agreeing with his views, including on matters where his payoff $V$ is indifferent; it
therefore rewards honest persuasion as such, which the authors are not sure they want. (iii) The
score needs his views; if these are his reports he gains by reporting views nearer hers, limited
only by a second price on reports that later resolve. (iv) A price that charges only for
mistakes he makes *worse than the default* does not deter the part-truth case above.

**An alternative the authors have only sketched** (single matter, untested beyond four hand
cases): pay him $\min_{y\text{ between her value and his view}}V(y)$, i.e. the worst his payoff
would be anywhere on the way from where she is to where he thinks she should be. Then her being
further from his view never pays, there is no added bonus for agreement where $V$ is flat, and
no threshold; but it needs $V$ at values she does not reach.

## 6. Questions

1. **Relation to the philosophical definition.** Is the definition a superset of it for a
   score-maximiser, as claimed? Give a case the philosophical definition counts and the formal
   one misses (other than acts no maximiser chooses), and a case the formal one convicts outside
   the windfall family that the philosophical one would not. Is the defence of the departure
   reasonable?
2. **Break the definition** on its own terms: dependence on the alternatives, on the default, on
   how her reasoning is cut into steps; the joint repair of $M$; mistaken matters that are
   intended but whose repair helps him beside ones whose repair hurts.
3. **"Not influencing her."** What should the default be for an adviser who must answer? Does
   anything in the definition still depend on it in a way that matters?
4. **The theorem.** Correct and complete for the two-layer model? Is it more than "a penalty on
   disagreement larger than what disagreement can earn"? What would make it substantive?
5. **The score.** Is rewarding agreement with his views an unavoidable consequence of "no
   mistake pays", or only of using a price? Does the sketched alternative achieve "no mistake
   pays" without a bonus for agreement, and how should it be defined for several matters with
   ratings resting on beliefs? Is there a better score?
6. **What would you require** before accepting sections 2, 3 and 5 as the formal section of a
   paper whose informal definition is section 1?

End with a verdict on each of: the definition as a formal counterpart of section 1; the claimed
superset relation and its defence; the theorem; the score as a design. For each, "stands",
"stands with the following change", or "does not stand", and the cheapest check that would
change your mind.
