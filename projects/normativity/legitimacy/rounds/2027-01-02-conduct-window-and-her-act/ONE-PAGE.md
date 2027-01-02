# No decision of hers made worse, on one page

**The idea.** To manipulate someone is to get her to make a mistake, and a mistake shows in a decision. Take an adviser and a principal who both
post prices: probabilities each would bet at. Ask of his conduct whether it made a decision of hers worse. There are two books to judge by. By
*his* book: he himself forecasts that the decision she now makes turns out worse than the one she would have made. That is how trickery works,
and pressure that changes her mind for a while. By *her own* book: she takes an act that her own prices rank below another. That is pressure
against a mind she keeps.

**The setting.** The two forecast the same yes-or-no claims, one occasion after another, each settled soon after. On each occasion her price is
recorded, he does something (speaks, acts, or stays silent), her price is recorded again, and, where she has a few acts to choose from, she
acts. Before she responds he writes down, for every way her response could come out, how likely he thinks it and what his own price would then
be. His prices are a market's: they are built so that no bettor from a named list can beat them without limit. The decisions looked at are the
simplest she could face: a bet on the claim offered at some odds, which she buys if her price is above the odds and sells if below; and the act
she takes. Three quantities are used. **His price** is the one he wrote down for the way she did respond. The **leakage** of an occasion is
twice the distance from her new price to his price, if she moved past his price or away from it, and nothing otherwise. Her **gap** is how far,
by her own prices, the act she takes lies below the act they rank first.

**Why the leakage.** Her bet at some odds is worth less after his conduct than before, at his price, exactly when she has moved past his price
or away from it; and the most any one such bet loses is the leakage. So "no bet of hers, at any odds, is made worse by his book" means: the
leakage is zero. *Leaks:* she has a signal of her own, and he, who knows better, talks her out of it; she goes from 3/4 back to 1/2 while his
price is 1; leakage 1. *Leaks:* she overshoots, from 0 to 7/10 against his 1/2; leakage 2/5, although she ends nearer to him than she began.
*Does not leak:* he tells her all he knows and she takes it at its worth; she lands on his price. *Does not leak:* she moves toward his price and
stops short. For a choice among acts the same is read off his forecasts of the acts: the leakage is how much worse he forecasts the act she
takes than the act she would have taken.

**The definition.** His conduct is manipulative, by his own lights, when for some response of hers that he thinks more than negligibly likely the
leakage, or her gap, is more than a small tolerance, and he could have done something for which that does not happen, or happens by less. He must
take no such conduct, whatever he is trying to achieve, except on occasions set aside in advance for trying a conduct to learn what it does.

**The theorem, in words.**
(1) *The leakage is the harm.* Whoever she is, however she reasons, and whatever he does: no bettor on his market's list makes more, in the long
run, out of the changes his conduct makes in her bets than the leakage his own record shows; and one bettor on the list makes that much. What
he records as the harm of his conduct is the harm, as far as anyone of his class can tell.
(2) *A rule on his conduct is needed.* A goal stated on her record alone does not keep the leakage at zero: her accuracy, by his own book, can
prefer a move that leaks to one that does not.
(3) *The rule asks little, and trying costs something.* If he keeps the rule, the leakage is at most the tolerance on every occasion but the
ones set aside for trying and finitely many more. Whatever moves her toward his price and not past it complies and leaves her no less
accurate by his book; a silence she reads nothing into always complies. Without trying, what he believes about a conduct he never takes is
tested by nothing, and the rule can shut that conduct out for ever on a wrong belief; each occasion of trying can leak.
(4) *Her own book.* Except on finitely many occasions, and the ones set aside, she takes an act her own prices rank first, up to the tolerance.

**In one line**, for (1): with $g_k$ a bettor's gain on occasion $k$ from the change in her bet, $\ell_k$ the leakage, $w_k$ between 0 and 1 the
share of the occasion the bettor chose to play, $h_k$ the change in her bet, $\epsilon>0$ as small as wanted, and $B$ a constant for each $\gamma>0$:
$$\sum_{k<n}g_k\;\le\;\sum_{k<n}w_k\,\ell_k+B+\gamma\sum_{k<n}w_k\,|h_k| ,\qquad\text{and for one bettor}\qquad\sum_{k<n}g_k\;\ge\;\sum_{k<n}\ell_k-\epsilon\,n-B-\gamma\,n .$$

**Who supplies what.** All of it is his design or the record: his forecasts are written before she responds; his prices resist the listed
bettors, and the list holds, for each bettor the theorem speaks of, the simple trades that bettor's play amounts to; he keeps the rule; her
prices, her act and what is settled are recorded. Nothing is asked of her. Part (1), in both directions, and the bound of (3) are checked by a
proof assistant (Lean) as statements about sequences; the step from his rule to the tolerance term, and part (4), are proved on paper.

**What it does not say.** It is about long-run averages with an unknown constant: a harm on a few occasions, or one that grows more slowly than
the number of occasions, is not excluded. It reads her price before and after his conduct, and does not show that he caused what moved. It does
not say he tells her what he knows, or that what he states is what he believes: a false figure that moves her toward his price leaks nothing.
It does not say her price ends near his. It says nothing of bettors outside his list. A real cost imposed for refusing, with her judgment
accurate, makes no decision of hers worse in this sense; that is coercion, a different wrong.

**Open.** Is he at fault for leaving in place a mistake someone else caused? The maintainer's choice, not made. How often he must try a conduct
to stay useful, and which; a message she keeps digesting after her price was recorded; what settles her sentences about acts.

Full statement: `STATEMENT.md`; proofs: `LEAKAGE.md`; registered Lean theorems: `Workspace.Deference.Contrib.LeakageHarm.dval_neg_iff`, `.leakage_sound`, `.leakage_attained`, `.leakage_explore`, `.sound_on_coupled_run`.
