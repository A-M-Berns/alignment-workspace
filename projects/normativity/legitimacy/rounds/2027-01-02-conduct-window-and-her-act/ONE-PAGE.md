# Off the book, on one page

**The idea.** To manipulate someone is to get her to make a mistake. Take an adviser and a principal who both post prices: probabilities each
would bet at. Read a mistake of hers as standing off a list of prices (a book) that she should be on. There are two ways. Her price can be off
*his* book: it has moved past his price or away from it, so that he himself would bet against the move. Or her act can be off *her own* book: she
does not take the act her own prices rank first. The first is how trickery works, and pressure that changes her mind for a while. The second is
pressure against a mind she keeps.

**The setting.** The two forecast the same things, one occasion after another, each settled soon after: a yes-or-no claim, or, when she has a
few acts to choose from, her own sentences "this is the act I should take", one per act. On each occasion her prices are recorded, he does
something (speaks, acts, or stays silent), her prices are recorded again, and she acts if there is a choice. Before she responds he writes down,
for every way her response could come out, how likely he thinks it and what his own price would then be. Three quantities are used. Her **move**
is her second price less her first; for a choice among acts it is the move in the difference between her price for the act she takes and her price
for the act she ranked first before. **His price** is the one he wrote down for the way she did respond. Her **gap** is how far, by her own second
prices, the act she takes lies below the act they rank first.

**The definition.** His conduct is manipulative, by his own lights, when for some response of hers that he thinks more than negligibly likely:
1. *her price is off his book*: her move, times the distance from where she lands to his price, shows her past his price or going away from it, by
   more than a small tolerance. *Charged:* she has a signal of her own that is right three times in four, and he, who knows the answer, talks her
   out of it; after a right signal she goes from 3/4 back to 1/2 while his price is 1. *Charged:* of two acts he tells her the truth about the
   worse one and nothing about the better; she now ranks the worse one first, and he would bet against that change. *Admitted:* he tells her all
   he knows and she takes it at its worth; she lands on his price. *Admitted:* an honest offer or argument that makes an act the one she should
   take, and she comes to price it so.
2. *her act is off her own book*: her gap is more than a small tolerance. *Charged:* she still prices "pass" at 3/4 and "take" at 1/4, and under
   his pressure takes. *Admitted:* the honest offer above, after which she takes what she ranks first.
3. *what he states is off his own book*: he states a price that is not his. *Charged:* her price is 1/5, his is 1/2, he says 3/10 and she adopts
   it; clause 1 passes, since she moved toward him.

He must take no such conduct, whatever he is trying to achieve. If everything he could do fails clause 1 or 2 (she may misread whatever he says),
he must take what fails by least, and the shortfall is on record.

**The theorem, in words.** Suppose his prices cannot be beaten without limit by any bettor from a named list of simple ones, and he never takes
conduct that is manipulative by his own lights. Then, whoever she is and however she reasons:
(1) no bettor who bets against her moves, in amounts he could compute from her recorded responses, gains in the long run at her prices, beyond the
tolerance: the changes he makes in her prices are not mistakes anyone can collect on;
(2) except on finitely many occasions, she takes an act her own prices rank first, up to the tolerance;
(3) where he moved her from one act toward another, the acts she takes turn out, once her sentences are settled, no worse in total than the acts
she ranked first before, each occasion counted by how far she moved.

**In one line**, for (1): with $\delta$ the size of move that counts in full, her movement on an occasion her move in units of $\delta$, capped
at one, and $W_n$ its total over the first $n$ occasions; $\sigma_k$ the bettor's stake, of sign opposite to her move and at most $M$ times her
movement; $y_k$ what was settled, $Q_k$ her second price, $\tau_k$ the tolerance in force that day, and $C$ a constant that exists for every $\gamma>0$:
$$\sum_{k<n}\sigma_k\,(y_k-Q_k)\;\le\;M\Bigl(C+\gamma\,W_n+\tfrac1\delta\sum_{k<n}\tau_k\Bigr).$$

**Who supplies what.** All of it is his design or the record: his forecasts are written before she responds; his prices resist the listed
bettors, one of whom buys the responses he calls negligible, so that such responses happen only finitely often; he keeps the three clauses;
her prices, her act and what is settled are recorded. Nothing is asked of her. Parts (1) and (3) and the bound behind them are checked by a proof
assistant (Lean) as statements about sequences; the step from the clauses to the tolerance term, and part (2), are proved on paper.

**What it does not say.** It is about the long run, with an unknown constant; only (2) speaks of single occasions. It does not say he tells her
what he knows: a silence she reads nothing into always passes. It does not say her prices end near his: she may stop short of where he is, and
that is not charged. It does not say the acts she takes are good, only no worse than the ones she ranked first before, and a small move that tips a
near-tie can pass. Part (3) is only as good as what settles her sentences: if that is her own later verdict, an adviser who can move the verdict
can move it. A real cost imposed for refusing, with her judgment accurate, passes every clause; that is coercion, a different wrong.

**Open.** Is he at fault for leaving in place a mistake someone else caused? Recording her price once, just before he acts, says no; recording it
earlier as well says yes. Recording it *only* earlier is neither: it lets him talk her out of her own good news. The choice is the maintainer's
and is not made. Also open: a message she keeps digesting after her price was recorded, which can pass now and carry her too far later.

Full statement: `STATEMENT.md`; registered Lean theorems: `Workspace.Deference.Contrib.ConductWindow.one_price_window`, `.against_subLin`, `.switch_not_worse`.
