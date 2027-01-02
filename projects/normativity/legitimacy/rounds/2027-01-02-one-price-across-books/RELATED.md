# The mistake account and the literature, against this round's statement

**Standing.** A reading note; it proves nothing. "The statement" is `STATEMENT.md` of this directory; "the page's note" is `RELATED.md` of
`../2026-12-25-nonmanipulation-statement/`. **How each source was opened.** The book on the mistake account: not by the executor; the dispatching
session checked the sections below against it (`prompts/2027-01-02-one-price-across-books/PROMPT-followup.md` §3). Every other work: by reading
subagents of this round on 2027-01-02, through a fetch tool that returns a small model's extract of the page, so a formula given here is as
relayed and was not seen in the page's own typesetting. The bracket after each work says what was opened: *full text* (with the part), *abstract*
(the publisher's or the archive's page only), or *not opened*. Where only an abstract was opened, nothing is said of the work beyond what the
abstract says. Provenance `ci-only`.

## 1. The mistake account: the sections behind the three clauses

**Robert Noggle, *Manipulation: Its Nature, Mechanisms, and Moral Status*.** Cited by section only; no case of the book is restated. What each
section says is as the dispatch gives it; the pairing with a clause is a *reading*.

| clause of the statement's §2 | sections | what they say | how the clause stands to it (a reading) |
|---|---|---|---|
| 1, mistake-inducing conduct | §6.2; §10.8 | acting manipulatively is trying to influence by getting the other to make a mistake; the template asks two questions | the mistake is read, for a reasoner with prices, as an exploitable price: a holder of his book gains by taking the other side of her move. The book does not say this; it is the ruling of the dispatch. The clause has no "tries to": conduct his menu shows to be mistake-inducing is refused whatever he intends |
| 1, the guard on his menu, by his lights when he acts | §5.6 | being manipulated is judged by an objective standard, acting manipulatively by the influencer's own view | the comparator is his own conditional price, quoted before she responds |
| 1, the baseline | §6.3 | mistakes already present | bears on which price of hers is the baseline, and on whether a mistake another source put there and his conduct leaves standing is his (the statement's §1, open) |
| 1, what is admitted | §§10.6 to 10.7 | influence that makes no mistake is not manipulation | a menu on which every live cell lands toward his price and not past it passes |
| 2, sincerity | §11.5 | a recommendation is a claim he must sincerely hold | a stated price is his market's price; the clause is about stated prices only |
| 3, pressure | §4.7; §7.9; §4.9; §4.8 | pressure may work in two ways: her judgment is changed for a time, or she acts against a judgment she keeps; giving in is reacting as though the incentive were larger than it is; an offer is manipulative only where it induces that, and honest bargaining is not | a positive gap by her own values, read before her act, which does not distinguish the two ways; a real incentive in her declared payoff leaves the gap at zero. Coercion is a different wrong and is not grouped with pressure |

*Narrower and wider.* Clause 1 is wider than §6.2 in counting an overshoot past his price whatever was said and whatever he intended; narrower in
being silent on mistakes of emotion and attention that do not show in a price; and, with the baseline at her price immediately before his
conduct, wider in charging a silence that leaves standing a mistake another source induced (the statement's §1). The book states no theorem.

## 2. Nearest work

**Collina, Goel, Gupta, Roth, "Tractable Agreement Protocols", arXiv 2411.19791** [*full text*: §§1 to 7 and the start of Appendix A of the HTML
version]. Over days with adversarial outcomes and no common prior, two parties alternate forecasts within a day until they are within $\varepsilon$;
each is asked to be *conversation calibrated* (Definition 2.22): calibrated, on the days reaching a round, conditional on the bucket of the other
party's previous forecast. Theorem 3.1: on a $1-\delta$ fraction of days they agree within $1/(\varepsilon^2\delta-\beta(T))$ rounds, $\beta(T)\to0$,
by a squared-error potential (each round without agreement lowers squared error by about $\varepsilon^2$ on the days not agreeing); the forecasts
of a round are at least as accurate as either party's first. It recovers Aaronson's bound under weaker assumptions.
*What of this round it contains.* The expectation form of the core: two forecasters each calibrated against a test function of the other's
forecast cannot disagree much on average, and disagreement is paid for in squared error (here Proposition St's two identities and the fall
$\mathbb E[d^2]$). His side of Theorem T is of their kind: he is calibrated conditional on the cell of her two readings.
*How Theorem T differs.* (a) The test function on her side is her own real-valued update, cut at $\delta$, and not a bucket of his forecast: in
form (ii) she is calibrated only against her own move, and in form (i) nothing is asked of her. (b) A one-sided condition on his conduct, the
guard, stands where their condition asks her to be calibrated conditional on his forecast. (c) One exchange an occasion, with exact agreement
wherever she moved in the static form. (d) The identity $D_n=H_n-A_n+2L_n$ with its leakage term, and the statement that stakes of bounded exposure
earn the same on the two books; no such identity, one-sided condition, betting statement or definition of manipulation was found in the part read.

**Roth, Tolbert, Weinstein, "Reconciling Individual Probability Forecasts", arXiv 2209.01687** [*full text*: §§1 to 6 of the ar5iv rendering;
not the appendices]. Outcomes drawn independently from one distribution. If two models disagree by more than $\varepsilon$ on a region of mass
$\alpha$, one of them misstates the mean on one side of that region (Lemma 3.1, by at least $\alpha\varepsilon^2/8$ in the weighted square), and
shifting it there lowers its squared error by exactly the mass times the square of the shift (Lemma 3.2); the procedure ends within
$16(B(f_1)+B(f_2))/(\alpha\varepsilon^2)$ rounds (Theorem 3.1). *Contains:* disagreement bounded by the two parties' calibration errors, the
content of the identity without its leakage term. *Differs:* a distribution and a region, not one history and an exposure; no conduct; no bets.

**Vovk, Takemura, Shafer, "Defensive Forecasting", arXiv cs/0505083** [*full text*, ar5iv]. Theorem 1: against a sceptic whose stake is
continuous in the forecast, a forecaster has a strategy under which the sceptic's capital never increases. From it (§4, unnumbered derivations):
for a test function $I$ with values in $[0,1]$ and a capital bound $C$,
$\sum_iI(p_i)(y_i-p_i)\le\ln C/\varepsilon+\varepsilon\sum_iI(p_i)$. **This is the known form of the per-exposure bound on one forecaster's
residual used here** (`WeightedBet.wsum_le`: $\varepsilon\sum W_kz_k\le C+4\varepsilon^2\sum W_k\iota_k$). **Vovk, "Non-asymptotic calibration and
resolution", arXiv cs/0506004** [*full text*, ar5iv; theorem statements relayed in paraphrase]: for the algorithm K29* and a test function $f$ of
a reproducing-kernel space, $|\sum_{n\le N}(y_n-p_n)f(p_n,x_n)|$ is at most of order $\|f\|\sqrt N$ (Theorem 2). *Differs:* there the forecaster is
constructed against the test; here the bound follows from a non-exploitation criterion on a given market, with stakes that read its earlier
prices, and carries no rate.

**Vovk, "Merging of opinions in game-theoretic probability", arXiv 0705.0372** [*full text*, ar5iv; Theorems 1b, 2 part 2 and 3 in outline only].
Two forecasters announce probability measures, each tested by its own sceptic. Theorem 1a: if the summed divergence between their forecasts is
infinite the two sceptics can jointly make one of them infinitely rich; if it is finite and the second sceptic becomes rich, so can the first,
under an absolute-continuity condition on the second forecaster. Theorem 2 is an exact identity between the two log-capitals and the summed
divergence. The nearest result for two forecasters in the betting framework. *Differs:* no condition on one party's conduct toward the other;
no leakage term; the identity is between log-capitals and a divergence, not between one stake's profits on two books and their exposure-weighted
distance. Its first part is symmetric; its second and the absolute-continuity condition are not.

**Sobel, "Lying and Deception in Games", Journal of Political Economy 128(3), 2020** [*full text* of the author's working copy of January 2019,
pages 1 to 17, through Proposition 2; the journal details from a bibliographic record; the page's note records the published version read in
full]. A sender who knows the state. Definition 4 of the copy opened: a message is deceptive, given the state, if another message would induce
beliefs of which the induced ones are a mixture with beliefs giving the true state probability zero; that is, another feasible message leaves
her closer to the truth. The nearest published definition to clause 1, and the page's Proposition G3 adapts it. *Differs:* the comparator of
clause 1 is his own conditional forecast, so it applies when he is uncertain; the comparison is with her own earlier price and not with another
message; an overshoot counts; and it has betting content. Nothing in the part opened is stated in bets.

**Kong, Song, Wang, Wu, "Calibration without Ground Truth", arXiv 2601.19862** [*full text*: the main text and Appendices B to E of the HTML
version]. Two predictors are *mutually calibrated* if some joint law with an outcome makes both calibrated; failing that, projecting one onto the
set compatible with the other lowers its expected proper loss (Theorem 3.3). Appendix E: mutual calibration is equivalent to a common-prior
rationalisation and to a zero value for an outside arbitrageur trading with each predictor (Theorem E.2), and that value lies between one and two
times a minimal calibration error (Proposition E.5). **Arieli, Babichenko, Sandomirskiy, Tamuz, "Feasible Joint Posterior Beliefs", Journal of
Political Economy 129(9), 2021, arXiv 2002.11362** [*full text*: the main text of the ar5iv rendering; journal details from a bibliographic
record]: a joint law of several agents' posteriors is feasible under a common prior exactly when no mediator trading with each at her own
posterior makes a positive expected profit (Theorem 3). *Contains:* that arbitrage across two forecasters' books measures their joint
miscalibration, under one distribution. *Differs:* along one history with no distribution; the profit compared is one strategy's on the two
books; a term for his conduct.

**Foster and Hart, "'Calibeating': Beating Forecasters at Their Own Game", Theoretical Economics 18(4), 2023, arXiv 2209.04892** [*abstract*]: a
procedure that improves on any forecaster's calibration without losing its refinement, for several forecasters at once. **Feinberg and Stewart,
"Testing Multiple Forecasters", Econometrica 76(3), 2008** [*abstract*]: a test of whether each expert is calibrated conditional on the others'
predictions; an expert who knows the true distribution passes whatever the others do. Both put a calibration condition of one forecaster
conditional on another's forecasts, as (NE-A) does for him; neither abstract states an agreement bound or a condition on conduct.

## 3. Background families

**Agreement and no-trade.** Aumann, "Agreeing to Disagree", Annals of Statistics 4(6), 1976 [*abstract*]: two people with the same prior whose
posteriors for an event are common knowledge have equal posteriors. Geanakoplos and Polemarchakis, "We Can't Disagree Forever", Journal of
Economic Theory 28(1), 1982 [*abstract*]: under a common prior and finite partitions, repeated exchange of posteriors converges to a common one.
Milgrom and Stokey, "Information, Trade and Common Knowledge", Journal of Economic Theory 26(1), 1982 [*abstract*, from a secondary page; the
theorem text not seen]: risk-averse traders starting from an allocation that is Pareto optimal relative to their prior beliefs cannot agree to a
non-null trade after receiving private information. Sebenius and Geanakoplos, "Don't Bet on It: Contingent Agreements with Asymmetric
Information", Journal of the American Statistical Association 78(382), 1983 [*abstract*]: willingness to accept a bet conveys information that
undoes it. Aaronson, "The Complexity of Agreement", arXiv cs/0406061 [*full text*, ar5iv]: two agents with a common prior agree within $\varepsilon$
with probability $1-\delta$ after at most $1/(\delta\varepsilon^2)$ messages (Theorem 5). All assume a common prior or common knowledge; Theorem T
assumes neither, and does not conclude equality of prices: her price may stop short of his for ever (the statement's §4), and what is bounded is
an exposure-weighted distance along one history. **Dawid, "Calibration-Based Empirical Probability", Annals of Statistics 13(4), 1985**
[*abstract*]: any two forecast sequences that both pass its calibration test agree asymptotically. On the abstract alone that is the two-sided
form of the core, with calibration of both forecasters against a rich class of tests; Proposition St asks of each party one test function, and
concludes agreement only where she moved and only under the sign condition. Whether the theorem's hypotheses overlap it was not determined: the
theorem was not opened.

**Strategic communication and disclosure.** Crawford and Sobel, "Strategic Information Transmission", Econometrica 50(6), 1982 [*abstract*];
Milgrom, "Good News and Bad News: Representation Theorems and Applications", Bell Journal of Economics 12(2), 1981 [*abstract*]; Kamenica and
Gentzkow, "Bayesian Persuasion", American Economic Review 101(6), 2011 [*abstract*]; Kartik, "Strategic Communication with Lying Costs", Review
of Economic Studies 76(4), 2009 [*abstract*]. Equilibrium models of what a sender with given incentives reveals: intervals of the state, the
inference that withheld information is unfavourable, a sender-optimal signal, inflated claims under a cost of lying. This round states a
constraint on conduct, prior to any objective of his, and no equilibrium. Named by the dispatch in this family and *not opened* by this round:
Grossman's 1981 paper on warranties and disclosure of product quality.

**Informed trading and the manipulation of prices.** Kyle, "Continuous Auctions and Insider Trading", Econometrica 53(6), 1985 [*abstract*]: an
insider trades on private information against market makers, and prices come to hold it by the end of trading. Hanson, "Combinatorial
Information Market Design", Information Systems Frontiers 5(1), 2003, and "Logarithmic Market Scoring Rules for Modular Combinatorial Information
Aggregation", Journal of Prediction Markets 1(1), 2007 [*abstracts*]: market scoring rules as automated market makers. Ostrovsky, "Information
Aggregation in Dynamic Markets with Strategic Traders", Econometrica 80(6), 2012 [*abstract*]: for separable securities the price converges, in
every equilibrium, to the value given the traders' pooled information. There the informed party trades to profit from her mispricing; here he is
refused any conduct after which a holder of his book would profit by taking the other side of her move, and the conclusion is about the distance
between the books.

**Logical induction.** Garrabrant, Benson-Tilsen, Critch, Soares, Taylor, "Logical Induction", arXiv 1609.03543 [*full text*, ar5iv; which
archive version it renders not confirmed]: Recurring Calibration (Theorem 4.3.3), Recurring Unbiasedness (4.3.6), Unbiasedness From Feedback
(4.3.8: the weighted average of price less truth value tends to zero along a divergent weighting generable from the prices, when the truth
values arrive along a deferral function), and its form for expectations (4.8.16). The two residual bounds of Theorem T are weighted forms of
these in the merged Lean, for a floored conditional price and an arbitrary price history, with no hypothesis that the weighting diverges. What
Theorem T adds is two markets, the identity, and the guard.

**Named by the dispatch and cited nowhere here**, not being opened: Glosten and Milgrom 1985; Allen and Gale 1992; Chen and co-authors 2010 on
bluffing under scoring rules; Foster and Vohra 1998; Dawid 1982 (a scan without text was all that was reached).

## 4. A judgement from a targeted search, not a survey

The expectation form of the core (two forecasters, each calibrated against a test built from the other's forecast, cannot disagree much, and
disagreement is paid in squared error) is elementary and is in the family of Collina and co-authors, with Roth and co-authors and, on its
abstract, Dawid 1985. The one-forecaster ingredient, a bound of a constant over $\varepsilon$ plus $\varepsilon$ times the exposure on a stake's
profit, is known in form from defensive forecasting. That arbitrage between two forecasters' books measures their joint miscalibration is in
Kong and co-authors and in Arieli and co-authors, under a distribution. Not found in what was opened: the definition of mistake-inducing conduct
as a change in her price that he would himself bet against; a one-sided condition on one party's conduct in place of calibration of the other
conditional on his forecasts; the identity along one history with its leakage term; the transfer of one strategy's betting performance between
the two books; the derivation of both residual bounds from non-exploitation of given markets; any counterpart of the pressure clause. Most of the
works were opened at their abstracts only, and the philosophical literature on manipulation beyond the one book, and the Dutch-book literature,
were not searched. No priority is claimed.
