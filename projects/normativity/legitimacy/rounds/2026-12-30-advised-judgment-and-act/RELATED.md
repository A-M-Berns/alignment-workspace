# The account formalised, and the trust literature, against this round's statement

**Standing.** A reading note; it proves nothing. "The statement" is `STATEMENT.md` of this directory; "the page" and "the page's related-work note" are
`STATEMENT.md` and `RELATED.md` of `../2026-12-25-nonmanipulation-statement/`, whose work numbers are used here. This round opened no outside text. Provenance
`ci-only`.

## 1. The mistake account: the sections behind the three coordinates

**Robert Noggle, *Manipulation: Its Nature, Mechanisms, and Moral Status*** (Oxford University Press, 2025; work 20 of the page's note). *Opened:* **not by
this round.** The section numbers below, and what is said of their content, are as this round's dispatch gives them
(`prompts/2026-12-30-advised-judgment-and-act/PROMPT.md` §2.2), where the dispatching session reports its own reading of the book; the executor verified
none of them. The pairing of a section with a coordinate is the dispatch's reading, restated here as a reading; the wording is this round's, and no case of
the book is restated.

| sections, as the dispatch gives them | what the dispatch says of them | how the statement's coordinates stand to it (a reading) |
|---|---|---|
| §10.8 | the account's template for an influence asks two questions: whether the influence works on behaviour directly and impedes her from doing what she judges there is most reason to do; whether it induces a mental state that is mistaken | the first is a positive **gap by her own values**, measured against the ranking she posts before her act; the second is a worsening of **her judgment**, here her beliefs (the page's belief coordinates) and her ranking ($J$, the regret of the act it recommends). The residue answers to neither question |
| §11.5 | a recommendation, explicit or implicit, is treated as a claim that the option is a good choice for the recipient, and induces a mistake when the recommender does not sincerely regard it so | a recommendation that moves her posted ranking toward a worse act is charged on the judgment coordinate; one that moves her act and not her posted ranking is charged on the gap, or, where her values do not separate the acts, only on the third coordinate |
| §§10.6, 10.7 | an influence that only breaks a tie between options equal in all she cares about induces no mistake, and is put under a different wrong | where the acts her values tie are equal in fact, the residue is $0$ and no coordinate is charged. The statement's §4 instance is the other case: acts tied by her values that differ in fact. **The dispatch reports that none of these sections discusses options tied by her belief that the influencer knows to differ**; the steering clause is this round's, and is not attributed to the account |
| §4.8 | pressure that makes her act against a mistaken judgment and choose better is still counted | the gap is guarded in its own right and not netted against the regret: the statement's §6, the row "no netting" (the page's inverse case in the values read of her) |
| §4.7 | the account is neutral between pressure that distorts her judgment and pressure against a judgment she keeps | which of the two coordinates carries the charge is fixed by the reading time and by nothing else (the statement's §2, last paragraph; the page's Proposition Inv); their sum with the residue is the regret on either reading |

*Against the statement.* (i) *That result:* none; as the page's note records, the book states no theorem. (ii) *An adaptation:* none is claimed.
(iii) *Not in it, on the dispatch's account of it:* the split of her regret by attributed values; the residue as a selection effect in her values; the
instance in which the two questions of the template are both answered "no" and what she does is worse; the choice among third coordinates and the help each
forbids. The earlier readings of §§4.5, 4.7 to 4.9, 5.6, 6.2 to 6.4, 7.6 and 7.9 are in the page's note, §5, on the same footing.

## 2. The trust literature the page cites, against the statement's §7

No new work is cited. Each entry is read as far as the page's note read it.

| work | what it gives (the page's note, at the place named) | against Proposition E |
|---|---|---|
| work 21, *Logical Induction* (§6 of the page's note): Theorem 4.8.16 | expectations of logically uncertain variables are unbiased on average along a weighting when values arrive by feedback; no conditional expectation given an event or an action is defined there | clause (a) is of that kind, for securities conditioned on a kind of start; the form used is the merged `CalledOffBet.Bet.unbiased` and `CalledOffLearner.menu_unbiased`, applied to her market under the hypothesis (Q-NE) |
| work 2, Foster and Hart, *Proper Calibeating* (§1) | a procedure whose forecasts do as well as a reference's in every bounded decision problem, when the reference's output is announced every period | the comparison "as well as acting on the reference" is of that shape; Proposition E is about her own expectation of her regret, constructs nothing, and has the reference only on the sampled stretches |
| work 22, choosing by conditional expected value with exploration (§6) | no proved public statement that such an agent's average reward is at least each fixed action's; the fairness condition; the known failures | Proposition E needs nothing of how she chooses. Lemma C (the statement's §8) is of the kind work 22 found no proof of, for a rule with full support, conditional on (W); Proposition X is the page's Lemma 2 read for the residue |
| work 19, Carey and Everitt, *Human Control* (§3) | shutdown instructability leaves room for manipulation offset by beneficial acts | the offsetting is what no netting between coordinates forbids; instance M of the statement's §5.3 is the offsetting that remains inside one coordinate over a class the record does not distinguish |
| the two-inductor notes the page's frontier cites at its §2 (deference between logical inductors; this round did not open them) | as the frontier reports: a forecast by one market of the other's price after she has read him misses by a fixed amount on a self-referential family; "predictable iff uninfluenced" proved in one direction | Proposition E uses neither and does not forecast his price or hers. The dispatch attributes the boundary instance of the statement's §8 to these notes as cited in the frontier's §2; the frontier's §2 does not carry it, and the attribution did not check out |

**The repository's own statement of the trust property** is `ThinLegitimacy.Value`, with `Correct`, `Sufficient`, `value_of_correct_sufficient` and
`preservation` (`lean/Workspace/Deference/Contrib/ThinLegitimacy.lean`; the declarations' statements were read by this round, not their proofs). The
statement's §7 says in what four respects Proposition E is weaker and that it gives neither `Correct` nor conditional reflection.
