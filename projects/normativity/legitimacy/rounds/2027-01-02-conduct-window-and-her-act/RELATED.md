# Related work, as it bears on LEAKAGE.md §§2.2 and 2.3

**Standing.** Four bodies of work, each with what was opened on 2027-01-02 and what was not. A source marked *opened* was read at the address given,
to the extent stated; a label marked *not opened* is a remembered label, and the content beside it is stated on this page's own authority. No
priority is claimed for anything in this round: the threshold decomposition of §2.2 (c) is the known one, and whether the two-sided statement of
§2.3 has a published form was not searched. The readings of the mistake account are in `../2027-01-02-one-price-across-books/RELATED.md`.
Provenance `ci-only`.

**1. Elementary scores and threshold bets.** W. Ehm, T. Gneiting, A. Jordan, F. Krüger, *Of Quantiles and Expectiles: Consistent Scoring
Functions, Choquet Representations, and Forecast Rankings*, arXiv:1503.08195 (*opened*: the abstract page and the first part of the full text,
through §2.3). The paper represents the consistent scoring functions for quantiles and expectiles as mixtures of elementary scores indexed by a
threshold, and reads each elementary score as the loss in a binary betting or investment decision against that threshold. Probability forecasts
of a binary event are its case of the expectile at level one half (its §2.2): the threshold is a cost-loss ratio, the squared-error score is
the mixture under twice Lebesgue measure, and the paper attributes the binary representation to earlier work, which it names as Shuford, Albert
and Massengill 1966 and Schervish 1989 (*not opened*). It plots average elementary scores against the threshold (its "Murphy diagram") to compare
forecasts under every such score at once.
*Bearing.* §2.2 (c) is that representation for the squared-error score: her gain in score is the uniform integral over odds of the improvements
of her threshold bets. The strict condition of §2.2 (a), that no threshold bet is made worse by his book, is dominance of her new price over her
old one on every elementary score evaluated at his price; the log-score instance of §2.2 (c) is two mixing measures ranking one move
differently. What this round adds to that picture is only the choice of the evaluating book (his conditional price) and the sequence-level
statement of §2.3.

**2. Market scoring rules.** R. Hanson, *Logarithmic Market Scoring Rules for Modular Combinatorial Information Aggregation* (*not opened*: the
file at the author's address was fetched and its text could not be extracted). Content, stated here and not checked against the source: under a
market scoring rule a participant who moves the standing report from one value to another is paid the score of the new report less the score of
the old one, so each participant is paid for the change made. *Bearing.* The bettor's gain of §2.3, her winnings acting on her first reading
less her winnings acting on her second, is that accounting with the sign of the counterparty: what a scoring-rule market would pay her for her
move, at one threshold, is what the bettor loses.

**3. Comparison of experiments.** D. Blackwell, *Comparison of Experiments*, Second Berkeley Symposium, 1951 (*not opened*: the proceedings
page returned no content). *Opened instead:* the encyclopedia article "Blackwell's informativeness theorem" (Wikipedia, read 2027-01-02), which
states that for two information structures, one yielding at least as high a value in every decision problem is equivalent to the other being a
garbling of it. *Bearing.* The strict condition quantifies over every threshold bet as that theorem quantifies over every decision problem, and
§2.2 (e) is the corresponding fact for books of several claims: no bet on any combination is made worse only if her new book lies on the segment
from her old book to his. The analogy is loose: this round compares two price vectors by one evaluator's book, not two experiments by every
prior, and no statement here is derived from the theorem.

**4. Defensive forecasting.** V. Vovk, A. Takemura, G. Shafer, *Defensive forecasting*, arXiv:cs/0505083, AISTATS 2005 (*opened*: the abstract
page only). The abstract states that for any continuous gambling strategy used for detecting disagreement between forecasts and outcomes there
is a forecasting strategy whose forecasts are ideal as far as that strategy is concerned. *Bearing.* It is the same move as the existence
theorem the hypothesis (NE-K) rests on (`FirmOverTraders.exists_market`, and `exists_market_weighted` here): prices chosen so that listed
continuous strategies do not gain. The continuity requirement is why the attaining bettor of §2.3 selects with a smoothed weight and why the
comparison of the bettor's odds with her prices is fixed on cells. The body of the paper was not read, so nothing is claimed about the form of
its guarantee.
