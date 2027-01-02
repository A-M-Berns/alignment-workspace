# One price across books: mistakes as exploitability, and a transfer theorem in a small market

Dispatched 2027-01-02 by the maintainer through a Claude Fable 5.2 session, which wrote this
prompt. You are the executor, on the branch `round/2027-01-02-one-price-across-books`, cut
from `main` at `b35e7ad9`. **A research round: a short statement, proofs on paper with exact
checks, and Lean for the assembly.** Read `AGENTS.md` first; it binds you. Write scope: a new
round directory `projects/normativity/legitimacy/rounds/2027-01-02-one-price-across-books/`;
this directory under `prompts/`; one new Lean file under `lean/Workspace/Deference/Contrib/`
with its registry entry; the record files a round touches. No file of another round is
edited.

Read, in this order: `python3 -m checkers.workspace_state --json`; the Lean files
`lean/Workspace/Deference/Contrib/WeightedBet.lean` (its header; `wmass`, `WNoExploit`,
`SubLin`, `wsum_le`, `subLin_up`, `subLin_down`, `weighted_unbiased`, `weighted_per_episode`,
`eForecast` and its rank), `CalledOffLearner.lean` (`TBet`, `TBet.Hyp`, `forecast`, `Reads`,
`menu_unbiased`), `CalledOffBet.lean` (`Bet`, `Bet.Hyp`, `unbiased`), and the existence
results they rest on (`FirmOverTraders.exists_market`, `exists_coupled_run`);
`projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/USEFULNESS.md`
and `EXISTENCE.md` §5; `…/2026-12-07-existence/MEMBERSHIP.md` §2 (its weighted case);
the merged `…/2026-12-25-nonmanipulation-statement/STATEMENT.md` ("the page") §§1 to 3 and
`…/2026-12-30-advised-judgment-and-act/STATEMENT.md` ("the split page") §§1 to 3, 10, 11 for
what this round stands beside.

## 1. Why, and the rulings

The merged results compare the adviser's conduct with a declared reference and rest on
separate calibration hypotheses for the two parties, a condition cut by a hard comparison of
her prices, a condition that she has no information of her own, and coherence conditions on
his forecasts. Almost nothing in them uses what is special to markets that no trader of a
class can exploit. The maintainer asks for the line to be rebuilt on one idea.

**The maintainer's rulings for this round** (one dated `DECISIONS.md` entry, as rules):

1. **A mistake is an exploitable state.** The definition of manipulation stays rooted in the
   mistake account (Robert Noggle, *Manipulation: Its Nature, Mechanisms, and Moral Status*;
   cite by author, title and section only; restate no case of the book): to manipulate is to
   induce a mistake. For a bounded reasoner the mistake is read as exploitability.
2. **The notion must see pressure (acting against her own judgment) and not only trickery.**
   Pressure stays accounted for; no new theory of it is wanted.
3. **Ground the formal object in the mistake account more firmly, keeping the properties
   already valued**: conditions that are properties of fixed objects and of his design, more
   basic than the conclusion; no reference plan where one can be avoided; no counterfactual
   world; his capability not limited; approximate forms whose error shrinks as something
   improvable improves.
4. **Restrictions on the principal are reduced as far as possible.** Where one remains it
   must be something that can be defended as actually holding; prefer forms in which her
   contribution is a measured quantity and not a hypothesis.
5. The deliverable is one well-scoped result: **a small explicit market, a transfer theorem
   assembled in Lean from the merged lemmas, and the clauses of the definition stated.**
   Lean wherever it is easy and valuable.
6. Earlier rulings stand: a design theorem about his conduct; the priority of the guard over
   his objective is lexical; "relative to a trader class"; "exploration", never "trial" or
   "audit"; nothing framed as obedience; nothing given the name the program reserves for a
   process whose judgments are worth deferring to.

**Adopted for this round, agent-decided and reversible** (the dispatching session's
recommendations; one `DECISIONS.md` entry, each with the rejected alternative in a line):

a. **The baseline is her own price immediately before his conduct**, read on the same
   occasion, under the stated condition that only his conduct reaches her between the two
   readings. Where that condition fails, the merged marked blank is the baseline. *Rejected:*
   the randomised blank as the only baseline (it costs a share of occasions and four design
   conditions, and is not needed for the statements here).
b. **His price is a menu of conditional forecasts quoted before her response**, one for each
   cell of the grid readings of her two prices; the guard is evaluated on that menu when he
   acts. *Rejected:* his price after he has seen her response (a retrospective test).
c. **The theorem is stated first with nothing assumed of her**, her residual a recorded
   statistic; the form for a principal who is a market is a corollary.

## 2. What the dispatching session has (content to re-derive; nothing here is established until you have proved or refuted it)

An outside consultation read this material once; it corrected three claims (marked ‡) and
said the substance lies in the bridge of 2.4. Judge each item neutrally.

**2.1 Notation.** Occasion `k`: a yes-or-no claim with answer `y_k`, settled within a fixed
lag. `p⁻_k`: her forecast of it on a day before his conduct is recorded. `Q_k`: her forecast
on a day after. `d_k = Q_k − p⁻_k`, her **update**. `X_k`: his forecast of `y_k` given his
conduct and the cell of her two grid readings that occurs. `e_k = X_k − Q_k`.

**2.2 The definition.** His conduct at `k` is **mistake-inducing** when `d_k e_k < 0`: a
trader holding his book gains by fading the update he caused. Equivalently her price moved
past his or away from it (the zero set of the page's charge on the belief coordinates, with
her prior price for the reference's). **The guard**: for each cell `c` he gives positive
price, `(−d_c (X^c − Q_c))₊ ≤ τ`, checked on his menu before she responds, prior to any
objective of his.

**2.3 Static form** (checked exactly on 1500 random finite models with private news on both
sides). With `Q = E[y | her information after]`, `X = E[y | his information, p⁻, Q]` under one
measure: `E[d(y − Q)] = 0`, `E[d(y − X)] = 0`, so `E[d e] = 0`; with `d e ≥ 0` almost surely,
`d e = 0` almost surely: **wherever she moved, her price is his.** No assumption that she has
no news of her own. ‡ Half the fall in her squared loss is `E[d²]/2` **from her calibration
alone**; the guard adds nothing to it. *Instances:* he knows the answer at prior `1/2`, says
"bad" on half the bad occasions and is otherwise silent: on a bad silent occasion her price
goes `1/2 → 2/3`, `d e = −1/9`. Two independent fair bits, the answer their exclusive or, he
sees one and she the other; he sends his: every update lands on his conditional price, her
loss falls by `1/8`. Three types of his with probabilities `1/6, 1/6, 2/3`, her fair bit `τ`,
`P(y = 1)` equal to `(1/2, 0)`, `(7/10, 0)`, `(0, 1)` at `τ = (0, 1)`, the first two sending
one message: for the first type at `τ = 0`, her price goes `1/5 → 3/5`, his conditional
price is `1/2`, `d e = −1/25`, and his forecast of the fade-trader's gain is `1/50`.

**2.4 The bridge (the point of the round).** Witness stake `a_k = clip(d_k/δ, −1, 1)`,
exposure `w_k = |a_k|`. `H_n = Σ_{k<n} a_k (y_k − Q_k)` (her residual),
`A_n = Σ_{k<n} a_k (y_k − X_k)` (his), `L_n = Σ_{k<n} (−a_k e_k)₊` (leakage).
(i) *Deterministic:* `Σ_{k<n} w_k |X_k − Q_k| = H_n − A_n + 2 L_n` ‡ (the factor is two), and
for any stakes with `|s_k| ≤ M w_k` the profits on the two books differ by at most
`M Σ w_k |X_k − Q_k|`. Checked exactly on random sequences.
(ii) *Her residual from the merged Lean, as the dispatching session reads the statements
(nothing was compiled):* for the family on `y_k` with forecast day after his conduct and the
weights `W⁺_k = min(1, (Q_k − p⁻_k)₊/δ)`, `W⁻_k = min(1, (p⁻_k − Q_k)₊/δ)`, which are
features of her prices of rank at most that day (`eForecast` of the two families, with
constants, differences, maxima and minima), `WeightedBet.subLin_up` and `subLin_down` give,
in both directions, for any history and with no hypothesis that the mass diverges: for every
`γ > 0` a constant `B` with `Σ_{k<n} W_k (y_k − Q_k) ≤ B + γ Σ_{k<n} W_k`. So
`|H_n| ≤ B_γ + γ Σ w_k`. Hypotheses: `T.Hyp` (settlement within the lag, prices, the floor)
and `WNoExploit` (a countable family of weighted account traders does not exploit her
market).
(iii) *His residual:* the stake is constant on a cell of her grid readings, so
`CalledOffLearner.menu_unbiased` / `CalledOffBet.Bet.unbiased` on each of the finitely many
cells give `|A_n| ≤ B'_γ + γ Σ w_k` up to the mismatch between her exact prices and their
readings (of order `1/(Gδ)` per occasion, constant not computed).
(iv) *Assembled:* for every `γ > 0` a constant `C` with, for all `n`,
`Σ_{k<n} w_k |X_k − Q_k| ≤ C + 2γ Σ w_k + (2/δ) Σ τ_k + (c/(Gδ)) n`; then every strategy of
exposure at most `M w_k` earns on her book what it earns on his up to `M` times that. With
nothing assumed of her: `Σ w |X − Q| ≤ H_n + (his term) + 2 L_n` with `H_n` read from the
record. ‡ This transfers **long-run performance per unit of exposure**; full
non-exploitability of her book by his class would need `Σ w |X − Q| < ∞` and is not claimed.

**2.5 Grounding in the mistake account** (readings, to be stated as readings).
(i) *What he states.* A third book: the price he states. **Sincerity**: a price he states is
one he would trade at in both directions, that is, it equals his own price at the stated
time for the stated claim; a partial lie (a stated price between hers and his) is an
arbitrage between his own two books on that occasion. A condition on how his statements are
produced. It does not follow from the guard, and the guard does not follow from it.
(ii) *Pressure.* ‡ A lower subjective value of her act is a statewise arbitrage only where
her prices are executable and her act is an exchange (acts paying `(10, 0)` and `4`, a fair
coin: the value gap is `1`, the payoff difference `+6` or `−4`). With no such assumption: she
is beaten, in her own valuation, by the rule "take the act my posted values rank first",
which reads nothing but her own numbers; her persistent gap is regret against that rule. So
trickery is exploitability relative to his book and pressure relative to her own. The merged
gap coordinate (the split page, Theorem O) is what guards it.
(iii) *By his lights when he acts:* the menu of conditional prices (adopted item b).

**2.6 Not to claim**: that the guard improves her loss (her calibration does); that she
inherits his class; a characterisation of the beliefs he can move her to; that her exposure
is "exactly" the strategies in his class and not hers; anything about one decisive act;
forthcomingness (conduct that does not move her is admitted whatever he knows).

## 3. Deliverables

Commit and push after each lettered deliverable; write each commit message to a new uniquely
named file and read it back before committing. Mark every statement *Lean*, *paper* (the
merged note named), *proved here*, *classical*, *target*. A statement not proved is not in a
theorem. A refutation with its instance is a result.

**A. `STATEMENT.md`** (at most 280 lines; half a page in plain words first, readable with no
knowledge of this repository). In this order:

1. *The small market*: the order within an occasion; what is read of her and when; his menu;
   settlement; the grid; the one timing condition of adopted item a with the instance of what
   fails without it, and the fallback.
2. *The definition*, in three clauses, each with its reading against the sections of the
   mistake account (from the merged `RELATED.md` files; add none you have not verified):
   mistake-inducing conduct and the guard (2.2, adopted item b); sincerity (2.5 (i));
   pressure (2.5 (ii)). For each: what it is a property of; that it is checked at the time he
   acts; an instance it charges and an instance it admits.
3. *The deterministic core* (2.4 (i)).
4. **Theorem T (transfer)**: first with nothing assumed of her (her residual a recorded
   statistic); then the corollary for a principal whose market is not exploited by the
   witness traders. State the normalisation exactly in each form (per unit of exposure; per
   occasion; per occasion moved by at least `δ`, with the density it needs). One table of
   hypotheses: what each says plainly; who supplies it; the argument that it can be met, or
   *underived*; what fails without it.
5. *The static form and the instances* (2.3), as the picture of what Theorem T says.
6. *Non-vacuity and use*: one guarded, sincere policy with private information on both sides
   under which she is strictly better and the hypotheses hold; what is and is not implied
   about his being forthcoming.
7. *How this stands to the merged results*: to the comparison with a reference (the page)
   and the split; and, in one paragraph, to the repository's results in which a condition is
   imposed by the boundedness of a named trader's account.
8. *What is not claimed* (2.6 and whatever you find).

**B. `PROOFS.md`**: a full proof of every statement of A marked *proved here*, including the
exact matching of the small market to the hypotheses of the merged lemmas (which sentences,
which forecast days, which weights as features and their ranks, which lag, which traders),
and the paper argument for the membership of the witness traders in a class (the merged
membership note's weighted case is the template), with what it does not cover.

**C. `run.py`**: every exact number recomputed in `fractions.Fraction`; the instances of §2
re-derived; randomised exact tests of the identity, the transfer bound and the static form.

**D. Lean**, in `lean/Workspace/Deference/Contrib/OnePriceAcrossBooks.lean` (name
provisional), in this order of priority; ship what closes and say what did not:
1. the deterministic identity and the transfer bound for finite sums;
2. the assembled bound as a theorem whose hypotheses are the two residual bounds in the
   `SubLin` form and the leakage bound, and whose conclusion is the `SubLin`-type bound on
   `Σ w |X − Q|` and its transfer to strategies of bounded exposure;
3. her residual bound derived from `WeightedBet.subLin_up` and `subLin_down` for the concrete
   family and weights of 2.4 (ii) (the weights built as features; their ranks and values in
   `[0, 1]` proved);
4. his residual bound from the called-off lemma on the cells;
5. a non-vacuity witness.
Sorry-free, `#print axioms` on each declaration, the allowed three axioms. File an attention
item for it within this round's scope and register the strongest theorem that closes as
`lean-proved` against it. Never call `lake`: use `~/.claude/scripts/safe-lake.sh build
<target>` after `~/.claude/scripts/resource-guard.sh wait 1800`.

**E. `RELATED.md`** (short): the sections of the mistake account each clause is read against;
agreement and no-trade results, informed-trader models, scoring rules and calibration,
unbiasedness from feedback for logical inductors: for each, how Theorem T differs. **Cite a
work only where a merged `RELATED.md` already verifies the citation or you open the source;
otherwise state the content and say the label is unverified.**

**F. The record, gates, report.** As §3 E of `prompts/2026-12-30-advised-judgment-and-act/PROMPT.md`:
`README.md`, `CURRENT.md`, `PROVENANCE.md`; `DECISIONS.md` (the two entries of §1; your
choices); `state/rounds.json` with `depends_on`; attention items through their nodes (the
Lean item; one for each target you leave; existing items brought into line where this round
bears on them); map nodes and pointers; regenerated files; `REPORT.md` under `prompts/` with
deviations, what was not shown, new names (all provisional), outstanding maintainer actions,
attribution. Gates: `python3 tests/run.py` and `python3 tests/audit_axioms.py` in the
background with long timeouts, waited for (stage the report first); `checkers.graph`;
`checkers.workspace_state --check`; `checkers.attention_render --check`;
`checkers.wiki_state_bindings` (if a state-bound count on a wiki page must change for the
gate, change that number only and say so); `site/build.py`. Open a pull request against
`main` with the template filled in plain language, including the Model attribution section;
auto-merge off; the merge reserved to the maintainer as a note on it. Wait for every CI check
and report each one's final state from a fresh query.

## 4. Constraints

Be a neutral judge of every claim of §2; three claims of the dispatching session on this
material have already been corrected. In particular check the session's reading of the Lean
statements against the files before building on it, and say plainly where it is wrong. Do not
weaken a merged page. Keep the statement short: one idea, one theorem, its clauses and its
limits; no section that restates another. No text of the book and no restatement of its
cases. Do not contact any outside model. Commits signed off, trailers `Model:` naming
yourself accurately and `Prompt-author-model: Claude Fable 5.2 (Anthropic)`; no co-author
line, no generated-with footer; push to `origin` only; no forced push, no rebase; stay on the
branch; do not merge. Slop discipline binds.

## 5. On return

Write the same text to `/tmp/r165-FINAL.md` as your last message: the commits and the pull
request; Theorem T as it reads in both forms, with each hypothesis and who supplies it; which
of the five Lean parts closed and what is registered; where the dispatching session's reading
of the merged Lean was right and where wrong; the three clauses of the definition as they
read; what is target; every choice you made; each gate and CI check's final state; anything
in this prompt that did not check out; anything you could not do.
