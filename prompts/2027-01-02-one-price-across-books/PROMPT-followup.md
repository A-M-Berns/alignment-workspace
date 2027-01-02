# One price across books: follow-up. Repairs after the outside correctness review, the comparison with the literature, and a one-page statement

Dispatched 2027-01-02 by the maintainer through a Claude Fable 5.2 session, which wrote this
prompt. You are the executor, on the branch `round/2027-01-02-one-price-across-books` (pull
request #165, head `d6005ad4` before this dispatch). **A correcting pass on paper with two
additions: no new theorem and no change to a Lean declaration.** Read `AGENTS.md` first; it
binds you. Write scope as in `PROMPT.md` of this directory, plus one new file `ONE-PAGE.md`
in the round directory.

An outside correctness review has read `STATEMENT.md` and `PROOFS.md` (it could not see the
Lean; the kernel-checked statements were taken as described). Every proposition and both
forms of Theorem T stand. Seven repairs are of scope and wording; four sentences of the
statement are false as worded. Re-derive each item, and put each instance in `run.py` in
exact arithmetic. Judge each item neutrally: if one is wrong, say so with the instance.

## 1. Repairs

1. *His side.* Say explicitly that the bound on `−A_n` reverses the choice of sides.
2. *What transfers.* The parenthetical "one whose trader is in his list, say" is wrong:
   that a trader does not exploit a market does not give the sublinear profit bound the
   paragraph uses (a profit that alternates in ever longer winning and losing blocks stays
   bounded above in the sense of non-exploitation and is not `o` of the exposure along every
   prefix). State the strategy's profit bound at his prices as an assumption, or derive it
   for a named class. The transferred bounds keep the residual, leakage and grid terms.
3. *The table of hypotheses.* The figures given for what fails without his
   non-exploitation hypothesis and without the guard are averages, not identities at an
   occasion: a block of three yes and one no gives `D = 1`, `H = 0`, `A = −1`; over the
   silent occasions `D = 4/9`, `L = 2/9`, `H = A = 0`. Say so.
4. *Three types.* Add that her bit is independent of his type. Instance of what the
   figures become otherwise: her bit fair with `P(bit = 0 | type) = (0, 1, 1/2)` gives
   `7/30` and `7/10` in place of `1/5` and `3/5`.
5. *The noisy exclusive-or.* It needs floors `η_k ≤ 1/2` (at floor `1` the forecast is
   `3/8`), and fresh independent noise on each occasion for `H_n = o(n)`.
6. *Proposition M as the statement cites it.* Carry its conditions: rational `δ`, the
   representation conditions, computable floors for the buyers of the cheap cells.
7. *Exact instances read through the grid* need a grid compatible with their prices. Say
   which grid each instance uses.

**False as worded; correct the sentence and give the instance.**

8. "Under the guard she does not overshoot on average; what remains is her stopping short."
   True only as the tolerance vanishes: `p⁻ = 0`, `Q = 1`, `X = y = 0`, `δ = 1`, `τ = 1`
   passes the guard at every occasion with `H_n = −n`. What holds:
   `liminf H_n/n ≥ −2τ̄/δ`; and with `W_n → ∞` and `L_n = o(W_n)`,
   `(H_n − D_n)/W_n → 0`.
9. "Every conduct that does not move her passes." The guard is on the whole menu: a conduct
   that did not move her on the cell that occurred can have another live cell that fails. A
   conduct passes exactly when every live cell of its menu does. The same repair in the
   sentence on his being forthcoming.
10. "News of her own that he does not contradict is not charged under either baseline."
    False in general. A fair answer; a signal of her own, right three times in four,
    arriving between the two readings; he knows the answer and is silent. On a wrong upward
    signal `d e = −3/16`, with his price conditioned on both of hers. The exclusive-or
    instance shows an exemption for that instance only, and the cancellation under the
    reference baseline needs that baseline's design conditions. See §2.
11. "That her book is unexploitable by his class would need `Σ w|e| < ∞`." Summability is
    sufficient for uniformly bounded differences of profit; it is not necessary for
    non-exploitation. Say which.

## 2. The silence question, stated as an open choice

Item 10 shows that the definition, with the baseline "her price immediately before his
conduct", charges his silence when something other than him moves her wrongly between the
two readings and he holds the better price. The statement must say this plainly, in the
section on the timing condition and in what is not claimed, and must not decide it. State
the two readings in a short paragraph each, with the instance of item 10 under both:

- *Charged.* The state "her price moved away from his and he would bet against the move"
  is the exploitable state whoever caused it; a conduct of his that leaves it standing
  fails the guard. This reading needs no account of what caused her update.
- *Not charged.* The mistake account speaks of inducing a mistake; an update he did not
  cause is not his conduct's. This reading needs a baseline read after her own news and
  before his conduct, that is, a way in the record to separate the two, which the timing
  condition assumes and the merged marked blank supplies at the cost of its design
  conditions.

File it in `DECISIONS.md` under *Awaiting the author*, with one line on what it turns on
(whether the theorem is to be about the wrong of inducing or about the state he leaves her
in; the maintainer's reading of the mistake account and of what a deployment can record).
The agent-decided entry for the baseline stands and refers to it.

## 3. `RELATED.md` rewritten

**The mistake account.** The dispatching session has checked, against the book, that the
sections below say what each clause is read against. Cite by author, title and section
only; no text of the book; restate none of its cases.

- Clause 1 (mistake-inducing conduct; the guard on his menu, by his lights when he acts):
  §6.2 (acting manipulatively as trying to influence by getting the other to make a
  mistake); §5.6 (being manipulated is judged by an objective standard, acting
  manipulatively by the influencer's own view), which is why the comparator is his own
  price; §10.8 (the two questions of the template); §6.3 (mistakes already present), which
  bears on the baseline and on §2 above; §§10.6 to 10.7 (influence that makes no mistake is
  not manipulation).
- Clause 2 (sincerity): §11.5.
- Clause 3 (pressure): §4.7 (two ways pressure may work: her judgment is changed for a
  time, or she acts against a judgment she keeps); §7.9 (giving in as reacting as though
  the incentive were larger than it is); §4.9 (an offer is manipulative only where it
  induces that; honest bargaining is not); §4.8. Coercion is a different wrong and is not
  grouped with pressure.

State each as a reading. Say where the formal clause is narrower or wider than the section
(clause 1 counts an overshoot past his price; it is silent on mistakes of emotion and
attention that do not show in a price; §2 above).

**Other work.** The dispatching session had each source below opened by a research
subagent; the status in brackets is what was opened. **Open each source yourself before
you cite it. Where you cannot, state the content, attribute it to the dispatch, and mark
the label as not opened by this round.** Do not add a work you have not opened. For each
group: what it proves, how Theorem T differs, and what of this round it already contains.

*Nearest.*
- Collina, Goel, Gupta, Roth, "Tractable Agreement Protocols", arXiv 2411.19791 [abstract
  and first half]. Two parties alternate forecasts, outcomes adversarial, no common prior;
  each is calibrated conditional on the other's previous forecast; approximate agreement
  on most days within a number of rounds of order `1/(ε²δ)`, by a squared-error potential.
  Lead with this. Differences to check and state: the test function here is her
  real-valued update; she needs calibration only against her own update; a one-sided
  condition on his conduct stands where their cross-conditioning does; exact agreement
  where she moved, in one step, in the static form; the identity with the leakage term and
  the equal-earnings statement.
- Roth, Tolbert, Weinstein, "Reconciling Individual Probability Forecasts", arXiv
  2209.01687 [full text]. Two models that disagree by more than `ε` on a region of mass
  `α`: one is miscalibrated on the region, and patching lowers squared error.
- Vovk, Takemura, Shafer, "Defensive Forecasting", arXiv cs/0505083 [opened]. For a
  sceptic whose stake is continuous in the forecast, a forecaster can keep the sceptic's
  capital bounded, which gives a bound of the form constant over `ε` plus `ε` times the
  exposure on `Σ stake·(y − p)`. **This is the known form of the per-exposure bound on one
  forecaster's residual used here; say so.** Also Vovk, "Non-asymptotic calibration and
  resolution", arXiv cs/0506004 [opened]. Difference: there the forecaster is constructed;
  here the bound follows from a non-exploitation criterion, with stakes that read earlier
  prices.
- Vovk, "Merging of opinions in game-theoretic probability", arXiv 0705.0372 [opened]:
  the nearest result for two forecasters in the betting framework; symmetric, no condition
  on conduct, no leakage term.
- Sobel, "Lying and Deception in Games", Journal of Political Economy 128(3), 2020
  [author's copy]: its definition of a deceptive message (another feasible message would
  leave beliefs closer to the truth) is the nearest published definition to clause 1.
  Differences: the comparator here is his own conditional forecast, so it applies when he
  is uncertain; overshoot counts; it has betting content.
- Foster and Hart, "Calibeating", Theoretical Economics 18, 2023, arXiv 2209.04892
  [opened]; Feinberg and Stewart, "Testing Multiple Forecasters", Econometrica 76(3), 2008
  [publisher's page]; Arieli, Babichenko, Sandomirskiy, Tamuz, "Feasible Joint Posterior
  Beliefs", Journal of Political Economy 129(9), 2021 [abstract]; Kong, Song, Wang, Wu,
  "Calibration without Ground Truth", arXiv 2601.19862 [first half].

*Background families* (one paragraph each, at most): agreement and no-trade (Aumann 1976;
Geanakoplos and Polemarchakis 1982; Milgrom and Stokey 1982; Geanakoplos and Sebenius 1983;
Aaronson 2005): they assume a common prior or common knowledge and Theorem T assumes
neither; strategic communication and disclosure (Crawford and Sobel 1982; Milgrom 1981;
Grossman 1981; Kamenica and Gentzkow 2011; Kartik 2009): equilibrium models of a sender's
incentives, where this round states a constraint on conduct; informed trading and
manipulation of prices (Kyle 1985; Hanson's market scoring rules; Ostrovsky 2012); the
logical-induction paper, arXiv 1609.03543, for the calibration and unbiasedness results the
merged Lean lemmas are the weighted forms of (cite by theorem name; check the numbers
against the source if you give them). Of these the dispatch could not verify the theorem
text of Milgrom and Stokey, and did not open Glosten and Milgrom 1985, Allen and Gale 1992,
Chen et al. 2010 on bluffing under scoring rules, Foster and Vohra 1998, or Dawid 1982 and
1985; cite none of them unless you open it. If you can open Dawid's 1985 paper on
calibration-based empirical probability, say whether its result on agreement of calibrated
forecasters overlaps the static form.

**Close the file with a paragraph, marked as a judgement from a targeted search and not a
survey**, stating: the expectation form of the core is elementary and in the family of the
first item; the one-forecaster ingredient is known in form; what was not found elsewhere
(the definition of mistake-inducing conduct as a change he would bet against; a one-sided
condition on conduct in place of cross-conditioning; the identity with leakage; transfer of
betting performance between the two books; the derivation from non-exploitation; any
counterpart of the pressure clause); and that the philosophical and Dutch-book literatures
were not searched. Claim no priority.

## 4. `ONE-PAGE.md`

One page (at most 70 lines), for a reader who knows probability and has never seen this
repository, the book, or logical induction beyond its name. No symbol that is not defined
on the page; no reference to another file except a last line naming `STATEMENT.md` and the
registered Lean theorem. In this order:

1. The idea in three sentences: to manipulate is to induce a mistake; for a reasoner with
   prices, read a mistake as a state another could bet against; the adviser induces one
   when he moves her price in a direction he himself would bet against.
2. The three clauses, one or two sentences each, each with one small numerical instance it
   charges and one it admits (from the statement's instances).
3. The theorem, in words and then in one displayed line, in both forms: with nothing
   assumed of her, the disagreement between her price and his, weighted by how far she
   moved, is her own recorded error minus his plus twice the leakage the guard caps; when
   her prices are also not exploitable by the named simple traders, that disagreement is
   small per unit of movement, so any bet sized by her movement earns the same at her
   prices as at his.
4. What each hypothesis is and who supplies it (his design; a measured quantity; her, only
   in the second form).
5. What it does not say: long run only; nothing about one decisive occasion; the guard does
   not by itself make her more accurate; he may stay silent wherever the whole menu passes;
   pressure still uses a comparison with her own values.
6. The open choice of §2, in three sentences.
7. What is known elsewhere, in two sentences, from the closing paragraph of `RELATED.md`.

Plain words. No claim stronger than `STATEMENT.md` makes after the repairs.

## 5. The record, gates, report

`run.py`: every instance of §1 and §2. `README.md`, `CURRENT.md`, `PROVENANCE.md` for the
new file and the changed ones. `DECISIONS.md`: §2's entry. Attention items brought into
line where a repair bears on them (the items on whether some conduct always passes the
guard, and on silence). `REPORT.md` under `prompts/`: a follow-up section with the repairs
made, anything in this prompt that did not check out, which sources you opened and which
you could not, what was not shown, outstanding maintainer actions. Regenerate the state
views after the report is written. Gates as in `PROMPT.md` §3 F, long ones in the
background with long timeouts and waited for (stage the report first); the Lean file is
untouched, so its gates need only stay green. Update the pull request's description in
plain language; auto-merge off; the merge stays reserved to the maintainer. Wait for every
CI check and report each one's final state from a fresh query.

## 6. Constraints

As `PROMPT.md` §4. In addition: web access is for opening the sources of §3 only; send no
text of this repository to any service; do not contact any outside model. Keep
`STATEMENT.md` within its length limit: a repair replaces a sentence, it does not add a
section. Commit and push after §1 and §2 together, after §3, after §4, and after §5.

## 7. On return

Write the same text to `/tmp/r165-fu-FINAL.md` as your last message: the commits; each of
the eleven items with the sentence as it now reads; the silence paragraph as it reads;
which sources you opened, which you could not, and any place where a source says something
other than this prompt reports; the closing judgement of `RELATED.md` as it reads;
`ONE-PAGE.md` in full; each gate and CI check's final state; anything in this prompt that
did not check out; anything you could not do.
