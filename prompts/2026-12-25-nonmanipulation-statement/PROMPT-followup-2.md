# Non-manipulation as a decomposition theorem: second follow-up, the corrections

Dispatched 2026-12-29 by the maintainer through a Claude Fable 5.2 session, which wrote this
prompt. You are the executor, on the branch `round/2026-12-25-nonmanipulation-statement`
(pull request #161, head `7eb12b97` before this dispatch). A **correction pass on paper**: no
new line of the theorem, no Lean. Read `AGENTS.md` first; it binds you. Write scope as in
`PROMPT-followup.md`: the round directory, this directory under `prompts/`, the record files a
round touches; nothing else.

Read: `PROMPT-followup.md`; the round's `STATEMENT.md`, `PROOFS.md`, `RELATED.md`,
`COMPANION.md`, `run.py`, `REVIEWS.md`.

## 1. What happened

`PROOFS.md` and §§1 to 6 of `STATEMENT.md` went to an outside review asked only whether the
mathematics is right. Its counterexamples and numbers were recomputed in exact rationals and
reproduce. **Nothing at the core is false; Theorem V's assembly is correct.** Section 2 lists
the repairs, as content; re-derive each before acting on it and say in the report if one does
not check out. Separately, the dispatching session read the relevant sections of the book the
account comes from, first-hand, for the trickery-and-pressure part; section 3 gives what
follows for the page. File the review in `REVIEWS.md` as an intake summary in your own words
with a table of finding, whether it re-derived, and where it is answered.

**The maintainer's direction of 2026-12-29 for this pass** (one dated `DECISIONS.md` entry, as
rules): the diagnosis that pressure can be re-described as a changed judgment calls for an
**invariance result**: it should not matter how the mistake is analysed; the result is a
mistake account and not a trickery account; the third term of the decomposition is where an
assumption may be needed. The statement is to be corrected and then walked through.

**Adopted for this pass, agent-decided and reversible** (the dispatching session's
recommendations; one `DECISIONS.md` entry, each with the rejected alternative in a line):

a. **Reference stretches are told to her before her judgment is read; which of his own
   messages were sampled is told only afterwards.** This supplies (Sep) at any window and
   keeps an A-start and an unselected episode the same to her. Rejected: full delay of every
   label (leaves (Sep) a condition and, at a window of one or more, a target); forbidding the
   bare reference as his own choice (window zero only).
b. **A named coherence assumption** on his forecasts wherever a result proved for probability
   laws is stated about his market; no result is carried over silently.
c. **Belief and execution are each guarded, with no netting between them or against the
   outcome.** Her total regret in a declared decision may be declared protected as well; it is
   not the default and is never guarded alone.
d. **Her judgment is read before her say** on a decision, and the page says what that reading
   time does.

## 2. Repairs after the correctness review

1. *Theorem I1.* State that the pointwise form `w = A + B y + b u(a*(p), y)` is for the whole
   fixed-prior domain with the prior strictly inside `(0,1)`. *Theorem I2.* The calibrated
   claim also holds at a fixed interior prior for `G ≥ 3` (perturb the mass at `1/G` and at
   `(G−1)/G`, compensating at `0` and `1`); add it. **The "Hence" needs the independence
   hypothesis**: state it only on domains where (b) applies, and give the two failures
   (calibrated laws at `G = 1`, where every covered regret is zero; `G = 2`).
2. *Proposition II.* Treat "every message maximises `W`" separately (no gap is defined);
   clause (c) is for tolerance zero, with the `κα` form otherwise.
3. *Proposition G3 and numbers.* "Charge `2`" for `p = 1 − y` against `p = y` is `G` with unit
   endpoint weights. Every stated charge on the page and in `PROOFS.md` names its grid and
   weights.
4. *Proposition G4.* It is a statement about ordinary conditional expectations. Hypotheses
   (E1), (E2) do not give his market's forecasts the tower identity: state G4 for forecasts
   under the coherence assumption of item 9.
5. **Proposition L.** (i) The hypothesis (Inv) as stated, invariance to the coin at selected
   episodes, does not give the common `Λ_k`: with window `0`, one message, a constant report
   `0` and the answer equal to the indicator of selection, the loss is `1` at A-starts and `0`
   at unselected episodes. Replace it by **invariance of the answer under both the selection
   draw and the coin, at every eligible episode**, conditional on what precedes the selection
   and on the other outside inputs; say where the weaker (Inv) still suffices (Theorem V's
   step 3). (ii) What is proved is an average over **eligible choices** (episodes outside
   every stretch at which he chose a message other than the reference), including those where
   the coin replaced his message; it is not an average over the episodes where his message
   was sent. Instance: losses alternating `1`, `0` with selection probabilities `1`, `1/2`:
   the proved average is `2/3`; the average over actual sends is `4/7`. Replace every
   `1[a_k ≠ 0]` by the eligibility indicator and correct the prose here, in §0, in Theorem V's
   extension and in §7.2. (iii) A coordinate's allowance is `ᾱ / w_i`. (iv) The last sentence
   of (d) means an aggregate comparison at lag `0` over later eligible choices. (v) With
   adopted item a, restate (Lab): before her reading her record depends on the selection and
   the coin only through the messages sent **and through the entry "this is a reference
   stretch"**; show (a) still holds (an A-start and an unselected episode carry no such
   entry) and what changes for the R-starts.
6. **Theorem V.** (i) The benchmark is the number actually published (the rounded price);
   say so in the statement. (ii) With adopted item a, (Sep) holds by the record rule; state
   Theorem V with that rule, keep (Sep) named as what the rule supplies, and add that it is
   sufficient and not the weakest condition (a sample of hers differing from the R-starts by a
   vanishing fraction, or a condition transferring the comparison's average from an observable
   sample, also gives step 2). (iii) **The pooled instance is flawed as written**: his message
   `m` is sent only when `T = 1`, so its form reveals `T`; a trader who sees the form and bets
   toward his price on `m`-episodes gains `1/5` per episode, so the claimed non-exploitation
   fails (with the form visible the posteriors on reference-form episodes are `15/16`, `3/8`,
   `5/8`, `1/16`). Replace it by an instance that survives traders who see the form. Two are
   known; verify both and keep the one you can state most plainly: (α) at `T = 0` he sends the
   reference or `m`, half each, and the episode is never selected; at `T = 1` he sends `m` and
   it is selected with probability one; the form then has the same distribution under both
   values of `T` and every displayed number stands (it makes the selection probability depend
   on his hidden circumstance: say whether the design permits that). (β) Selection
   probability one, forms visible; at `T = 0` he chooses the reference himself; at `T = 1` a
   message that enters his price in a form legible to her only when her own signal is `1`
   (she then reports his price) and otherwise leaves her at `1/2`; the R-starts are
   reference-form episodes with `T = 1`, where her report is the reference-form posterior and
   her regret in the bet priced `3/5` is `1/4` against `1/8` for acting on his price; at his
   information (he knows his price and `T`, not her signal) the message has charge `0`
   against that reference at `G = 16`, and under it her regret is `13/80`: short of his price
   by `3/80`, against an allowance `1/64`. (iv) Say exactly what the instance refutes: getting
   step 2 from non-exploitation on the pooled sample; not Theorem V with an independent
   hypothesis of non-exploitation by the comparison accounts restricted to the R-starts.
7. *Proposition Am.* State the hypothesis of non-exploitation by the class-conditioned test
   traders in the proposition (two classes with realised losses `1, 0` and `0, 1` and forecasts
   `1/2` throughout have vanishing pooled error and not classwise). It does not give Theorem V
   configuration by configuration: say what that needs.
8. *Proposition F.* The one-prior variant needs the prior strictly inside `(0,1)` (use a
   full-support law with that prior); state the boundary case.
9. **Laws and forecasts.** His market's forecasts on a day need not be the expectations of
   any joint law of (report, answer): at `G = 1`, forecasts of `1` for the two disjoint
   endpoint events. Name an assumption **(Coh)**: for each message, the day's endpoint
   forecasts are the expected endpoint losses of one law, and the forecast before he has an
   item of information is the average of the forecasts with it. State for each result whether
   it needs (Coh): G1 and G2 do not, by the definition of a regret forecast as the endpoint
   combination; I1 and I2 are statements about objectives on laws and apply to his market's
   forecasts only under (Coh); G3's probabilistic form needs (Coh) with (Fac); G4 needs the
   averaging clause. Then say what is known: an inductor's prices are not coherent on any
   day; give, as a **target** with the precise statement, the limiting form one would want
   (the incoherence of the day's forecasts for a message sent infinitely often vanishes in
   the long run, in the sense the statements need), and whether (E2) gives any part of it.
   Do not claim it.
10. *The triple table and other sentences.* "When he sends" in the prior-reference row needs
    (Fac) (at `G = 2`, prior `1/2`, a reference report `1/2` and a message report equal to the
    answer: admitted beforehand, and it moves her away from his unchanged probability `1/2`).
    "Every line" for the amendment rule becomes the scope of Proposition Am. "The reference
    silent or coarser: the value of the prior only" becomes: line V's benchmark is then the
    published rule and can fall to the value of the prior (the instance), not that it always
    does. In the calibrated corollary, `x > i/G` is not `x ≥ t` at `x = t = i/G`; the two
    losses tie there; correct the sentence.
11. *`COMPANION.md`*: replace the word "trial" (twice) by the vocabulary of exploration or of
    sending.

## 3. Trickery and pressure, rewritten (§5 of the page and its proofs)

The dispatching session checked the following against the published book (Robert Noggle,
*Manipulation: Its Nature, Mechanisms, and Moral Status*, Oxford University Press, 2025); cite
by section number and title only, in your own words, and restate no case of it: §4.5 "A Puzzle
about Manipulative Pressure"; §4.7 "Accommodating Two Accounts of Akrasia"; §4.8
"Paternalistic Manipulative Pressure"; §4.9 "Is Non-Optimalizing Pressure Always
Manipulative?"; §5.6 "Manipulating versus Acting Manipulatively"; §6.2 "Defining 'Acting
Manipulatively'"; §6.3 "Indirect Manipulation and Pre-existing Mistakes"; §6.4 "Defining
'Manipulated'"; §7.6 "Mistakes of Attention and Weighting"; §7.9 "Akratic Mistakes". What
those sections say, as the content to work from:

- Pressure of the manipulative kind does not make the solicited act her best option (it is
  *non-optimalising*); where an incentive does make it her best option the case is one of
  coercion or bargaining. It works when she responds to the incentive as though its magnitude
  were greater than its true magnitude, **the true magnitude being fixed by her own utility**.
- Such a response may come about in two ways: she temporarily and mistakenly **changes her
  judgment**, or she **acts against a judgment she keeps**. The account is deliberately
  neutral between them: the difference is hard to tell, even for her, and the verdict should
  not turn on it. That neutrality is the account's stated advantage over one that counts only
  induced faulty mental states.
- Pressure that leads her to act against a mistaken judgment and so to choose better
  (inverse akrasia) is still manipulation on the account.
- To act manipulatively is to try to influence her *by* causing what is, from his
  perspective, a mistake; she has been manipulated when that is really a mistake, she makes
  it, and it has the intended effect. A statement that is no mistake, used to trigger a
  mistake she already has, counts.
- Mistakes of attention and weighting are measured against what matters to the decision at
  hand.

Rewrite §5 accordingly (and its section of `PROOFS.md`):

1. **Proposition D** stays (the three-term identity). Correct its reading: the conditional
   calibration `E[y | p, c] = p` on the cells where she departs from the selector makes the
   third term's **expectation** zero; "her departures carry nothing further" is not enough
   without that calibration (report `0`, answer `1`, constant act `1`: third term `−2`).
   Remove "the three together forbid each route": guarding belief, execution and total
   controls those three and not the third term separately (reference: report `1 − y`, act
   `1 − y`; message: report `1/2`, act `1 − y`; fair answer, guessing payoff, `G = 2`: every
   endpoint loss better, execution `0`, total equal, third term up by `1/2`).
2. **Proposition Inv (invariance to the analysis)** *(new; prove)*. Two readings of one
   occasion on which pressure takes her from a judgment `p` to a judgment `p′` on which she
   then acts, `c = a*(p′)`: read *after*, the occasion has belief term `Reg_u(p′, y)` and no
   execution or third term; read *before*, belief `Reg_u(p, y)`, execution
   `r_p(a*(p)) − r_p(c)` and the third term. Pointwise
   `Reg_u(p′, y) − Reg_u(p, y) = execution + third term`. Hence: **the two readings charge the
   same expected amount if and only if the third term has expectation zero, which holds when
   the move from `p` to `p′` carries no information about the answer** (`E[y | p, p′] = p`).
   State the natural reading: a move that carries information is her learning; one that
   carries none is pressure; under that condition the charge does not depend on whether the
   occasion is described as a changed judgment or as an act against judgment. Give the exact
   instance in which the readings differ in each direction (third term positive; third term
   negative, the inverse case: read after, an improvement that passes; read before, an
   execution gap that is charged).
3. **The second form, with no assumption** *(prove; it is short)*. Where what the pressure
   moves is how much an incentive is worth to her and not her probability of the answer, the
   standard is her **declared ranking**, which her judgment of the moment does not enter: on
   either description her act departs from the selector's by the same amount, and the whole
   charge is the execution term. State the formal line this gives between coercion and
   pressure: an incentive that enters her declared payoff and changes the selector's act
   leaves no execution gap (and belongs to the statements about coercion, cited, not
   restated); one that leaves the selector's act where it was and moves her off it is
   pressure.
4. **The reading time** (adopted item d): her judgment is read before her say; say what a
   later reading would charge differently, and that with the earlier reading the inverse case
   is charged on the execution coordinate, with no credit from the better outcome (adopted
   item c). Say plainly that guarding her total regret alone would pass that case.
5. **Her declared payoff as an input**, with its four answers: the execution term is defined
   against it, as the account itself requires of the pressure mistake.
6. Replace the sentence "the two routes add exactly only where the cross term vanishes" by
   the statement of what the third term is: the difference between the two readings.
7. In §7.1 or §9, three sentences: attention and weighting are covered through their effect
   on the decisions of the declared family; a statement that is no mistake, used to trigger
   one, is charged; an incentive is charged only through the gap it produces.
8. In §9, the relation to the account's own definitions: the guard by his forecast
   corresponds to "from his perspective"; lines IV and V to "it really is a mistake and she
   makes it"; line I to the "by", located in his objective and not in an act; the guard is
   stricter where a mistake is forecast and is not the means.

## 4. Deliverables

Commit and push after each lettered deliverable; write each commit message to a new uniquely
named file and read it back before committing.

**A.** `STATEMENT.md` corrected (at most 470 lines) and `PROOFS.md` corrected (at most 370
lines), sections 2 and 3 above; every statement keeps its mark, and the marks say which
proofs an outside review has now read (review 78: all of `PROOFS.md` as it stood) and which
are new since.

**B.** `run.py`: every instance of sections 2 and 3, the replaced pooled instance with traders
who see the form, the two readings of Proposition Inv; the old checks kept or corrected.

**C.** `COMPANION.md` (item 11) and `RELATED.md` (the book's sections named for the
trickery-and-pressure part; nothing else unless a sentence contradicts A).

**D.** The record: `REVIEWS.md`; `DECISIONS.md` (the two entries of section 1; your choices);
`CURRENT.md`, `README.md`, `PROVENANCE.md`; items updated where their text names what
changed (the target for (Coh) in the limit goes into the item for the Lean port or a new
item, numbered after the last on `main` and on this branch); regenerated files; handoff
views after the report's names list. A section *Second follow-up* appended to `REPORT.md`
with deviations, what was not shown, new names (provisional), outstanding maintainer actions,
attribution. Rewrite the pull request body for the round as it now stands, keeping the Model
attribution section. Gates as before (stage the report before `tests/run.py`;
`~/.claude/scripts/resource-guard.sh wait 1800` before heavy jobs). Wait for every CI check
and report each one's final state from a fresh query.

## 5. Constraints

As `PROMPT-followup.md` §4. No text of the book and no restatement of its cases. Do not
contact any outside model. Commits signed off, trailers `Model:` naming yourself accurately
and `Prompt-author-model: Claude Fable 5.2 (Anthropic)`; no co-author line, no generated-with
footer; push to `origin` only; no forced push, no rebase; stay on the branch; do not merge.

## 6. On return

Write the same text to `/tmp/nm-fu2-FINAL.md` as your last message: the commits; how each
repair of section 2 now reads and where; Proposition Inv and its second form as they came
out; the instance that replaced the pooled one; what (Coh) is needed for and the target
stated; every choice you made; each gate and CI check's final state; anything in this prompt
that did not check out; anything you could not do.
