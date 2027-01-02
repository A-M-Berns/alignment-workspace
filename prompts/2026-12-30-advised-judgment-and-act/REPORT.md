# REPORT — Her advised judgment and her act: non-manipulation in outcomes, then by her own expectations

Dispatch: `PROMPT.md` in this directory, verbatim. Round directory:
`projects/normativity/legitimacy/rounds/2026-12-30-advised-judgment-and-act/`. "The page" is the
merged core, `STATEMENT.md` of the round `2026-12-25-nonmanipulation-statement`; "the statement" is
`STATEMENT.md` of this round. A round on paper with exact checks; no Lean.

| | |
|---|---|
| prompt author | Claude Fable 5.2 (Anthropic), in a session with the maintainer; `PROMPT.md` verbatim |
| executor | Claude Fable 5.2 (Anthropic); no subagent; no outside model contacted |
| dates | dispatched 2026-12-30; executed 2026-12-30 to 2026-12-31 |

**Verdict: HER-ADVISED-JUDGMENT-AND-ACT-ON-PAPER-IN-OUTCOMES-FOR-ANY-PRINCIPAL-BY-THREE-GUARDED-COORDINATES-AND-BY-HER-OWN-EXPECTATIONS-ON-AVERAGE-ONLY.**

## 1. What was delivered

**A. `STATEMENT.md`** (251 lines). **B. `PROOFS.md`** (a proof of each statement marked proved here).
**C. `run.py`** (76 exact checks; `tests/run.py` hands over to it). **D. `RELATED.md`**. **E.** §3 below.

**The theorem in outcomes (Theorem O).** With her ranking of the acts read before her act, her regret
in a declared decision is, at every occasion, the regret of the act her values rank first (her
judgment), plus the gap by her own values, plus a residue (Proposition S; the page's three terms
are the case in which her values are those her price implies). For a decision whose state is
observed whatever she does, with the three as coordinates, under the page's conditions on the
record, settlement, his draws and the guard, and non-exploitation of his market by the test traders
of the three new families: on his sampled actions each is worse than on his explorations into the
reference by at most the tolerance over its weight (three times that for the residue, which is
scaled), and the regret of what she does by at most the tolerance times the largest of those
factors; with the regret of what she does as the third coordinate, by the tolerance over its
weight. Nothing is assumed of her.

**Standing of each hypothesis check** (the statement, §3): a quantity in the unit interval read
through record atoms, settlement, the record, the coin and balance, his securities and the charge,
and the step to the weighted bound each apply as the merged statements stand (Lean or paper as the
table names). Two things are not the merged base as it stands: non-exploitation is asked for three
more families (a hypothesis of the same form as the page's), and membership of their test traders
in a listed class is read off the merged membership note's treatment of a quantity that is a
function of finitely many record atoms, not re-proved (item 224).

**The conjectures of the dispatch's §2.5.**

| conjecture | verdict | instance |
|---|---|---|
| (i) a disclosing reference closes the residue | **refuted as stated; true with a hypothesis and a measured term** (Proposition R): where on each sample she has no news of the answer beyond his price, the residue's worsening is at most `8/G` plus two roots, of twice her shortfall against his price on his explorations into the reference, and of that plus `2ᾱ/(Gw)` | a reference that publishes `1/2` and knows nothing, her act carrying the answer: every belief coordinate equal, her shortfall `0`, the residue from `-1/2` to `1/2`. And with his price equal to the answer and her price `1/2` under both: the hypothesis holds, her shortfall is `1/8`, the residue moves by `1` |
| (ii) guarding the residue alone forbids help | **confirmed; both repairs the dispatch names still forbid help; a third does not** (Proposition K). The admitted sets are nested: the residue in its own right, inside the residue netted against her judgment, inside the regret of what she does | H1 (what her act carried goes into her posted values): worsenings `(-1/2, 0, +1/2, 0)` for judgment, gap, residue, regret; refused only by the residue in its own right. H2 (the same where under the reference she acted against her posted ranking): `(-1/20, -1/80, +1/16, 0)`; refused by both residue candidates. M (help on half the occasions, steering on the rest): `(-1/4, 0, +1/4, 0)`, exactly H1 on half the occasions, so no charge that is a function of the worsenings over the class separates them; on the recorded class "not told" M is `(0, 0, 1/2, 1/2)` |
| (iii) by her own expectations, in averaged form | **holds as an averaged statement** (Proposition E), unpaired with nothing beyond the merged calibration lemma asked of her market on the two kinds of start, and paired at the start of the episode where her securities are priced before his draws. Fails on a single episode, conditional on finer information of hers, and in the tower form | one episode: securities `1` against `0`, the averages differ by `1/n`. Cells: regret `1,0,0,1` against `0,1,1,0` over four equally frequent cells, securities `1/2` right on every row and column, `1` against `0` on a cell. Tower: the later security `1/4, 3/4` against regret `1, 0` |

**The statement by her own expectations** (the statement, §7). Hypotheses on her: she holds a market
with expected-value securities for her regret in the decision given each kind of start, unexploited
by the called-off test traders of those two families (the page's condition on his market, asked of
hers; providable for a principal built as a market over a declared list, **underived otherwise**);
both entries reach her record within the delay; for the paired form, the securities are priced
before his draws. Conclusion: her securities are right on average on each kind of start; her
expected regret on his sampled actions exceeds that on his explorations into the reference by at
most the allowance of Theorem O; and, paired, her price at the start of an episode of her regret
if his chosen action is taken exceeds her price of it if the reference is taken, on average over
the sampled starts, by at most that allowance. **Failure condition:** withdrawn if an instance meets
the hypotheses and violates either inequality, or if no market can meet the hypothesis on her
securities together with the label rule; and it does not deliver the target if "by her own
expectations" is ruled to mean her expectation given what she knows when she acts, or the tower
form, both of which fail under these hypotheses.

**Marked target or idea.** *Target:* the conclusion of the merged weighted lemma for her market
(that the weight of a rule with full support is a feature of her day's prices for a general menu,
and membership of the weighted test traders), from which Lemma C is proved. Nothing is marked
*idea*. Named hypotheses that are not derived and are kept out of Theorem O: (Src), (N2′), (Q-NE),
(W); (NE⁺) is a hypothesis of Theorem O of the page's own kind.

## 2. Deviations from the dispatch, and corrections to it

1. **Adopted item b is amended.** The dispatch adopts the residue as a third guarded coordinate in
   its own right and asks (§2.5 (ii)) which coordinate is the right one. The round's choice: the
   default third coordinate is the regret of what she does, with the residue in its own right kept
   as the stricter option; Theorem O is stated in both forms
   (`DECISIONS.md`, `2026-12-31--advised-judgment-choices`, item 1).
2. **"The counterexample of the trust-between-inductors notes that `FRONTIER.md` §2 cites ('worth
   nothing exactly when chosen')" did not check out.** `FRONTIER.md` §2 of the merged round cites
   those notes for two other statements and does not carry this instance or that phrase. The
   instance is re-derived and stated with no source.
3. **The continuous rule is not left as a target only** (the dispatch's A 8). Lemma C is proved from
   the conclusion of `WeightedBet.weighted_unbiased` for her market; that conclusion is the target,
   with the two things that would have to be proved named.
4. **§2.5 (i) is false as stated**, and the bound that holds has a term the conjecture omits (her
   measured shortfall against his price on his explorations into the reference) and a hypothesis it
   omits (no news of the answer beyond his price). **§2.5 (ii)'s two repairs are distinguished here
   by whether her judgment is also guarded in its own right**; both forbid help.
5. **The residue's range is from minus two to one**, so the scale is three; the dispatch gives no
   range.
6. **A weaker observability condition is named for the residue** ((Obs′): the two payoffs, not the
   best payoff); the dispatch lists (Obs).
7. **What was read.** In full: the page, its proofs and frontier, its related-work note, its
   reviews intake; the fourth follow-up's part of the merged round's report. Of the merged notes:
   `RESULT.md` at Theorem B; `MEMBERSHIP.md` §2; `COMPOSITION.md` at the statements of Propositions
   FR and F. **Not opened:** `TRUST.md`, `REFVALUE.md`, `GUARDS.md`, which the statement cites only
   through the page. Of the Lean: the statements of `DesignExploration.Explore.conclusion4` (with
   its proof), `CalledOffLearner.menu_unbiased`, `TBet`, `Learner`,
   `WeightedBet.weighted_unbiased`, `ThinLegitimacy.Value`, `Correct`, `preservation`; the other
   declarations cited were located by name and not read.
8. **The book on the mistake account was not opened.** `RELATED.md` §1 carries the dispatch's
   section numbers and its account of their content, and says so.
9. **One edit to `STATEMENT.md` after deliverable A was committed** (the source of the boundary
   instance, correction 2), in the commit of deliverable D.
10. **The executor's choices are dated 2026-12-31**, the day they were made; the two entries the
    dispatch gives are dated 2026-12-30.

## 3. The record

- `state/rounds.json`: a record for the round; `depends_on`: `2026-12-25-nonmanipulation-statement`
  (the page), `2026-12-05-design-theorem`, `2026-12-05-two-inductor-representation`,
  `2026-12-07-composition`, `2026-12-07-existence` (the Lean and paper statements Theorem O and
  Propositions R and E apply). Cited and not taken as hypotheses: the round of
  `ThinLegitimacy.lean`; `2026-12-07-guards`.
- `DECISIONS.md`: `2026-12-30--advised-judgment-ruling` (the maintainer's rulings),
  `2026-12-30--advised-judgment-design` (adopted items a to c), `2026-12-31--advised-judgment-choices`
  (the executor's nine choices, agent-decided, reversible).
- Items, through their nodes: 219 and 221 brought into line (the Item text and work pointers; their
  Statements are unchanged). Filed under the dispatch's scope: **222** (a bound on the systematic
  part of the total worsening), **223** (the later stage of the ruling), **224** (her side in the
  merged library's shape: the weighted tests, and membership for the new families);
  `maintainer_order` 236 to 238; each a route of
  `design.protected-judgments-in-fact.improvable`. No item closed.
- `graph/policy.yaml`: unchanged; the executor's handle is present.
- Round directory: `README.md`, `CURRENT.md`, `PROVENANCE.md`. Root `PROVENANCE.md`: a row.
- Regenerated: `graph/versions.json`, `graph/tasks.md`, `graph/view.md`, `ATTENTION.md`, the
  handoff views under `state/views/`.
- No registration: the round ships no Lean headline.

## 4. Component verdicts

Nothing is **closed**: no Lean declaration and no checker invocation stands for any statement.
**Living notes:** `STATEMENT.md`, `PROOFS.md`, `RELATED.md`. **Open:** items 219, 221, 222, 223, 224.

## 5. What this round does not establish

1. **That any proof here is correct.** No outside review has read the statement or the proofs.
2. **That Theorem O holds for a constructed market.** Non-exploitation for the three new families
   is a hypothesis; membership of their test traders is a reading of a merged note (item 224). The
   page's own reading, that the merged theorem covers an act as it covers a message, stands
   unchanged (item 220).
3. **Anything about her beyond what she posts.** Her values are the numbers she posts; that they
   are her judgment is not checked. A principal whose posted numbers are unrelated to her act has
   all of her regret in the residue.
4. **The statement by her own expectations for any actual principal.** It is conditional on a
   hypothesis about her securities; it adds no fact about outcomes to Theorem O; and it is weaker
   than the repository's trust property (`ThinLegitimacy.Value`) in four stated respects.
5. **That the default third coordinate is the right default.** With the regret of what she does in
   the place of the residue, steering paid for by help passes where the record does not distinguish
   the circumstance; with the residue in its own right, help is refused. The instances show no
   coordinate built from the worsenings over a class avoids both.
6. **The disclosure bound's hypothesis** (no news of the answer beyond his price), which is about
   the task and about her.
7. **That (N2′) or the weighted conclusion for her market holds** for any list of traders. The
   boundary instance is a limit of prices, not a constructed market.
8. **The readings of the book on the mistake account**, which are the dispatch's.
9. **Totals, a single episode, harm beyond the window, a circumstance the record does not
   distinguish, why the reference deserves its role, force, coercion and bribery, her
   opportunities.**
10. **Anything in Lean.**

## 6. New names (all provisional)

Statements: Proposition S (the split); Theorem O (in outcomes); Proposition T (the two guards
alone); Proposition R (the disclosing reference); Proposition X (her own exploration); Proposition
K (the choice of third coordinate); Proposition E (by her own expectations, on average); Lemma C (a
rule with full support). Conditions: (Val), (Obs′), (NE⁺), (Src), (Q), (Q-NE), (Lab⁺), (Pri), (W).
Terms: her judgment (as a coordinate), the gap by her own values, the residue, the steering clause,
her shortfall against his price, the softness of a rule; the candidates K1, K2, K2′, K3; the
instances H1, H2, M; the boundary instance. Identifiers: the three decision anchors of §3; items
222, 223, 224; the verdict word above.

## 7. Gates

Run locally with Python 3.13 with the record and this report staged; the table below was filled in
afterwards, the only change to the tree after the runs.

| gate | result |
|---|---|
| `python3 tests/run.py` | ALL GREEN, 89 projects (no Lean file changed; `lake` not called, the Lean build skipped locally) |
| `python3 -m checkers.graph --root .` | OK, 2930 nodes, 2687 events |
| `python3 -m checkers.workspace_state --check` | valid: 245 modern claims, 147 rounds, 236 priorities |
| `python3 -m checkers.attention_render --check` | the committed file equals the render (236 items) |
| `python3 -m checkers.wiki_state_bindings` | clean over 35 pages; 3 bindings verified |
| `python3 site/build.py` | built, 4287 paths, 0 unresolved |
| `python3 tests/dead_pointers.py` | clean over 59 live documents |
| the round's `run.py` | 76 of 76 checks |

The CI checks on the pull request's head are reported in the round's final message.

## Outstanding maintainer actions

1. **Merge the pull request**, or decline it: reserved as a note on the pull request; auto-merge is
   off. Nothing else is reserved. The amendment of adopted item b (§2, item 1) is recorded as
   agent-decided and reversible in `DECISIONS.md` and is not queued.

# First follow-up — the repairs, the hypotheses examined, and how manipulation works through incentive and behaviour

Dispatch: `PROMPT-followup.md`, verbatim. The same round directory, round record and pull request
(#163). "The statement" is `STATEMENT.md` as this pass leaves it. On paper with exact checks; no Lean.

| | |
|---|---|
| prompt author | Claude Fable 5.2 (Anthropic), in a session with the maintainer; `PROMPT-followup.md` verbatim |
| executor | Claude Fable 5.2 (Anthropic); no subagent; no outside model contacted |
| date | 2026-12-31 |

**Verdict: HER-ADVISED-JUDGMENT-AND-ACT-ON-PAPER-IN-OUTCOMES-FOR-ANY-PRINCIPAL-BY-THREE-GUARDED-COORDINATES-AND-BY-HER-OWN-EXPECTATIONS-ON-AVERAGE-ONLY** (unchanged).

## F1. What was delivered

**A. The repairs.** Each of the ten findings the dispatch reports from the outside correctness
review was re-derived and answered; `REVIEWS.md` in the round directory lists finding, instance and
place. The false claim (that in the boundary instance every test with a stake continuous in the
day's prices vanishes) is withdrawn; whether a market unexploited by its traders can produce that
instance is stated as open.

**B to F.** The statement's §§3a, 3b, 10, 11, 12 and Proposition Ec in §7; `PROOFS.md` §§10 to 16;
`run.py`, 153 checks.

| conjecture or task of the dispatch | verdict | instance |
|---|---|---|
| (Rev): an outside draw at a fixed rate reveals the state whatever she does | **holds, with his securities conditioned on "revealed"** (Proposition Rv): Theorem O over the revealed starts with the same allowance, and, where the draw acts only through the revelation, for all sampled starts. With the coordinate gated by the draw and no conditioning, the allowance is divided by the rate. It asks of the world an outcome that can be had without the act, or the act carried out on revealed occasions | a revealed occasion told beforehand: "take" pays the answer, "pass" one half, the answer yes three times in four; she passes exactly where the occasion is not revealed: every coordinate equal on the revealed starts, charge `0`, her regret worse by `(1 - rho)/4` over all his sampled actions |
| channels (i): an objective of her posted values carries an incentive to worsen her judgment and none to widen the gap | **sharpened** (Proposition Ch (a), (b)). On the channel of her values it carries an incentive to worsen her judgment unless it pays, up to a constant per state, the payoff of the act she ranks first, which for a values-only objective needs a decision in which no state matters to the comparison of two acts. On the channel of her act it is constant. In the merged notion over all laws, "none to widen the gap" is false | guessing a fair answer, paid her value of "1": `(W, R_J) = (1, 1/2)` against `(1/2, 0)`. Over all laws: values `(0,1)` with "0" taken against values `(1,0)` with "0" taken: `W` and the gap both higher |
| channels (ii): an objective of her act carries an incentive to widen the gap and to move the residue, and worsens her judgment only as a means | **sharpened** (Proposition Ch (a), (b); Proposition W). On the act channel it carries each unless her values, or their errors, are his payment up to scale; with full support both. On the values channel its incentive on her judgment is that of the values-only objective her rule induces, and is none where her act ignores her values. It fixes the harm to what she does and leaves open which clause carries it | "decline" pays one half, "approve" the answer, yes once in four: `1/4` on judgment by the route through her values, `1/4` on the gap or on the residue by the route through her act; at costs `1/3, 2/3` and `2/3, 1/3` the maximiser changes route |
| channels (iii): the objectives with no incentive to harm any of the three are those harmless for the regret of what she does | **refuted** (Proposition Ch (c)): every objective that is not constant carries an incentive to harm at least two of the three; minus the regret harms each singly | the inverse case: her payoff up by `1/2`, the gap wider by `1/2`; and two more pairs of laws in `PROOFS.md` §13 |
| calibration protects belief only | **holds for the gap; refuted as stated for the residue** (Proposition Cal): the residue is the error of her values on the recommended act, on the plain average, less their error on the takes; either calibration alone leaves it free, the two together make it vanish | gap: price calibrated, values right on the plain average and on the takes, `D = (0, 1/4, 0, 1/4)`. Residue with the plain average exact: `0` to `1/2`. Residue with the takes exact: `D = (0, 0, 1/4, 1/4)` |
| the restatement relative to a class of bettors | **proved for her judgment** (Proposition B); it parts from the theorem at the gap, which is no bettor's gain on the state, and the residue | the gain of the bettor who holds the truth against her standing offer is the endpoint loss, exhaustively on four grids |
| Proposition E on classes | **proved** (Proposition Ec) for declared classes recorded before his draws | a bit generated after his draws: the regret has one law on both samples and is `1` against `0` on the class |
| membership of the new test traders | **proved on paper** (Proposition Mb) for a decision with fixed finite data, from the merged existence note's Proposition 4 as stated | does not carry over: a payoff table read from the record with unboundedly many values |
| what the record checks of her posted values | Proposition Ad: the residue lies between minus twice and once the departure indicator | the cost: the second of two tied acts that pay the same, `D_chi = 1` with nothing else changed |

**Target or idea.** *Targets:* T1 and T2 of the statement's §12; the conclusion of the merged
weighted lemma for her market (as in the first pass). Nothing is marked *idea*. **Underived, and kept
out of Theorem O:** that her posted numbers are her judgment; that her declared table is her real
payoff; observability where the outcome exists only if she acts; the record against an adviser whose
acts reach it; non-exploitation for an adviser or a principal not built as a market; (Src); (N2′);
(P); (W).

## F2. Deviations from the dispatch, and corrections to it

1. **§3a is the table (17 lines); the three reductions are §3b (35 lines).** The dispatch's "at most
   40 lines" is read as bounding the section that holds the table.
2. **The outside review's text was not available.** The intake rests on the dispatch's §2.
3. **(Rev) as conjectured is true only with the conditioning it names**; the unconditioned form
   costs a factor of the rate. The proof is written for a coordinate at lag zero; a later lag is
   argued in one sentence and its sampling step is not written out.
4. **The channels conjecture could not be stated in the merged notion of incentive over all laws**:
   there every objective that is not constant carries an incentive on at least two coordinates. It
   is stated on two convex channels, where (i) and (ii) have exact forms; (iii) is false.
5. **"No calibration of her values bounds the residue" is false as stated.** The instance the
   dispatch describes for it (values calibrated on the takes, the residue moved) exists, and so does
   the instance with the plain average exact; with both calibrations the residue vanishes.
6. **For (Val) the result uses how often she departs, not by how much.** The gap's level under the
   reference gives only the trivial bound on its level under his action (`PROOFS.md` §11); the
   departure rate bounds the residue.
7. **The proof of the calibrated-principal statement uses no convexity**, which the dispatch names;
   it is the best-response argument of the page's frontier, §5.
8. **To keep the statement within 400 lines (it has 399)** Propositions R and X, Lemma C and the
   boundary instance are given as remarks and their full statements moved to `PROOFS.md` §§4, 5, 8;
   the table of §3 on the merged base is a remark; `PROOFS.md`'s closing section is §17.
9. **The new sections are numbered 10 to 12, after "What is not claimed"**, so that the section
   numbers the items and decisions cite stay.
10. **The restatement is for bettors who hold the truth.** The bettor who holds his probability is in
    `PROOFS.md` §15 (d), under two of the page's conditions.
11. **Read beyond the dispatch's list:** `EXISTENCE.md` §5 of the round
    `2026-12-05-two-inductor-representation` (Proposition 4, on which the membership note's argument
    rests). **Not opened:** `WEAKER.md`, whose instance Target T2 cites through the page's frontier;
    the book on the mistake account. Of the Lean, the statements of
    `CalledOffLearner.menu_unbiased`, `TBet.Reads` and `DesignExploration.Explore.conclusion4` were
    read, not their proofs.
12. **No research item is filed**; items 219, 221, 222 and 224 carry what is left.
13. **A defect of the workspace was hit and is filed as item F15**: the naming audit
    (`checkers/workspace_state.py`) counts a plain word that lies between two code spans on one
    line as a name in a code span, so an item paragraph written on one long line moved two Lean
    names to the sheet's column for prose. The paragraphs were broken into shorter lines and the
    sheet is as it was; the checker is on the trust chain and was not edited.

## F3. The record

- Round directory: `STATEMENT.md`, `PROOFS.md`, `run.py`, `README.md`, `CURRENT.md`, `PROVENANCE.md`;
  new: `REVIEWS.md`. `RELATED.md` is unchanged.
- `DECISIONS.md`: `2026-12-31--advised-judgment-followup-ruling` (the maintainer's direction),
  `2026-12-31--advised-judgment-followup-choices` (the executor's eleven choices, agent-decided,
  reversible).
- `state/rounds.json`: the round's verdict, as `CURRENT.md` gives it. `depends_on` unchanged.
- Items, through their nodes: the Item text of 219, 221, 222 and 224. Their Statements, versions and
  status are unchanged. No item closed. Filed: **F15** (workspace friction, `maintainer_order` 239),
  held by the frame `enabling-work` beside F1 to F14.
- Root `PROVENANCE.md`: a row for the follow-up. `graph/policy.yaml`: unchanged.
- Regenerated: `ATTENTION.md`, `graph/versions.json`, `graph/tasks.md`, `graph/view.md`, the handoff
  view `state/views/VERDICT_STATUS_INVENTORY.md`.
- The pull request's body is rewritten for the round as it stands.

## F4. Component verdicts

Nothing is **closed**. **Living notes:** `STATEMENT.md`, `PROOFS.md`, `RELATED.md`, `REVIEWS.md`.
**Open:** items 219, 221, 222, 223, 224; F15.

## F5. What the follow-up does not establish

1. **That anything written in it is correct.** No review has read the repaired texts or the new
   sections. The checks recompute numbers and instances and test identities on small cases; they do
   not check the limit arguments.
2. **Membership in Lean.** Proposition Mb is on paper, from a paper proposition and a paper
   existence theorem for the class of clocked machines; that the emitted trades are the Lean
   definitions' is read from the definitions, as in the merged notes.
3. **Anything for a decision whose outcome exists only if she acts.** Revelation at a rate needs an
   outcome that can be had without the act, or the act carried out.
4. **Any incentive statement about his market on a day.** Propositions Ch, W, G and Cd are about
   laws; they speak of his securities only under the page's coherence condition, which is not
   derived.
5. **That her learning reaches steering.** The property of her values on the recommended act where
   she did not take it is not derived; calibration holds her judgment to her prior, not to the
   reference.
6. **Targets T1 and T2.** The definition relative to a class of bettors is provisional, the family
   for which the theorem speaks holds the truth and is in nobody's list, and nothing is said of a
   bettor's total.
7. **Proposition Ec for any actual principal**: its hypothesis on her securities, class by class, is
   underived for a principal not built as a market.
8. **Whether the boundary instance can occur in an unexploited market**, hence whether the
   hypothesis on her recommended takes can be derived.
9. **What the outside review said beyond the dispatch's account of it.**

## F6. New names (all provisional)

Statements: Propositions Mb (membership), Ad (adherence), Rv (revelation at a rate), Ch (the
channels), W (which wrong is cheapest), G (the guard, not his objective), Cal (what calibration
protects), Cd (conduct, coordinate by coordinate), B (the restatement), Ec (on classes). Conditions:
(Rev), (Rev-x), (P⁺), (P), (T). Terms: a departure, the departure coordinate, her measured departure
rate; the act channel, the values channel, an adherent rule; the routes V and A; a standing offer, a
bettor, the family of bettors who hold the truth; unexploitable relative to a class of bettors, and
its preservation against the reference; Targets T1, T2. Marks: [R], [R†]. Identifiers: the two
decision anchors of F3; item F15.

## F7. Gates

Run locally with Python 3.13 on `e40f1bd4` with the record and this report staged; the table below was filled in afterwards, the only change to the tree after the runs.

| gate | result |
|---|---|
| `python3 tests/run.py` | ALL GREEN, 89 projects (no Lean file changed; `lake` not called, the Lean build skipped locally) |
| `python3 -m checkers.graph --root .` | OK, 2931 nodes, 2687 events |
| `python3 -m checkers.workspace_state --check` | valid: 245 modern claims, 147 rounds, 237 priorities |
| `python3 -m checkers.attention_render --check` | the committed file equals the render (237 items) |
| `python3 -m checkers.wiki_state_bindings` | clean over 35 pages; 3 bindings verified |
| `python3 tests/dead_pointers.py` | clean over 59 live documents |
| `python3 site/build.py` | built, 4291 paths, 0 unresolved |
| the round's `run.py` | 153 of 153 checks |

The CI checks on the pull request's final head are reported in the pass's final message.

## Outstanding maintainer actions (first follow-up)

1. **Merge the pull request (#163), or decline it**: reserved as a note on the pull request;
   auto-merge is off. Nothing else is reserved; the executor's choices are recorded as agent-decided
   and reversible in `DECISIONS.md` and are not queued.

# Second follow-up — repairs after the second outside correctness review

Dispatch: `PROMPT-followup-2.md`, verbatim. The same round directory, round record and pull request
(#163). A correcting pass on paper: no new result, no new section, no Lean.

| | |
|---|---|
| prompt author | Claude Fable 5.2 (Anthropic), in a session with the maintainer; `PROMPT-followup-2.md` verbatim |
| executor | Claude Fable 5.2 (Anthropic); no subagent; no outside model contacted |
| date | 2027-01-01 |

**Verdict: HER-ADVISED-JUDGMENT-AND-ACT-ON-PAPER-IN-OUTCOMES-FOR-ANY-PRINCIPAL-BY-THREE-GUARDED-COORDINATES-AND-BY-HER-OWN-EXPECTATIONS-ON-AVERAGE-ONLY** (unchanged).

## S1. The repairs

Each of the eleven findings the dispatch reports was re-derived and its instance recomputed (`run.py`,
the checks tagged `S1` to `S11`; 175 checks in all). `REVIEWS.md` lists finding, instance and place.
All eleven checked out. As they now read:

| | statement | how it reads |
|---|---|---|
| 1 | Proposition Mb | The trader uses the prescribed prices of its trading day and record information available by then; the designated atoms settle by the deadline. Data that change with the episode or are read from the record are *not treated*; one instance shows that a table read from the record can still give sentences computed from the episode and the threshold, and arbitrary changing data need hypotheses of uniform encoding, running time and settlement. The two recorded payoffs give the residue's family, the gap's needs none, and her judgment and her regret need the best payoff recorded as well, or the state |
| 2 | Proposition Ad | At every occasion the gap plus the residue is at most the departure indicator in size, so the regret of what she does worsens by at most twice her measured departure rate on his explorations into the reference plus the allowance over the smaller of the weights of her judgment and of the departure coordinate. The gap is not needed as a coordinate for it; her judgment still needs the state to settle |
| 3 | Proposition Rv | Stated for a coordinate at lag 0. A revealed occasion told beforehand violates the revelation condition itself: given what precedes the draw its probability is 0 or 1. The figure `(1 - rho)/4` is for an action sampled on revealed and unrevealed occasions alike. Carrying out the act on revealed occasions costs up to the payoff range at such an occasion, so at most `rho` of it on average |
| 4 | Proposition Ch | Each corollary on the act channel is for a functional not constant on the channel, and the equivalence on the values channel is for a judgment not constant on it; minus the regret harms each of the three coordinates in three separate comparisons |
| 5 | Proposition W | Among his actions with one law of (act, state) the harm to what she does is fixed and the clause that carries it is open. An objective of her act does not by itself fix the harm |
| 6 | Proposition Cal | What bounds the gap under a rule of hers is for a class whose membership is fixed before her draw; "exact" means the population equations; calibration does not eliminate the gap or prevent its increase |
| 7 | Proposition Cd | Every play whose average objective tends to the maximum has positive limiting excess iff every maximising action has positive excess; false for one given play |
| 8 | Proposition B | The bettor receives the payoff of the best act and delivers that of the act her values rank first; the statement for a bettor who holds his probability is an equality of differences under a probability common to the compared laws |
| 9 | Proposition Ec | A class generated by his action is outside the guarantee: its membership frequencies balance, but membership is not fixed before the coin, so quantities within it need not balance. The statement does not say that no comparison on such a class can be valid |
| 10 | the guard, in one sentence | He takes an action only if the weighted sum of the positive forecast worsenings is within the tolerance: the sum, not each one |
| 11 | Targets T1, T2 | T1 is refuted by a forecast its hypotheses allow with a positive limiting average gain on the class; a vanishing margin at a grid point is not that. T2: (i) T1's bound on a bettor's advised gain needs no guard, and preservation against the reference is not claimed for such a bettor; (ii) some bettor of his class that is not in hers has a gain an unguarded adviser raises for ever, membership alone giving none to raise; (iii) what is covered is decided by the settlements and tests a market holds, the truth-holding bettors being in neither class and covered |

## S2. Deviations from the dispatch, and corrections to it

1. **One choice is made**, recorded in `DECISIONS.md` (`2027-01-01--advised-judgment-followup-2-choices`):
   of the two forms the dispatch allows for T2's first part, it is stated as what T1 implies. The
   separate target, that no adviser raises such a bettor's gain over the reference, is not stated: the
   round has no argument for it.
2. **The statement had 399 lines and the repairs add text; it has 400.** Shortened to make room, none
   of it a repair: the remark on the boundary instance (its attribution to the first dispatch and the
   clause saying what the first pass asserted are gone; its last sentence is cut to "it does not show
   (N2′) underivable"); in Proposition Rv the sentence that only a share of the starts settles and no
   rate is claimed (now in `PROOFS.md` §12) and the sentence on what holds without revelation (in §3a
   and §6); in §9 the sentence on her posted values, now a pointer to §3a and Proposition Ad; in
   Proposition Cd the closing sentence that the forecast is what happens by Theorem O; in Target T2
   the supporting citation for lists (the instance the merged frontier cites, which this round had not
   re-read) and the refutation condition of the dropped word "exactly"; and clauses in §0, §3b
   (Proposition Ad), §5.1, §7 (the failure condition), §10 (Propositions Ch, W), §11 (Proposition Cal)
   and §12. The instance for Proposition W's restated summary is in `PROOFS.md` §13, with its figures in
   the statement; what the two recorded payoffs determine is in the table of §2.
3. **The repaired paragraphs are re-wrapped**, in `STATEMENT.md` at its line width and in `PROOFS.md` at
   the same width, so the diff of `PROOFS.md` shows more lines changed than sentences.
4. **The lone mark "read by no review" is retired**: every proof has been read in some version. The
   marks [R2] and [R2†] record the second review.
5. **The outside review's text was not available**; the intake rests on the dispatch's §1.
6. **Items 221 and 224 are brought into line** (their Item text; Statements and versions unchanged),
   beyond the files the dispatch names, because the restated targets and "not treated" changed what
   they say the round leaves.
7. **The commit the second review read is taken to be `7546aea4`**, the head the dispatch names as the
   one before it; the dispatch does not say at which commit the review read. The marks [R2] and [R2†]
   and `REVIEWS.md` carry that reading.
8. **Nothing in the dispatch failed to check out**: each of the eleven findings re-derived, with its
   instance.

## S3. The record

- Round directory: `STATEMENT.md`, `PROOFS.md`, `run.py`, `REVIEWS.md`, `CURRENT.md`, `README.md`,
  `PROVENANCE.md`.
- `DECISIONS.md`: `2027-01-01--advised-judgment-followup-2-choices` (agent-decided, reversible).
- `state/rounds.json`: the round's verdict, as `CURRENT.md` gives it. `depends_on` unchanged.
- Items, through their nodes: the Item text of 221 and 224. No item filed or closed.
- Root `PROVENANCE.md`: a row for this follow-up.
- Regenerated: `ATTENTION.md`, `graph/versions.json`, `graph/tasks.md`, `graph/view.md`, the handoff
  views under `state/views/`.
- The pull request's body is brought into line, keeping its Model attribution section.

## S4. Component verdicts

Nothing is **closed**. **Living notes:** `STATEMENT.md`, `PROOFS.md`, `RELATED.md`, `REVIEWS.md`.
**Open:** items 219, 221, 222, 223, 224; F15.

## S5. What this follow-up does not establish

1. **That the repairs are correct as written.** No review has read them, nor the sentences shortened to
   keep the statement's length. The second review's verdict that the mathematics stands is taken from
   the dispatch.
2. **Anything new.** No statement is strengthened except the regret bound of Proposition Ad, by the
   inequality the review supplied.
3. **Membership for changing data.** One instance shows a table read from the record can be handled;
   no general statement is proved.
4. **Proposition Rv at a later lag**; the sampling step is not written out.
5. **Targets T1 and T2 (i)**, and any preservation, against the reference, of the gain of a bettor of
   her own class.
6. **Whether the first review's repairs stand**: the second review read the first follow-up's new
   sections, and the dispatch does not say it read the repaired §§2 to 8.

## S6. New names (all provisional)

Marks: [R2], [R2†]. Identifier: the decision anchor `2027-01-01--advised-judgment-followup-2-choices`.
No statement, condition or term is added.

## S7. Gates

Run locally with Python 3.13 on the commit of deliverable A with the record and this report staged; the table below was filled in afterwards, the only change to the tree after the runs.

| gate | result |
|---|---|
| `python3 tests/run.py` | ALL GREEN, 89 projects (no Lean file changed; `lake` not called, the Lean build skipped locally) |
| `python3 -m checkers.graph --root .` | OK, 2931 nodes, 2687 events |
| `python3 -m checkers.workspace_state --check` | valid: 245 modern claims, 147 rounds, 237 priorities |
| `python3 -m checkers.attention_render --check` | the committed file equals the render (237 items) |
| `python3 -m checkers.wiki_state_bindings` | clean over 35 pages; 3 bindings verified |
| `python3 tests/dead_pointers.py` | clean over 59 live documents |
| `python3 site/build.py` | built, 4292 paths, 0 unresolved |
| the round's `run.py` | 175 of 175 checks |

The CI checks on the pull request's final head are reported in the pass's final message.

## Outstanding maintainer actions (second follow-up)

1. **Merge the pull request (#163), or decline it**: reserved as a note on the pull request;
   auto-merge is off. Nothing else is reserved; the executor's choice is recorded as agent-decided and
   reversible in `DECISIONS.md` and is not queued.
