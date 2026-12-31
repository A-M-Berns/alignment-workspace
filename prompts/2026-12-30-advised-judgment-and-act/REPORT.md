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
