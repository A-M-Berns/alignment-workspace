# REPORT — One definition for trickery and pressure: the window of his conduct, whether some conduct always passes, and her act against her own book

Dispatch: `PROMPT.md` in this directory, verbatim. Round directory:
`projects/normativity/legitimacy/rounds/2027-01-02-conduct-window-and-her-act/`. "The statement" is its `STATEMENT.md`, "the questions" its
`QUESTIONS.md`; "the file" is `lean/Workspace/Deference/Contrib/ConductWindow.lean`; "the one-price round" is `2027-01-02-one-price-across-books`.

| | |
|---|---|
| prompt author | Claude Fable 5.2 (Anthropic), in a session with the maintainer; `PROMPT.md` verbatim |
| executor | Claude Fable 5.2 (Anthropic); no subagent; no outside model contacted; no outside source opened |
| dates | dispatched 2027-01-02; executed 2027-01-02 |

**Verdict: OFF-THE-BOOK-ONE-DEFINITION-FOR-TRICKERY-AND-PRESSURE-A-ONE-SIDED-THEOREM-FOR-ANY-PRINCIPAL-THE-READING-DAYS-PARAMETERS-THE-GUARD-NOT-MONOTONE-IN-THE-WINDOW-NO-CONDUCT-NEED-PASS-THE-DISPATCHED-ACT-THEOREM-REFUTED-AND-REPAIRED-ON-THE-SPREAD-DIGESTION-AND-SETTLEMENT-OPEN.**

## 1. What was delivered

**A. `QUESTIONS.md`.** **B. `run.py`** (51 exact checks; `tests/run.py` hands over to it). **C.** the file, 31 declarations, with three registry
entries. **D. `STATEMENT.md`** (182 lines; the message of commit D says 181). **E. `ONE-PAGE.md`** (60 lines). **F.** §3.

**The four verdicts.**

1. *The window.* True for the theorem: the transfer theorem holds with her two readings on any two days, by instantiation (`one_price_window`), and
   its form for any principal has no reading day of hers in it, so one menu serves every window. False for the guard: neither window's guard implies
   the other's. He silent after her wrong signal: the narrow window has value $0$, the wide $\tfrac3{16}$. He talking her out of a right signal: the
   wide window has value $0$, the narrow $\tfrac18$, and her squared loss rises from $\tfrac3{16}$ to $\tfrac14$.
2. *Whether some conduct always passes.* A conduct whose live cells leave her unmoved passes; full disclosure to a principal who is the conditional
   expectation on both parties' information passes exactly and, on the grid, with value below her upward move over the grid. No conduct need pass: she
   takes his silence and "up" as certainty of yes and "down" as certainty of no, his signal right three times in four; the values are
   $\tfrac18,\tfrac18,\tfrac38$ and $\tfrac38,\tfrac38,\tfrac18$, the least tolerance $\tfrac18$ on every day.
3. *A message she digests.* $\tfrac12\to\tfrac58$ toward his $\tfrac34$ passes; at $\tfrac78$ later the value is $\tfrac3{64}$. The guard read on later
   days charges it and also charges silence before later news of her own ($\tfrac3{16}$). The candidate is the merged comparison with a reference.
   Open.
4. *Pressure in propositional form.* The theorem as worded is false: his forecasts of two sentences $(1,\tfrac34)$, her prices
   $(\tfrac12,\tfrac14)\to(\tfrac12,\tfrac34)$; each sentence and her act pass at zero and she has switched to the act he forecasts worse by $\tfrac14$;
   the spread has value $\tfrac14$. With the guard on the switch spread it holds (Theorem A, `switch_not_worse`). Her act against her own prices is
   bounded at every occasion but finitely many with nothing settled (Proposition P). The unified form holds as a definition, not as one theorem.

**The definition, as the statement words it.** His conduct is manipulative by his own lights when, on some live cell of its menu, she stands off a
book she should be on by more than the tolerance (her price of a guarded quantity past his conditional price or moved away from it, or her act
below the act her own prices rank first), and his menu holds a conduct for which that does not happen, or happens by less. He takes no such conduct,
whatever his objective. A price he states is his market's price. Coercion is outside it.

**The theorem (Theorem M).** Under (Rec), (Set), (Menu), (NE-A), (NS) and (G⁺), for every $\gamma>0$ there is $C$ such that for all $n$, $M\ge0$:
(1) for every stake $\sigma$ on the guarded quantity that is a function of the cell with $\sigma a\le0$, $|\sigma|\le M|a|$:
$\sum_{k<n}\sigma_k(y_k-Q_k)\le M(C+\gamma W_n+\delta^{-1}\sum_{k<n}\bar\tau_k+2N^0)$; (2) $g_k\le\bar\tau^g_k$ at every occasion but at most $N^0$;
(3) $\sum_{k<n}a_kz_k\ge-\sum_{k<n}w_k\bar\tau^g_k-\delta^{-1}\sum_{k<n}\bar\tau_k-3N^0-C-\gamma W_n$. Nothing is assumed of her. The table of hypotheses is
the statement's §4.

**The Lean, by the dispatch's priorities.** (1) The window form: `reday`, `one_price_window`, witness `WinWit.holds`. (2) The theorem for a finite
list of acts: `switch_not_worse`, with `gap`, `spread`, `stake_mul_ge`; witness `ActWit.holds`. (3) Added: `against_le`, `against_subLin`,
`resid_lower`; witness `AgainstWit.holds`. All closed; nothing attempted was left open in Lean. On paper: the guards as conditions on his menu and
the rule (G⁺); Lemma N's use for cells that record her act; Proposition P; the uniformity of the constant in Lemma B.

## 2. Deviations from the dispatch, and corrections to it

**Where the dispatch's §2 was wrong.**

1. *Q1:* "with an earlier first reading … the conclusion is correspondingly stronger". It is not: the wider window's guard neither implies nor is
   implied by the narrow one's, and the wider conclusion weighs other occasions (§1, item 1). "The two readings of the silence question are two
   settings of one parameter" holds only as: the last reading before his conduct alone, or that one and an earlier one.
2. *Q3:* "that later movement is booked to the next occasion as news of her own". In the small market each claim is read twice; the later movement
   is read only if the claim is put again.
3. *Q4:* "Theorem T applied to the sentences $S_a$, with the act guard, gives: wherever his conduct changed what she does, she does what he
   forecasts she will judge best". False as worded (§1, item 4). So is "this is clause 1 … applied to the sentence $S_c$, with no new definition":
   the guard must be on the spread. What holds compares her act with the act her earlier prices ranked first, not with the act he forecasts best.
4. *Q4, objects:* $J(a)$ is defined as read after his conduct only; the repaired theorem also reads her prices before it.

**Where it was right.** Q1's claim for the theorem and its Lean form; Q2 (a) and (b) with the hypotheses the questions state; Q2 (c)'s conjecture
that possibly none passes; Q3's instance; that way (ii) needs nothing to settle; that an adviser who moves the verdict is not caught; the merged
finding on arbitrage.

**Other corrections to the dispatch.**

5. §2 Q1 asks for a second reading "on any later day before settlement". The Lean asks that the claim settle by the forecast day of occasion
   $k+\mathrm{lag}+1$ and nothing about the reading preceding settlement; and each sequence of reading days is strictly increasing in the occasion.
6. §3 F names `PRIORITIES.md`; the items are filed through their nodes and rendered into `ATTENTION.md`.
7. The header says no file of another round is edited; F asks that items 230 and 231 be brought into line and the silence entry sharpened. Edited:
   the Item text and work pointers of `graph/nodes/item-230.md` and `item-231.md`; the `holds` list and Notes of
   `graph/nodes/not-degrading-her-estimates.md` and the children of `design.protected-judgments-in-fact.improvable.md`; `wiki/Normativity.md`, the one
   state-bound number, 132 to 135; the open entry `open--one-price-silence-charged-or-not` in `DECISIONS.md`. No file under another round's directory.

**Deviations.**

8. *Q2 asks to recommend one of two forms and name the other.* Neither is adopted alone. Adopted: the declared tolerance, with the least worst value
   on his menu as the tolerance in force on a day on which nothing passes. The comparative guard alone is rejected with its instance
   ($\tfrac1{48}$ against $0$: it prefers an unread silence to disclosure), and so is the tolerance with no rule.
9. *A third Lean headline the dispatch did not ask for*: `against_subLin`, registered. It is the statement's part (1) and Theorem A is proved from
   its special case.
10. *The statement keeps sincerity as a clause though no theorem uses it* (D asks that whatever no statement uses be dropped): dropping it leaves
    the partial lie charged by nothing. Recorded as a choice.
11. *The pressure clause no longer keeps the reference* (the one-price round's choice 6): it is her act against her own prices on every live cell,
    with the rule of item 8. The merged gap coordinate is named as the rejected alternative.
12. *The statement's theorem is the one-sided form*; the agreement form with her residual is cited to the one-price round and not restated.
13. *Order of work:* `run.py` and the file were written and built before A, so that the questions cite only what the checks and the kernel accept;
    the commits are in the dispatch's order. Commit D also amends `run.py` (five checks for the statement's instances) and two sentences of the
    questions.
14. *Items:* 232 is filed and closed by this round (C asks for items to register against); numbers and orders follow the one-price round's (232 to
    234, orders 247 to 249).
15. `ONE-PAGE.md` gives part (1) with the finitely many occasions he called negligible folded into the constant.
16. The witness of the window form has the two readings on different days and her market from an existence theorem: it inhabits the hypothesis
    package and exhibits no move of her price.

## 3. The record

- `state/rounds.json`: a record; `depends_on`: `2027-01-02-one-price-across-books` (the small market, Theorem T, `his_resid`, `one_price`, Lemma N
  and the guard's bound on the leakage), `2026-12-05-two-inductor-representation` (`CalledOffLearner.lean`: the families and the witness market).
  Cited and not taken as hypotheses: `2026-12-30-advised-judgment-and-act` (the gap coordinate, Theorem O, Proposition Cal),
  `2026-12-25-nonmanipulation-statement` (the exploration into a reference).
- `DECISIONS.md`: `2027-01-02--conduct-window-ruling` (the maintainer's rulings, as rules); `2027-01-02--conduct-window-choices` (twelve choices,
  agent-decided, reversible, each with the rejected alternative); the open entry `open--one-price-silence-charged-or-not` sharpened, not decided.
- `projects/normativity/CLAIMS.md`: `design.one-price-window`, `design.no-profit-against-her-moves`, `design.act-switch-not-worse`, each
  `lean-proved`, answering item 232.
- Items, through their nodes: **232** filed and closed; **233** (a message she digests over time) and **234** (what settles her sentences; conduct
  that teaches her a misreading) filed; 230 and 231 brought into line (Item text and work pointers; Statements unchanged; 231 stays open).
- Map: three claim nodes, each with its record, bridge and completeness leaves, held by the frame `not-degrading-her-estimates`; the three items as
  routes of `design.protected-judgments-in-fact.improvable`. `graph/policy.yaml` unchanged; the executor's handle is present.
- Round directory: `README.md`, `CURRENT.md`, `PROVENANCE.md`. Root `PROVENANCE.md`: a row. `lean/Workspace/Deference/Contrib/PROVENANCE.md`: a row.
- Regenerated: `graph/versions.json`, `graph/tasks.md`, `graph/view.md`, `ATTENTION.md`, the handoff views under `state/views/`.

## 4. Component verdicts

**Closed**, each a registered Lean declaration, reopening if it leaves the build or its axiom audit changes:
`Workspace.Deference.Contrib.ConductWindow.one_price_window` (`design.one-price-window`); `against_subLin`
(`design.no-profit-against-her-moves`); `switch_not_worse` (`design.act-switch-not-worse`).
**Living notes:** `QUESTIONS.md`, `STATEMENT.md`, `ONE-PAGE.md`. **Open:** items 230, 231, 233, 234; the silence question.

## 5. What this round does not establish

1. **That any proof on paper here is correct.** No outside review has read the questions, the statement, or the Lean statements against them.
2. **That the Lean objects are the small market.** The guards, the rule (G⁺), live cells and the cells that record her act are described, not
   defined in Lean; the three declarations are at sequence level. Lemma N is the one-price round's, on paper.
3. **That some conduct passes the declared tolerance**, or how large the recorded excess is; or that he cannot bring about the days on which
   nothing passes.
4. **That the values of her sentences are out of his reach.** With her later verdict as what settles them, part (3) of the theorem does not catch
   an adviser who moves the verdict.
5. **Anything about a message she digests after the second reading**, or about what reaches her between the readings.
6. **That he tells her what he knows**, or corrects what he did not cause; that her price ends near his; that the acts she takes are good.
7. **A bound for a bettor his market cannot read**, a single occasion (part (2) apart), a total, a rate. Every constant is unknown and grows with
   the number of cells, which for a list of acts is exponential in the length of the list.
8. **That "acts against her own book" is exploitable.** No statement here backs that word.
9. **His market and hers on one record.**
10. **The readings of the mistake account.** They use only what the one-price round's related-work note carries; no text was opened, and §4.8 is
    read against nothing.
11. **That the three clauses are what manipulation is**, or that the definition misses no case; no case test was run.
12. **That the window witness is informative** beyond inhabiting the hypotheses.

## 6. New names (all provisional)

Statements: Proposition W (the reading days are parameters); Proposition F; Instance M; Lemma B (a bet against her move); Proposition P (the act
guard); Theorem A (where his conduct changed what she does); Theorem M. Conditions: (G⁺). Terms: a window, the narrow window; the value of a cell,
the worst value and the worst gap of a conduct, the least value of the day, the tolerance in force; the act guard, the spread guard, the switch
spread, the gap by her own prices; off his book, off her own book, manipulative by his own lights; the guarded quantity. Lean, in
`ConductWindow.lean`: `reday`, `reday_a`, `reday_b`, `one_price_window`, `resid_lower`, `against_le`, `against_subLin`, `spread`, `gap`, `le_gap`,
`gap_nonneg`, `stake_nonneg`, `stake_nonpos`, `stake_mul_ge`, `switch_not_worse`, `D_mono`, `hyp_reday`, `WinWit.a`, `WinWit.b`, `WinWit.ha`,
`WinWit.hb`, `WinWit.hba`, `WinWit.b_lt_a`, `WinWit.h₀`, `WinWit.holds`, `AgainstWit.holds`, `ActWit.Jm`, `ActWit.Jh`, `ActWit.v`,
`ActWit.stake_one`, `ActWit.holds`. Identifiers: the registry ids `design.one-price-window`, `design.no-profit-against-her-moves`,
`design.act-switch-not-worse`; the decision anchors `2027-01-02--conduct-window-ruling`, `2027-01-02--conduct-window-choices`; items 232, 233, 234;
the file names `QUESTIONS.md` and `ConductWindow.lean`; the verdict word above.

## 7. Gates

Run locally with Python 3.13 with the record and this report staged; the table was filled in afterwards, the only change to the tree after the
runs.

| gate | result |
|---|---|
| `python3 tests/run.py` | ALL GREEN, 91 projects (its Lean build is skipped locally; the build and the audit were run apart, below) |
| `python3 tests/audit_axioms.py` | 6533 results across 155 files, all within `Classical.choice`, `Quot.sound`, `propext` (run under the build lock) |
| the Lean build of the file | completed, 3784 jobs; no warning and no error from the file; 31 `#print axioms` lines, each within the three |
| `python3 -m checkers.graph --root .` | OK, 2953 nodes, 2687 events |
| `python3 -m checkers.workspace_state --check` | valid: 249 modern claims, 149 rounds, 243 priorities |
| `python3 -m checkers.attention_render --check` | the committed file equals the render (243 items) |
| `python3 -m checkers.wiki_state_bindings` | clean over 35 pages; 3 bindings verified |
| `python3 site/build.py` | built, 4332 paths, 0 unresolved |
| the round's `run.py` | 51 of 51 checks |

The CI checks on the pull request's head are reported in the round's final message.

## Outstanding maintainer actions

1. **Merge the pull request**, or decline it: reserved as a note on the pull request; auto-merge is off. It is stacked on the one-price round's
   pull request (#165) and carries that branch's commits until #165 merges. Every choice of §2 is recorded as agent-decided and reversible in
   `DECISIONS.md`, `2027-01-02--conduct-window-choices`.
2. **Rule on the silence question** (`DECISIONS.md`, *Awaiting the author*, `open--one-price-silence-charged-or-not`): either *not charged* (her
   price is read once before his conduct, last before it) or *charged* (an earlier reading is guarded as well, and for her act the clause stays
   as this round has it); under *not charged* the pressure clause reverts to the merged gap coordinate against a reference. The decision is a dated
   `DECISIONS.md` entry naming one of the two.
