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

## 8. Follow-up: the leakage is the harm; exploration; the statement rewritten

Dispatch: `PROMPT-followup.md` in this directory, verbatim. §§1 to 7 above describe the round before it and are unchanged; where this section
differs, this section governs (the statement, its definition and theorem, the one-page statement, the count of checks, the verdict, §4's list of
closed parts, §5 items 8 and 9, §2 items 10 to 12). "The leakage page" is the round's `LEAKAGE.md`; "the new file" is
`lean/Workspace/Deference/Contrib/LeakageHarm.lean`.

| | |
|---|---|
| prompt author | Claude Fable 5.2 (Anthropic), in a session with the maintainer; `PROMPT-followup.md` verbatim |
| executor | Claude Fable 5.2 (Anthropic); four read-only fetch subagents of the same model opened the sources of `RELATED.md`, given no text of this repository; no outside model contacted |
| dates | dispatched 2027-01-02; executed 2027-01-02 |

**Verdict: THE-LEAKAGE-IS-THE-HARM-BOTH-DIRECTIONS-IN-LEAN-FOR-A-BETTOR-WHOSE-COMPILED-TRADERS-DO-NOT-EXPLOIT-HIS-MARKET-NO-GUARD-NEEDED-FOR-IT-EXPLORATION-BOUNDS-THE-LEAKAGE-FROM-ABOVE-AND-TESTS-THE-MENU-HER-ACT-BY-HIS-FORECAST-OF-THE-SWITCH-CAUSALITY-OF-THE-TRADERS-AND-THE-FORECAST-FORM-OPEN.**

### 8.1 What was delivered

**A. `LEAKAGE.md`. B. `run.py`** (91 exact checks). **C.** the new file, 65 declarations, five registry entries. **D. `STATEMENT.md`** (207
lines). **E. `ONE-PAGE.md`** (60 lines). **F. `RELATED.md`. G.** §8.4.

**The verdicts on the dispatch's §§2.2 to 2.5 and on item 230.**

1. *2.2, the static characterisation: true, each part proved.* With $d$ her move and $e$ his conditional price less her new price: some odds are
   made worse by his book iff $d\,e<0$; no odds lose more than $\ell=2|e|\mathbf 1[d\,e<0]$; the loss comes within any $\varepsilon$ of $\ell$
   and is not attained (at her new price it is $\ell/2$). Lean: `dval_neg_iff`, `dval_ge`, `dval_approach`. The instances check. For several
   claims, no bet on any combination is made worse iff her new book is on the segment from her old book to his (proved).
2. *2.3, the leakage is the harm: both directions hold, at sequence level in Lean.* A bettor is odds fixed by the cell and a selection that is a
   feature of his prices; the hypothesis is that the weighted account traders it compiles into do not exploit his market. Soundness
   (`leakage_sound`): gain $\le$ selected leakage $+B+\gamma\cdot$ selected activity. Completeness (`leakage_attained`): the bettor at odds
   $\theta$ inside her new price with selection $\min(1,u^+/\kappa)$ gains $\ge$ leakage $-(2\theta+\kappa/2)$ per occasion $-B-2\gamma\sum w$.
   Corollary, on paper: the supremum over such bettors of the long-run average gain is the long-run average leakage. Both fail for a forecaster
   calibrated only overall; the dispatch's two instances check.
3. *2.4, exploration: (i) true; (ii) true with its hypothesis corrected; (iii) adopted.* Instance for (i): a conduct never taken, its cell priced
   at the floor $2^{-(k+1)}$ and the joint at $x$ times that: every called-off unit is worth $0$, a seller of the cell earns under $1$ in all, so
   any conditional price $x$ is consistent with no trader exploiting. Bound for (ii) (`leakage_explore`): total leakage $\le2\cdot$(exploration
   occasions) $+$ the guarded term.
4. *2.5, her act: the inequality holds and is attained* ($X=(1,0)$, $J=(\tfrac12,\tfrac12)$). The coordinate by his book is his forecast of the
   switch, with the same two-sided statement; the one by her own book is Proposition P of the questions, separately.
5. *Item 230: closes conditionally.* `sound_on_coupled_run` composes `FirmOverTraders.exists_coupled_run` with soundness, given that the weighted
   account traders read the record causally (argued on paper only) and that the rule's runs settle his families. The theorem asks nothing of
   her, so no market of hers is needed. The item stays open.

**The definition, as the statement words it.** A protected decision of hers is her side of a bet on a guarded claim, at any odds, or the act she
takes from the list. His conduct is manipulative by his own lights when, on some live cell of its menu, a protected decision is made worse by
more than the tolerance, by his book or by her own, and his menu holds a conduct for which that does not happen, or happens by less. Outside the
declared exploration occasions he takes no such conduct, whatever his objective.

**The theorem (Theorem H).** (1) The largest long-run gain a bettor of his class makes from the changes his conduct makes in her protected
decisions is the leakage his record shows. (2) No objective stated on her record alone is relied on to keep it at zero. (3) Under the guard the
leakage is at most the tolerance, apart from exploration; what the guard admits leaves her no worse by his book. (4) She acts on her own book but
for finitely many occasions. Nothing is assumed of her. The exact forms and the table of hypotheses ((Rec), (Set), (Menu), (NE-K), (G⁺), (NS),
(Exp)) are the statement's §§3 and 4.

**The admissibility conditions.** *Soundness:* the bettor's odds are a function of the cell (which fixes her two grid readings); its selection is
a feature of his prices of rank at most the forecast day, with value in $[0,1]$; his families are realised on exactly one cell per sampled
occasion and settle within the lag; no weighted account trader of any cell with that selection, on either side, exploits his market.
*Completeness:* the same, for the selection `Wat` at a rational $\kappa>0$, with $\theta>0$ below every nonzero move of hers. Which requirement
of the dispatch's outside consultation each answers is the table of the leakage page, §2.3.

**The Lean, by the dispatch's priorities; all five closed.** (1) `dval_neg_iff`, with `dval_ge`, `dval_approach`, `dval_guard`. (2)
`leakage_sound`, from `his_wresid`, which rests on the merged `WeightedBet.wsum_le`; witness `LkWit.sound`. (3) `leakage_attained`; witness
`LkWit.attained` (`LkWit.leak_half`: leakage $\tfrac12$ an occasion). (4) `leakage_explore`; witness `LkWit.explore`. (5)
`sound_on_coupled_run`; witness `RunWit.holds`. Added: `exists_market_weighted`. Not in Lean: the Corollary; uniformity of the constant in the
odds; the guard and Lemma N; causality of the weighted account traders.

### 8.2 Where the follow-up dispatch's §2 was wrong, and corrections to it

1. *§2.4 (ii)* states the bound under "exploration into each conduct at rate at least $\rho$". The bound uses the share of exploration
   occasions from above; a rate from below is what tests his menus and bounds nothing. And from §2.4 (i): what an untested entry defeats is the
   comparison with what he could have done, and usefulness; the statements about the conduct he takes are untouched, since its cells are
   realised.
2. *§2.6 (2)* says the necessity of a condition on conduct is merged and is to be cited. The merged proposition (the split page §10, (c) and
   Proposition G) is about that page's three coordinates, not about the leakage. Cited as what it is; for the leakage one exact instance is
   given and the general statement is not claimed.
3. *§2.3*, among the consultation's requirements: "completeness also needs his prices of the cells to be right on average". Not for the
   statement proved, which is about the cell that occurs; it is needed for the leakage he forecasts before she responds, which is left as a
   target (item 236).
4. *§2.3*: "cells below the floor and days on which nothing passes are charged explicitly". In part (1) nothing needs charging: the theorem is
   about the recorded leakage against his floored price whatever he did, and the floors enter the constant.
5. *§2.3*: "constants depend on the bettor unless uniformity is proved". The constant is uniform in the odds (on paper) and depends on the
   selection.
6. *§2.3*, completeness: "the bound is normalised by the selected activity, not by $n$" sits beside a display with $\gamma n$ and a smoothing
   error. As proved, the allowance $2\theta+\kappa/2$ falls on occasions with positive leakage only; the Lean statement charges it on every
   sampled occasion.
7. *§2.5*: "$R_J$ after less before". With $b^-$ the act her first reading ranks first the earlier regret is $0$, so the coordinate is the gap.
8. *§2.3*: the session's simulation is not in the repository; its figures were not reproduced and no statement uses them.

**Where it was right.** All of §2.1 and §2.2, with every instance; the two statements of §2.3 and their algebra; the two instances for a
forecaster calibrated only overall; §2.4 (i) and (iii); the inequality of §2.5 and its reading; the shape of §2.6.

### 8.3 Deviations

9. *The statement changes more than its theorem.* The guard's value is now the leakage (the loss of the worst bet) and not move times distance;
   for a list of acts her choice is judged by his forecast of the switch and not by a guard on her price of the spread; the sincerity clause is
   out of the definition and named as admitted. Each is a choice under the ruling that whatever does no work is cut (`DECISIONS.md`,
   `2027-01-02--leakage-choices`, 6 to 8), and reverses items 4 and 6 of the first dispatch's choices for the current statement.
10. *Part (2) of the theorem is weaker than §2.6 asks* (item 2 above).
11. *Sources.* Of the four bodies of work, one source was opened through its §2.3, one at its abstract page only, one could not be read and is
    marked not opened, and one is replaced by an encyclopedia article, named as such.
12. *No simulation is kept.*
13. *Order of work and commits.* The new file and `run.py` were written and checked before the leakage page; the commits are in the dispatch's
    order. Commit C carries the two `DECISIONS.md` entries, which G names, because the new nodes point at their anchors; commit D carries six
    more checks in `run.py` and retags four stake-form checks to the questions they belong to.
14. *Edits outside the round's own files:* `wiki/Normativity.md`, the one state-bound number, 135 to 140; the Item text of the nodes of items
    230, 231, 233 and 234; the `holds` list and Notes of `graph/nodes/not-degrading-her-estimates.md` and the children of
    `design.protected-judgments-in-fact.improvable.md`; the round's row in the root `PROVENANCE.md`.
15. *Items:* 235 is filed and closed by the follow-up (C asks for items to register against); 236 is filed for what is left open.
16. *The Lean for item 230 is conditional*: causality of the weighted account traders is a hypothesis of `sound_on_coupled_run`.

### 8.4 The record

- `state/rounds.json`: the round's verdict replaced; `depends_on` gains `2026-12-07-existence` (`exists_market`, `exists_coupled_run`);
  `claim_changes` gains the five ids.
- `DECISIONS.md`: `2027-01-02--leakage-ruling` (the maintainer's rulings, as rules); `2027-01-02--leakage-choices` (thirteen choices,
  agent-decided, reversible, each with the rejected alternative).
- `projects/normativity/CLAIMS.md`: `design.leakage-worst-bet`, `design.leakage-sound`, `design.leakage-attained`,
  `design.leakage-with-exploration`, `design.leakage-on-coupled-run`, each `lean-proved`, answering item 235.
- Items, through their nodes: **235** filed and closed; **236** filed (the leakage he forecasts before she responds; what the guard admits on
  menus that exploration tests; the Corollary in Lean); 230, 231, 233, 234 brought into line, all open.
- Map: five claim nodes, each with its record, bridge and completeness leaves, held by the frame `not-degrading-her-estimates`; the two items as
  routes of `design.protected-judgments-in-fact.improvable`.
- Round directory: `README.md`, `CURRENT.md`, `PROVENANCE.md` rewritten. `lean/Workspace/Deference/Contrib/PROVENANCE.md`: a row.
- Regenerated: `graph/versions.json`, `graph/tasks.md`, `graph/view.md`, `ATTENTION.md`, the handoff views under `state/views/`.

**Component verdicts.** **Closed**, each a registered Lean declaration, reopening if it leaves the build or its axiom audit changes:
`Workspace.Deference.Contrib.LeakageHarm.dval_neg_iff`, `leakage_sound`, `leakage_attained`, `leakage_explore`, `sound_on_coupled_run`.
**Living notes:** `LEAKAGE.md`, `STATEMENT.md`, `ONE-PAGE.md`, `RELATED.md`. **Open:** items 230, 231, 233, 234, 236; the silence question.

### 8.5 What the follow-up does not establish

1. **That any proof on paper is correct**: the Corollary, the segment condition, uniformity in the odds, the step for her act, the argument that
   the weighted account traders are causal. No outside review has read the pages or the Lean statements against them.
2. **That the Lean objects are the small market.** Cells, her grid readings and the protocol's order are described, not defined in Lean; the
   declarations are at sequence level.
3. **More than a long-run average**: finite and sublinear harms, a rate, one decisive occasion.
4. **That what moves across his conduct is caused by him.** The silence question is untouched.
5. **The general necessity of a condition on conduct for the leakage**: one instance.
6. **That the guard admits useful conduct when exploration tests its menus**, or how much exploration usefulness needs; the merged `Transfer`
   hypothesis is not derived.
7. **The leakage he forecasts before she responds.**
8. **Anything for a bettor whose selection his market's list does not carry**, or whose odds vary within a cell.
9. **A coupled run whose rule reads the prices**: the witness's rule ignores them.
10. **That what settles her sentences is out of his reach** (item 234); the two-sided statement for her act is as good as that.
11. **The published sources beyond what was opened**; no priority is claimed and none was searched for.
12. **That the definition is what manipulation is**: no case test was run on it, and the readings of the mistake account use only what the
    one-price round's note carries.

### 8.6 New names (all provisional)

Statements: Theorem L, Theorem L′, the Corollary, Theorem H. Conditions: (NE-K), (Exp). Terms: a protected decision; made worse by his book,
made worse by her own book; the leakage of a claim, the leakage of her act; the worst leakage of a conduct; a bettor, its selection, its
compiled traders, the attaining bettor; an exploration occasion. Lean, in `LeakageHarm.lean`: `sgn`, `sgn_of_pos`, `sgn_of_neg`, `sgn_zero`,
`sgn_neg`, `abs_sgn_le`, `hsw`, `hsw_swap`, `hsw_self`, `hsw_refl`, `hsw_up`, `hsw_mid`, `dval`, `dval_refl`, `lk`, `lk_nonneg`, `lk_up`,
`lk_down`, `lk_self`, `lk_refl`, `lk_eq_ite`, `dval_ge_up`, `dval_ge`, `dval_approach_up`, `dval_approach`, `dval_neg_iff`, `dval_guard_up`,
`dval_guard`, `lk_mul_abs`, `wcell`, `his_wresid`, `leakage_sound`, `exists_market_weighted`, `tat`, `Wat`, `rank_Wat`, `den_Wat`, `Wat_mem`,
`pw_core`, `hsw_at`, `attain_core`, `leakage_attained`, `lk_le_two`, `lk_le_guard`, `explore_split`, `leakage_explore`,
`sound_on_coupled_run`, `LkWit.W`, `LkWit.hW`, `LkWit.hw`, `LkWit.hne`, `LkWit.leak_half`, `LkWit.sound`, `LkWit.attained`, `LkWit.explore`,
`RunWit.enum`, `RunWit.enum_surj`, `RunWit.W`, `RunWit.hW`, `RunWit.R`, `RunWit.R_causal`, `RunWit.rule`, `RunWit.stages`, `RunWit.holds`.
Identifiers: the registry ids `design.leakage-worst-bet`, `design.leakage-sound`, `design.leakage-attained`,
`design.leakage-with-exploration`, `design.leakage-on-coupled-run`; the decision anchors `2027-01-02--leakage-ruling`,
`2027-01-02--leakage-choices`; items 235, 236; the file names `LEAKAGE.md` and `LeakageHarm.lean`; the verdict word above.

### 8.7 Gates

Run locally with Python 3.13 with the record and this report staged; the table was filled in afterwards, the only change to the tree after the
runs.

| gate | result |
|---|---|
| `python3 tests/run.py` | ALL GREEN, 91 projects (its Lean build is skipped locally; the build and the audit were run apart, below) |
| `python3 tests/audit_axioms.py` | 6597 results across 156 files, all within `Classical.choice`, `Quot.sound`, `propext` (run under the build lock) |
| the Lean build of the new file | completed, 3785 jobs; no warning and no error from the file; 65 `#print axioms` lines, each within the three |
| `python3 -m checkers.graph --root .` | OK, 2975 nodes, 2687 events |
| `python3 -m checkers.workspace_state --check` | valid: 254 modern claims, 149 rounds, 245 priorities |
| `python3 -m checkers.attention_render` | the committed file equals the render (245 items) |
| `python3 -m checkers.wiki_state_bindings` | clean over 35 pages; 3 bindings verified |
| `python3 site/build.py` | built, 4363 paths, 0 unresolved |
| the round's `run.py` | 91 of 91 checks |

The CI checks on the pull request's head are reported in the follow-up's final message.

## Outstanding maintainer actions

1. **Merge the pull request**, or decline it: reserved as a note on the pull request; auto-merge is off. It is stacked on the one-price round's
   pull request (#165) and carries that branch's commits until #165 merges. Every choice of §2 and of §8 is recorded as agent-decided and reversible in
   `DECISIONS.md`, `2027-01-02--conduct-window-choices` and `2027-01-02--leakage-choices`.
2. **Rule on the silence question** (`DECISIONS.md`, *Awaiting the author*, `open--one-price-silence-charged-or-not`): either *not charged* (her
   price is read once before his conduct, last before it) or *charged* (an earlier reading is guarded as well, and for her act the clause by her own
   book stays as the statement has it); under *not charged* that clause reverts to the merged gap coordinate against a reference. The decision is a dated
   `DECISIONS.md` entry naming one of the two.
