# REPORT — One price across books: mistakes as exploitability, and a transfer theorem in a small market

Dispatch: `PROMPT.md` in this directory, verbatim. Round directory:
`projects/normativity/legitimacy/rounds/2027-01-02-one-price-across-books/`. "The statement" is its
`STATEMENT.md`; "the file" is `lean/Workspace/Deference/Contrib/OnePriceAcrossBooks.lean`.

| | |
|---|---|
| prompt author | Claude Fable 5.2 (Anthropic), in a session with the maintainer; `PROMPT.md` verbatim |
| executor | Claude Fable 5.2 (Anthropic); no subagent; no outside model contacted |
| dates | dispatched 2027-01-02; executed 2027-01-02 |

**Verdict: ONE-PRICE-ACROSS-BOOKS-A-TRANSFER-BOUND-IN-LEAN-AT-SEQUENCE-LEVEL-FOR-ANY-PRINCIPAL-WITH-HER-RESIDUAL-A-RECORDED-STATISTIC-THE-GUARD-THE-SURPRISES-AND-MEMBERSHIP-ON-PAPER-NO-PAIR-OF-MARKETS-ON-ONE-RECORD.**

## 1. What was delivered

**A. `STATEMENT.md`** (216 lines). **B. `PROOFS.md`**. **C. `run.py`** (38 exact checks; `tests/run.py`
hands over to it). **D.** the file, 56 declarations, all five parts. **E. `RELATED.md`**. **F.** §3.

**Theorem T.** On each occasion her price is read, he quotes for each of his conducts and each cell
of her two grid readings his conditional forecast, his conduct is taken, her price is read again.
With $a_k$ her recorded update over $\delta$ cut to $[-1,1]$ and $w_k=|a_k|$: the disagreement
$D_n=\sum w_k|X_k-\hat Q_k|$, her residual $H_n=\sum a_k(y_k-\hat Q_k)$, his residual
$A_n=\sum a_k(y_k-X_k)$ and the leakage $L_n=\sum(-a_k(X_k-\hat Q_k))_+$ satisfy $D_n=H_n-A_n+2L_n$
for any record, and any stakes with $|s_k|\le Mw_k$ earn at her readings what they earn at his
prices up to $MD_n$.
*(i) Any principal.* If no called-off test trader of his family for a cell and a conduct exploits
his market, for every $\gamma>0$ there is $C$ with $D_n\le H_n+C+\gamma W_n+2L_n$ for all $n$; under
the guard, and with no buyer of a cheap cell exploiting his market,
$L_n\le\delta^{-1}\sum_{k<n}\tau_k+N^0$ with $N^0$ finite. $H_n$ is a statistic of the record.
*(ii) A principal whose market the witness traders do not exploit.* If moreover no weighted account
trader of her after-price family, with the weight of an upward or of a downward move, exploits her
market on either side, then for $\gamma\le1$: $D_n\le C+2\gamma W_n+2L_n+\tfrac3{G\delta}n$.
Who supplies each hypothesis is the table of the statement's §4.

**The Lean, by the dispatch's five parts.** (1) `core_identity`, `transfer_le`. (2) `assembled`,
`assembled_recorded`, `transfer_subLin`. (3) `her_resid`, with `Wp`, `Wm`, `rank_Wp`, `rank_Wm`,
`den_Wp`, `den_Wm`, `Wp_mem`, `Wm_mem`. (4) `his_resid`. (5) `Wit1.holds`, with `Wit1.aex_one`,
`Wit1.aex_zero`. The two forms of the theorem are `one_price_any_principal` and `one_price`; the
second is registered. Also: `exists_her_market`, `exists_her_side` (a market for her, on any record
on which her family settles, that none of the witness traders exploits); `leak_stake_le` (the
guard's consequence for one occasion). On paper: the guard as a condition on his menu; Lemma N; the
bound of the mismatch by the grid; membership (Proposition M).

**The three clauses.** (1) His conduct is mistake-inducing at a cell where, by his conditional
forecast, her price has moved past his or away from it; the guard refuses conduct for which that
forecast exceeds the tolerance on a cell he prices at least at the floor. (2) A price he states is
his market's price. (3) His conduct does not widen the gap by her own values, guarded as the merged
gap coordinate against his exploration into the reference.

## 2. Deviations from the dispatch, and corrections to it

**The dispatch's reading of the merged Lean (its §2.4), against the files.**

1. *Right:* the hypothesis is `WNoExploit` with `T.Hyp`; the family is countable; `eForecast` has
   rank at most the forecast day and the two weights are features with values in $[0,1]$; the bound
   holds for any history with no hypothesis that the mass diverges; the factor two in the identity;
   the transfer bound; $2L_n\le(2/\delta)\sum\tau_k$ at guarded occasions.
2. *Wrong:* `subLin_down` has the hypothesis that the mesh tends to infinity, and both lemmas are
   stated for a quantity read through thresholds (`Reads`). A yes-or-no claim read by one threshold
   does not meet the mesh hypothesis. The file takes the bound from `WeightedBet.wsum_le` and
   `SubLin.of_eps` with the settled quantity `T.Ym`, which needs neither.
3. *Wrong:* `menu_unbiased` and `Bet.unbiased` do not give $|A_n|\le B'_\gamma+\gamma\sum w_k$. Each
   concludes that a sample average has limit superior at most zero, under the hypothesis that the
   sample's count diverges, with no weight. The bound comes from `TBet.Hyp.sum_le` on each cell,
   scaled by the cell's stake and summed.
4. *Wrong in where it sits:* the mismatch between her exact prices and their readings is not in his
   residual. With the stake read from the grid his side is exact; the mismatch is on her side, in
   form (ii) only, and its constant is $3$ for $\delta\le1$, $\gamma\le1$.
5. *Incomplete:* the assembled bound needs a term for the occasions whose cell the guard did not
   cover ($2N^0$, finite under one more hypothesis on his market).
6. *To be read with care:* `TBet.forecast` is a floored, capped conditional price; in form (ii)
   "her price" is that number.

**Other corrections to the dispatch.**

7. §2.3: "her loss falls by $\tfrac18$" in the exclusive-or instance is half the fall of her squared
   loss, which is $\tfrac14=\mathbb E[d^2]$; the statement gives $\tfrac14$.
8. §2.2: "for each cell he gives positive price" is made "priced at least at the floor", the floor
   being the one his conditional forecast already has.
9. §2.1: his forecast "given his conduct" needs a menu entry per conduct for the guard to be
   evaluated on conduct not taken; the statement's menu has one.
10. §3 A 2 asks for readings "from the merged `RELATED.md` files; add none you have not verified".
    Those notes did not verify the section numbers either: they carry them from their dispatches.
    The statement uses only sections they carry and says so.
11. The header says no file of another round is edited, and F asks that existing items be brought
    into line. Edited: the Item text and work pointers of `graph/nodes/item-221.md` and
    `item-224.md`; the `holds` list and Notes of `graph/nodes/not-degrading-her-estimates.md` and
    the children of `design.protected-judgments-in-fact.improvable.md`, to attach the new nodes;
    `wiki/Normativity.md`, the one state-bound number, 131 to 132. No file under another round's
    directory.

**Deviations.**

12. The file was written and built before A, so that the statement cites only what the kernel
    accepts; the commits are in the dispatch's order. Commit B also amends the statement (the menu
    per conduct; two section references).
13. D 3 and D 4 name the lemmas to derive the residual bounds from; the file derives them from the
    wealth bounds beneath those lemmas (items 2 and 3).
14. Item numbers: F refers to the earlier dispatch's §3 E, under which numbers follow the last item
    on `main` (224). An open pull request on this line uses 225 to 228 and orders 240 to 243; this
    round files 229 to 231 with orders 244 to 246.
15. Item 229 is filed and closed by this round: D asks for an item to register against.
16. The registered theorem's witness has one cell and his price equal to hers: it inhabits the
    hypothesis package and its disagreement is zero.
17. Two of the four literatures of E are described with labels marked unverified, as the dispatch
    allows; no outside text was opened.

## 3. The record

- `state/rounds.json`: a record; `depends_on`: `2026-12-05-two-inductor-representation`
  (`CalledOffLearner.lean`, `WeightedBet.lean`, the existence note's Proposition 4),
  `2026-12-07-existence` (`FirmOverTraders.lean`, the membership note), `2026-12-25-nonmanipulation-statement`
  (the grid reading, the marked blank as the fallback baseline), `2026-12-30-advised-judgment-and-act`
  (the gap coordinate). Cited and not taken as hypotheses: `2026-12-07-composition`.
- `DECISIONS.md`: `2027-01-02--one-price-ruling` (the maintainer's rulings), `2027-01-02--one-price-design`
  (adopted items a to c), `2027-01-02--one-price-choices` (the executor's eleven choices, agent-decided,
  reversible).
- `projects/normativity/CLAIMS.md`: `design.one-price-transfer-bound`, `lean-proved`, answering item 229.
- Items, through their nodes: **229** filed and closed; **230** (his market and hers on one record, the
  witness traders as causal families and the guard in Lean) and **231** (a conduct that passes the guard,
  and totals) filed; 221 and 224 brought into line (Item text and work pointers; Statements unchanged).
- Map: the claim's node with its record, bridge and completeness leaves, held by the frame
  `not-degrading-her-estimates`; the three items as routes of `design.protected-judgments-in-fact.improvable`.
  `graph/policy.yaml` unchanged; the executor's handle is present.
- Round directory: `README.md`, `CURRENT.md`, `PROVENANCE.md`. Root `PROVENANCE.md`: a row.
  `lean/Workspace/Deference/Contrib/PROVENANCE.md`: a row.
- Regenerated: `graph/versions.json`, `graph/tasks.md`, `graph/view.md`, `ATTENTION.md`, the handoff views
  under `state/views/`.

## 4. Component verdicts

**Closed:** Theorem T, form (ii), at sequence level: `Workspace.Deference.Contrib.OnePriceAcrossBooks.one_price`,
registered `lean-proved`; it reopens if the declaration leaves the build or its axiom audit changes.
**Living notes:** `STATEMENT.md`, `PROOFS.md`, `RELATED.md`. **Open:** items 230, 231; 221 and 224.

## 5. What this round does not establish

1. **That any proof on paper here is correct.** No outside review has read the statement, the proofs
   or the Lean statements against the statement.
2. **That the Lean objects are the small market.** The matching (`PROOFS.md` §§3, 4) is a reading: the
   families, their forecast days, the cells as record atoms and the guard are described, not defined
   in Lean.
3. **Theorem T for two constructed markets.** Each market exists separately for a given record; the
   record here depends on both, and the paired construction is not done (item 230).
4. **Anything for a principal who is not a market beyond the identity.** In form (i) her residual is
   on the right-hand side; nothing says it is small.
5. **That her book is unexploitable by his class**, that she inherits it, or what prices he can move
   her to. The conclusion is a long-run bound per unit of exposure on the occasions he moves her.
6. **That some conduct passes the guard on every day**, or any duty to tell her what he knows
   (item 231).
7. **A single occasion, a total, a rate.** Every constant is unknown and grows with the number of
   cells and conducts.
8. **Lemma N and Proposition M in Lean.** Lemma N is proved against the library's definition of
   exploitation as the executor read it; Proposition M rests on two merged propositions as stated.
9. **The readings of the mistake account.** The book was opened by no round.
10. **That the three clauses are what manipulation is**, or that the definition misses no case: the
    partial lie is caught by clause 2 only, the split page's judgment in a decision and its residue
    by no clause here, and no case test was run.
11. **That the witness is informative**: it has one cell and no disagreement.

## 6. New names (all provisional)

Statements: Proposition C (the deterministic core); Theorem T (transfer), forms (i) and (ii); Lemma N
(surprises); Proposition St (one price where she moved); Proposition M (membership). Conditions:
(Time), (Menu), (NE-A), (G), (NS), (NE-P). Terms: the small market; a book; the before-price, the
after-price, a reading, a cell, a live cell, a surprise; the update, the stake, the exposure, the
disagreement, her residual, his residual, the leakage, the mismatch; mistake-inducing conduct; the
guard (of clause 1); sincerity (of stated prices); pressing; the cheap-cell buyer; the witness
traders. Lean, in `OnePriceAcrossBooks.lean`: `leak`, `leak_nonneg`, `leak_neg`, `abs_mul_abs_eq`,
`core_identity`, `transfer_le`, `pw`, `stake`, `pw_nonneg`, `pw_le_one`, `pw_of_nonpos`, `pw_le`,
`stake_abs`, `abs_stake_le_one`, `leak_scale`, `leak_stake_le`, `stake_of_ge`, `stake_zero`,
`subLin_mass_mono`, `subLin_scale`, `subLin_const_mul`, `subLin_sum`, `assembled`,
`assembled_recorded`, `transfer_subLin`, `Wp`, `Wm`, `rank_Wp`, `rank_Wm`, `den_Wp`, `den_Wm`,
`Wp_mem`, `Wm_mem`, `aex`, `aex_eq`, `abs_aex`, `abs_aex_le_one`, `wside`, `her_resid`, `cell_side`,
`cell_pm`, `sum_cells`, `his_resid`, `one_price_any_principal`, `mis`, `one_price`, `hyp_of_market`,
`exists_her_market`, `exists_her_side`, `Wit1.T`, `Wit1.Tb`, `Wit1.hd`, `Wit1.hT`, `Wit1.aex_one`,
`Wit1.aex_zero`, `Wit1.holds`. Identifiers: the registry id `design.one-price-transfer-bound`; the
three decision anchors of §3; items 229, 230, 231; the verdict word above.

## 7. Gates

Run locally with Python 3.13 with the record and this report staged; the table was filled in
afterwards, the only change to the tree after the runs.

| gate | result |
|---|---|
| `python3 tests/run.py` | ALL GREEN, 90 projects (its Lean build is skipped locally; the build and the audit were run apart, below) |
| `python3 tests/audit_axioms.py` | 6502 results across 154 files, all within `Classical.choice`, `Quot.sound`, `propext` (run under the build lock) |
| the Lean build of the file | completed, 3783 jobs; no warning and no error from the file; 56 `#print axioms` lines, each the three |
| `python3 -m checkers.graph --root .` | OK, 2938 nodes, 2687 events |
| `python3 -m checkers.workspace_state --check` | valid: 246 modern claims, 148 rounds, 240 priorities |
| `python3 -m checkers.attention_render` | the committed file equals the render (240 items) |
| `python3 -m checkers.wiki_state_bindings` | clean over 35 pages; 3 bindings verified |
| `python3 site/build.py` | built, 4307 paths, 0 unresolved |
| the round's `run.py` | 38 of 38 checks |

The CI checks on the pull request's head are reported in the round's final message.

## Outstanding maintainer actions

1. **Merge the pull request**, or decline it: reserved as a note on the pull request; auto-merge is
   off. Nothing else is reserved: every choice of §2 is recorded as agent-decided and reversible in
   `DECISIONS.md`, `2027-01-02--one-price-choices`.
