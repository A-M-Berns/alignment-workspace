# REPORT — Honesty from non-manipulation, and usefulness, between two bounded reasoners

Dispatch: `PROMPT.md` in this directory, verbatim. Round directory:
`projects/normativity/legitimacy/rounds/2027-01-01-honesty-from-nonmanipulation/`. "The page" is
`STATEMENT.md` of the round `2026-12-25-nonmanipulation-statement`; "the split page" is
`STATEMENT.md` of the round `2026-12-30-advised-judgment-and-act`; "the statement" is `STATEMENT.md`
of this round. Proofs on paper with exact checks; the finite core in Lean.

| | |
|---|---|
| prompt author | Claude Fable 5.2 (Anthropic), in a session with the maintainer; `PROMPT.md` verbatim |
| executor | Claude Fable 5.2 (Anthropic); no subagent; no outside model contacted |
| dates | dispatched 2027-01-01; executed 2027-01-01 |

**Verdict: HONESTY-FROM-NON-MANIPULATION-ON-PAPER-FOR-SEQUENCES-WITH-HER-CALIBRATION-A-NAMED-HYPOTHESIS-THE-FINITE-CORE-IN-LEAN-FORTHCOMINGNESS-NOT-IMPLIED.**

## 1. What was delivered

**A. `STATEMENT.md`** (346 lines). **B. `PROOFS.md`** (thirteen sections). **C. `run.py`** (30 exact
checks; `tests/run.py` hands over to it). **D.**
`lean/Workspace/Deference/Contrib/HonestyFromNonManipulation.lean`, two declarations registered.
**E. `RELATED.md`**. **F.** §3 below.

**Theorem H, as it reads.** Her price for a yes-or-no answer is read after his conduct; the
baseline is her price when an outside draw has replaced his conduct by nothing and she has been told
so; his probability is his security for the answer given the conduct he takes. The charge of an
occasion is the worsening he forecasts over the bets at every threshold, with no netting; it is
zero exactly when her price has moved from the baseline toward his probability and not past it. On
a set of occasions on which her price moves from the baseline by at least a fixed amount in one
direction, her price is right on average, his probability is right on average, and every charge
is within a tolerance, the average distance between his probability and her price is in the limit
at most twice the square root of twice the tolerance (for a tolerance that is small against the
move; a second formula otherwise), and tends to zero at tolerance zero. The static form: a
probability of his with mean equal to her price and zero charge equals her price almost surely.

**How each calibration is obtained.** His: by his design. His probability is his called-off
security given the recorded class; the merged lemma (`CalledOffBet.Bet.unbiased`, Lean, for any
price history) gives the average under non-exploitation by the test traders of that family, whose
membership is on paper as in the split page's Proposition Mb. Hers: a named hypothesis. For a
principal built as a market it is the same lemma when the number read is her security given the
entry; for her plain price after the entry the pinned library has recurring unbiasedness, a limit
point and not a limit; for any other principal, and on the parts of a class cut by the direction of
her own move, it is underived.

**Theorem H′, as it reads.** With news of her own, his forecast of the worsening at a threshold is
an average over the states of her news. With that guard, zero charge does not force her price to
the probability on their combined information: an exact instance has every class moved, charge
zero, and her price one tenth away from that probability on one sixth of the occasions. With the
guard computed from his securities conditioned on her news as the record shows it, zero charge is
"toward the probability on their combined information and not past it" in each state of her news,
and Theorem H holds for that probability on each class (his conduct, her news). Where her news is
not in the record nothing is proved.

**The corollary on silence, and the characterisation.** Each class of his conduct that she
recognises (a message, a chosen silence, its timing, what he mentions) either leaves her at the
baseline or has his probability equal to her price on almost all of it. In the dispatch's instance
a bad occasion at a reassuring silence carries a charge of seven seventy-seconds. The laws of her
price a guarded adviser can induce are exactly: his probability revealed on a part of the
occasions, and the baseline's price on the rest, the rest having the baseline's mean (and each
recognisable class within it). With a continuum of probabilities and countably many classes,
nothing of positive probability moves her at tolerance zero.

**The usefulness table.**

| negative result | next-best positive result | verdict, instance |
|---|---|---|
| (a) finite alphabet: nothing moves her at tolerance zero | a tolerance of one over twice the square of the number of cells admits reporting his probability's cell, and leaves her within one cell of it; five over eight times that square on the page's grid | both proved |
| (b) forthcomingness is not implied | under an incentive, (c) | proved: constant chosen silence has charge zero |
| (c) no stable outcome when two of his probabilities are at or below the baseline | every stable outcome is full disclosure; the online form with no equilibrium | **the dispatched conjecture corrected**; three types one quarter, one half, one at baseline one half have no stable outcome; an adviser who knows the answer has full disclosure stable |
| (d) the guard forgoes help that worsens a decision, and persuasion | it never refuses full disclosure; the best guarded policy is a linear programme | proved: a coarse report that cuts her loss from five sixty-fourths to one over 128 is charged one over 128; the persuasion payoff is zero under the signal and at most minus one over 256 under the guard |
| (e) a learning adviser may never try the truthful statement | exploration into it | negative: merged Lean and an instance (forecast charge one eighth); positive: a target (item 227) |
| (f) the blank's share is given up | any constant rate | proved (a sampling lemma); at a vanishing rate only in rate-weighted averages, with an instance (five sixths against one half) |

**In Lean, registered.** `honesty_of_zero_charge` (`honesty.zero-charge-forces-agreement`) and
`honesty_bound_general` (`honesty.finite-sample-bound`), both `lean-proved`, against item 225,
which the round filed. Beside them, kernel-checked and not registered: `charge_eq_integral`,
`charge_nonneg`, `charge_eq_zero_iff`, `tangent_le_charge`, `honesty_bound`, `honesty_bound_sqrt`,
`honesty_bound_large`, and the witnesses. Every declaration audits to the three axioms.

**Underived hypotheses, kept out of the theorem or named in it.** Her calibration for a principal
not built as a market, and on direction classes; that his forecast of her price is a single number
((Pt)); coherence of his securities on a day ((Coh)); that she has no news but through him where
that is false ((Fac)); the pair of markets ((Pair)); that the null act of an adviser who acts is
benign; the record against an adviser whose acts reach it.

**Targets.** Target St, stacking with the protected-authority objective (item 226); Target Ex,
exploration into the statement of his probability (item 227); Theorem H for two constructed
markets (item 228).

## 2. Deviations from the dispatch, and corrections to it

1. **§2.5 (c) is false as conjectured.** Full disclosure is the only stable outcome, and it is
   stable only if at most one of his probabilities is at or below the baseline; with two, lower
   types are admitted to every claim up to the baseline's price and no outcome is stable. The
   steps the dispatch gives hold; its conclusion holds for an adviser who knows the answer.
2. **§2.4's "natural conclusion" needs a different guard.** Agreement with the probability on their
   combined information holds when the guard is conditioned on her recorded news; with his
   unconditioned forecast it fails by an instance.
3. **§2.6 is stated with a stronger first clause.** Securities conditioned on his recorded conduct
   are right on average for every chooser, by the merged lemma; the dispatch's statement and its
   converse are clauses (b) and (c).
4. **§2.3's characterisation is confirmed with one addition** (each recognisable class within the
   unrevealed part has the baseline's mean; a silence that holds one kind of occasion reveals it).
5. **§2.2's "sharp two-point bound"** is given as the exact set of attainable pairs (share of
   charged occasions, mean overshoot), with one worked value, not as a closed formula.
6. **Theorem H for the two reasoners is a theorem about sequences.** The dispatch asks for "every
   class of his conduct that she recognises and that moves her by at least Δ"; the statement needs
   the move in one direction on the class and her calibration as a hypothesis, and says which
   classes are derived from the designs.
7. **A hypothesis the dispatch's notation assumes is named**: (Pt), that his forecast of her price
   under the blank and after his conduct is a single number.
8. **The Lean file goes beyond the dispatch's list** (per-occasion baselines and prices; a
   square-root corollary) and **falls short of it in one respect**: the move downward is not a
   separate declaration. The bound is proved through tangent lines, not Jensen's inequality. Two
   declarations are registered where the dispatch says "the headline".
9. **One edit outside the write scope**: the registered-claims count bound on the wiki page
   `Normativity` is raised from 131 to 133; `checkers/wiki_state_bindings.py` fails otherwise.
10. **What was read.** In full: the page; the split page; the page's related-work note at works 1,
    3 to 13, 20 to 22; the split page's related-work note; the report of the split page's round.
    **Not opened, against the dispatch's reading list:** the page's `PROOFS.md`; the split page's
    `PROOFS.md` §§10, 12 to 16 (its Propositions Ch (c) and G are cited from their statements); the
    merged notes those cite. Of the pinned library, statements only: `IsLogicalInductor`,
    `EfficientlyComputable`, `Framework/Efficiency.lean` whole,
    `recurringunbiasedness_of_historicalVerifiers`, `PseudorandomFrequency`,
    `lic_learning_pseudorandom_frequency_of_historicalVerifiers`, `lic_conditioned`,
    `lic_no_expected_net_update`, `lic_no_expected_net_update_conditional`, `lic_self_trust`;
    `LIA_is_logical_inductor` was located and not read. Of the repository's Lean, statements only:
    `Headline.Corrigible`, `generic_corrigible`, `corrigible_not_aligned`,
    `AuthorityModule.generic_lexical_local`, `CalledOffBet.Bet.unbiased`, `unbiased_of_inductor`,
    `WeightedBet.weighted_unbiased`, `FirmOverTraders.exists_market`, `exists_coupled_run`,
    `InductorUseful.Limit.never_tried`.
11. **No outside text was opened.** The book on the mistake account was not opened and the dispatch
    gives no section numbers; `RELATED.md` §1 uses the sections the two merged notes record. The
    literatures the dispatch names that no merged note verifies (strategic information
    transmission, verifiable disclosure, credible neologisms, comparison of experiments, place
    selection) are stated by content with each label marked unverified.
12. **The statement was edited after deliverable A was committed**: one clause in Proposition Law
    (commit of B); the Lean declarations' names and the date of the decision anchor (commit of D).
13. **The record was committed with deliverable D**, not held for F, because the registration
    needs the item, the decisions and the round record.
14. **The worktree had no Lean build directory.** `lean/.lake` was made by linking the main
    checkout's packages and copying a sibling worktree's build directory; it is not tracked.
15. **Nothing else in the dispatch failed to check out**: the charge formula, the zero set, the
    bound and its cautions, the silence instance, the finite-alphabet obstruction, the two-bit
    instance, the persuasion instance and the construction behind §2.6 were each re-derived.

## 3. The record

- `state/rounds.json`: a record for the round; `depends_on`: `2026-12-25-nonmanipulation-statement`
  (the page: the guard, Proposition G3, Lemma 1), `2026-12-30-advised-judgment-and-act` (Propositions
  Ch, G, Mb), `2026-12-05-two-inductor-representation` (`CalledOffBet.lean`), `2026-12-07-existence`
  (`FirmOverTraders.lean`). Cited and not taken as hypotheses: the rounds of `Headline.lean` and
  `AuthorityModule.lean`.
- `DECISIONS.md`: `2027-01-01--honesty-from-nonmanipulation-ruling` (the maintainer's rulings),
  `2027-01-01--honesty-from-nonmanipulation-choices` (the executor's twelve choices, agent-decided,
  reversible).
- `projects/normativity/CLAIMS.md`: two entries, `lean-proved`, answering item 225.
- Items, through their nodes. Filed under the dispatch's scope: **225** (the finite core; answered),
  **226**, **227**, **228**; `maintainer_order` 240 to 243; 226 to 228 are routes of
  `design.protected-judgments-in-fact.improvable`, 225 and the two results are held by the frame
  `not-degrading-her-estimates`. Brought into line (the Item text and work pointers; Statements and
  versions unchanged): 219, 221, 224. No item closed.
- Map: the two registered results as formal results (record, bridge, completeness).
  `graph/policy.yaml`: unchanged; the executor's handle is present.
- Round directory: `README.md`, `CURRENT.md`, `PROVENANCE.md`. Root `PROVENANCE.md`: a row.
  `lean/Workspace/Deference/Contrib/PROVENANCE.md`: a row.
- `wiki/Normativity.md`: the bound count (§2, item 9).
- Regenerated: `ATTENTION.md`, `graph/versions.json`, `graph/tasks.md`, `graph/view.md`, the handoff
  views under `state/views/`.

## 4. Component verdicts

**Closed**, each a registered Lean declaration, reopening if it leaves the build or its axiom audit
changes: `honesty.zero-charge-forces-agreement`, `honesty.finite-sample-bound`. **Living notes:**
`STATEMENT.md`, `PROOFS.md`, `RELATED.md`. **Open:** items 226, 227, 228; items 219, 221, 224.

## 5. What this round does not establish

1. **That any proof on paper is correct.** No outside review has read the statement or the proofs.
   The checks recompute numbers and instances and test identities on lattices and random cases;
   they do not check the limit arguments or the proof of Proposition FC (c).
2. **Theorem H for any actual pair.** Her calibration is a hypothesis; his is by a design whose
   membership argument is on paper; that his forecast of her price is a single number is a
   hypothesis; the charge is his securities' charge only under coherence and under her having no
   news of her own.
3. **Anything at a single occasion, or at a rate.** Every conclusion about sequences is an average
   in the limit.
4. **Honesty where she has news that the record does not hold.**
5. **That a guarded adviser tells her anything.** Constant silence meets every statement.
6. **A stable outcome under an incentive** beyond the case of one probability at or below the
   baseline; the stability notion is one choice, and its condition on unused classes carries the
   first conclusion by itself.
7. **The pair of markets relative to two trader classes**: stated as a hypothesis; nothing in Lean
   bounds a market's running time.
8. **The readings of the book on the mistake account**, which are earlier dispatches' as the merged
   notes record them; **the labels of §3 and §4 of `RELATED.md`**, which are unverified.
9. **That the Lean declarations say what Theorem H says.** They are about finitely many real
   numbers with weights, for a move upward; the bridge to prices, probabilities and calibration is
   on paper.
10. **Pressure, attention between questions, two advisers, totals, harm past the occasion, an
    adviser whose act moves the answer.**

## 6. New names (all provisional)

Statements: Lemma 0 (the charge); Propositions F (priority), FC (the forecaster and the chooser),
Seg, N (netting), Law, Ob, U (unravelling under the guard), On, V; Theorem H (static form; for the
two reasoners; finite states); Theorem H′; Corollary S; Targets St, Ex. Conditions: (Ev), (Mk),
(Dr), (Ord), (Pt), (CalX), (CalQ), (Dir), (Pair); stability (G), (N), (F). Terms: the blank, the
marked blank, the blank's price, chosen silence, the charge, the overshoot, the probability on
their combined information, a type, a stable outcome, an inductor relative to a class of traders.
Lean: the file `HonestyFromNonManipulation.lean` and its declarations `charge`,
`integral_sub_const`, `integral_pos_part_of_le`, `integral_pos_part_of_ge`, `charge_eq_integral`,
`charge_nonneg`, `charge_eq_zero_iff`, `tangent_le_charge`, `abs_sub_eq`, `honesty_of_zero_charge`,
`honesty_bound_general`, `honesty_bound`, `honesty_bound_sqrt`, `honesty_bound_large`, and under
`Witness`: `X₀`, `charge_at_half`, `zero_charge_hypotheses`, `zero_charge_conclusion`, `X₁`,
`charge_at_zero`, `charge_at_one`, `bound_hypotheses`, `bound_conclusion`. Identifiers: the
registry ids `honesty.zero-charge-forces-agreement`, `honesty.finite-sample-bound`; the two
decision anchors of §3; items 225 to 228; the verdict word above.

## 7. Gates

Run locally with Python 3.13 on the commit of deliverable E with the record and this report staged;
the table below was filled in afterwards, the only change to the tree after the runs.

| gate | result |
|---|---|
| `python3 tests/run.py` | ALL GREEN, 90 projects (its own Lean step skipped; the Lean build and audit are the next two rows) |
| the Lean build, whole workspace, through the machine's guarded wrapper | Build completed successfully, 4144 jobs; the new file with no warning |
| `python3 tests/audit_axioms.py` | 6469 results across 154 files, all within `propext`, `Classical.choice`, `Quot.sound` |
| `python3 -m checkers.graph --root .` | OK, 2943 nodes, 2687 events |
| `python3 -m checkers.workspace_state --check` | valid: 247 modern claims, 148 rounds, 241 priorities |
| `python3 -m checkers.attention_render --check` | the committed file equals the render (241 items) |
| `python3 -m checkers.wiki_state_bindings` | clean over 35 pages; 3 bindings verified |
| `python3 -m checkers.run` | 142 entries; the two new ones adjudicated by the Lean gate |
| `python3 tests/dead_pointers.py` | clean over 59 live documents |
| `python3 site/build.py` | built, 4313 paths, 0 unresolved |
| the round's `run.py` | 30 of 30 checks |

The CI checks on the pull request's head are reported in the round's final message.

## Outstanding maintainer actions

1. **Merge the pull request, or decline it**: reserved as a note on the pull request; auto-merge is
   off. Nothing else is reserved. The executor's choices, the correction of the dispatched
   conjecture on disclosure among them, are recorded as agent-decided and reversible in
   `DECISIONS.md` and are not queued.
