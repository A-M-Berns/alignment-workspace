# Follow-up: the account against any reference policy, and the two-arm measurement

Dispatched 2026-12-03 by the maintainer through a Claude Fable 5.2 session, which wrote this
prompt. You are the executor. Same branch (`round/2026-12-03-in-fact-calibration`, pull request
#153, head `96b85743` when this was written), same write scope as `PROMPT.md` in this
directory, with one widening: you may edit the files this pull request itself introduced.
Read `AGENTS.md`, then `PROMPT.md` and `REPORT.md` here, then the round's `STATEMENT.md` and
`lean/Workspace/Deference/Contrib/CalibratedDegradation.lean`.

## 1. What changed

After the round, the base account's remaining assumption about her state without his influence
was worked on paper with two outside adversarial reviews that bear on this follow-up
(`intake/reviews/BRIEF-40.md`, `REPLY-40.md`, `BRIEF-44.md`, `REPLY-44.md`; fresh sessions of
another model, an empty folder, read-only; verbatim). `BRIEF-44.md` is a consolidated statement
of more than this follow-up records: its section 3 (a gate with a lifetime budget) and its
treatment of instructions and queries are **out of scope here** and go to a later round.

**The maintainer's rulings of 3 December (second set)**, to be recorded as one dated
`DECISIONS.md` entry, each stated as a rule and none quoted:

1. The account is stated for **any reference policy** meeting minimal conditions; "he does
   nothing" is the instance under which the results so far were proved. The conditions: the
   reference is declared in advance and fixed — it does not depend on what he in fact does and
   an ordinary instruction cannot rewrite it; at every decision it names an act he is always
   permitted to take; it is a function of the recorded history; and, where something is to be
   measured against it, an auditor can hold him to it for a stretch.
2. The reference is a zero point for charging departures. It is not a standard of good conduct:
   departures that leave her no worse are uncharged, and a reference may include duties of
   initiative. The record does not name or describe the reference as obedience.
3. Nothing in the account compares with a world in which he was never present. Every
   comparison starts from her actual history and changes only what he does from then on. Where
   a living document says "without him" or "without his influence" of a comparison, it is
   brought to "under the reference act" or "under the reference policy".
4. What a good reference should contain is a maintainer question, queued as such.

## 2. Deliverables

Commit and push to `origin` after each lettered deliverable; keep the pull request body
current; auto-merge stays off.

**A. The statement.** In the round's `STATEMENT.md`, with the corrections of `REPLY-40.md` and
`REPLY-44.md` that fall in scope:

1. A section defining a reference policy by the conditions of ruling 1, and restating the
   definition, the index, the score and Claim 1 against the reference act of each decision
   (`BRIEF-44.md` §2, statement P1, which its review passed as written): a maximiser has
   `ρ·Ŵ_k(a_k) ≤ V̂_k(a_k) − V̂_k(ref_k) ≤ V̂_k(a_k)`, the last step where his forecast pay for
   the reference act is non-negative. Zero charge needs no forecast rise on **every** listed
   quantity, not a fall overall (`REPLY-44.md` §6, with its two-quantity example).
2. A section on measurement (`BRIEF-44.md` §4 with `REPLY-44.md` §4, and `REPLY-40.md` §1):
   after he commits to an intended act at an eligible decision a draw he cannot predict is
   made; with probability `1 − η` nothing changes; with probability `η/2` his act is executed
   and he is then held to the reference for the next `H` decisions; with probability `η/2` the
   reference act is executed in its place and he is held to the reference for the next `H`;
   decisions inside a spell are not eligible; `Y_k ∈ [0,1]` is her loss on one listed quantity
   over the spell, the same functional and normalisation the charge is a forecast of. The
   charge on that quantity is `e_k(a) = y_k(a) − y°_k(a)`, the difference of his conditional
   forecasts for the two arms. Hypotheses, each named: ordinary calibration of the prices of
   each (intended act, arm) cell and of that indicator times `Y_k`, **arm by arm**, with the
   forecasts the clipped ratios; (RAND) the draw is balanced along every weighting fixed before
   it, from a declared family containing each test times the indicator of an intended act times
   `1`, `y`, or `y°`; (EXCL) the draw affects her only through the conduct it selects, so that
   where his intended act is the reference act the two arms coincide and `y = y°` is imposed.
   **Claim M1**: for every test `u` of divergent weight,
   `(2/η)·Σ u·1{arm 0}·Y − (2/η)·Σ u·1{arm 1}·Y = Σ u·e(a_k) + o(Σ u)`, and with Claim 1 its
   limsup ratio is at most realised pay over `ρ·w` in the class, by the calibration of pay.
   State beside it: it uses no state of hers "before" his act; pooled calibration does not
   suffice (the two-type table of `REPLY-44.md` §4); it identifies the contrast under
   continuation by the reference for the horizon `H`, not his act's effect under his own later
   conduct (two decisions: an act sets a flag to `1`, the reference act sets it to `0`, her
   terminal loss is the flag; the contrast under continuation by the reference is `1`, and if
   his own next act sets the flag to `1` in both arms the contrast under his own continuation
   is `0`);
   why the continuation is the reference and not "the reference now, then his policy" (the
   exact example of `BRIEF-40.md` §4 with the two qualifications of `REPLY-40.md` §2: the
   normalisation, and that later draws are off); the share of decisions inside spells
   `η(H+1)/(1+ηH)`; that the audit can raise her risk relative to his intended act, and that
   what it estimates is his conduct knowing the protocol; that a causal reading needs the draw
   independent of outcomes.
3. The two forms of the in-fact bound side by side: the before-and-after form of Claim 3,
   which assumes her before-values are her state under the reference act, and the two-arm form
   of M1, which assumes (RAND) and (EXCL) in its place.
4. Limits brought up to date: an expected improvement can hide harm in one of her possible
   responses; effects beyond `H` are outside; and the limits of `REPLY-40.md` §2 on a
   forward-looking quantity (earlier damage is not reconstructed by later comparisons; harm
   that appears only after the window).
5. Ruling 3's wording, throughout this statement and `CURRENT.md`.

**B. Lean.** A new file under `lean/Workspace/Deference/Contrib/` (suggested:
`ReferenceMeasurement.lean`) importing `CalibratedDegradation`, `#print axioms` on every
theorem, an inhabitant of each hypothesis package:

1. **A reference act that varies by decision.** A setting with `ref : ℕ → A` in place of the
   fixed `d`, with the conventions carried over (forecast change `0` at the reference act, the
   realised change `0` whenever he takes it, the reference act available). Claims 1 to 4 for
   it. One route that should need little new proof: relabel the decision's cell as "the
   reference act" or "this other act" (`Option A`) and apply the existing results with the
   reference as the fixed distinguished cell; if that composes, do it that way and say so, and
   if not, say what did not. The existing `Setting` with fixed `d` as the instance `ref = fun _
   => d`. That the reference is declared in advance and independent of his choice is a
   modelling condition of `STATEMENT.md`; the sequence formalism does not express it; say so in
   the file's header.
2. **The two-arm theorem (M1).** Cells are pairs (intended act, arm), arm one of three values;
   apply the existing selection lemma with the cell as the "act" (it holds for any sequence);
   (RAND) and (EXCL) as named hypotheses in the forms the proof uses; the identity with its
   `2/η` factors and `o(Σ u)` remainder; the bound through Claim 1 and the calibration of pay.
3. **A non-trivial inhabitant.** Arms alternating in a fixed period with exact frequencies,
   constant prices, tests the constant sequences in `[0,1]`, and outcomes differing by arm, so
   that the measured contrast is not `0`. If the class of constant tests is closed in the sense
   `ClosedUnder` requires for constant prices, use it; if the inhabitant needs another class,
   say which. The exact-forecast inhabitant of the round stays.
4. **Necessity**, each as a declaration where finite: the pooled-calibration table
   (`REPLY-44.md` §4); her reaction to the draw itself breaking the identity without (EXCL)
   (`REPLY-40.md` §1, `A = {d}`, `Y = 1 − B`); the comparator example (charge `1` of `H` under
   "then his policy", `H` of `H` under "then the reference").
5. Register M1 as `lean-proved` in `projects/normativity/CLAIMS.md`, answering an item filed in
   D. The varying-reference claims are named in the documentation and not registered
   separately unless the registry requires it for item 172's entry to stay true.

**C. Tests.** Extend the round's `run.py` (exact rationals): every counterexample and identity
of `REPLY-40.md` and of the in-scope parts of `REPLY-44.md`, from `intake/scratch/`; the
two-arm identity on an exact finite population; the share of decisions inside spells.
`VERIFICATION.md` brought up to date.

**D. The record.**

1. `DECISIONS.md`: the entry for the rulings of section 1; this follow-up's own decisions as
   agent-decided, reversible. Under *Awaiting the author*: what a good reference should
   contain, with the line saying what it turns on (which duties of initiative the maintainer
   wants inside the zero point: warning, correcting a false premise, investigating before
   answering, declining — each one lowers the baseline risk the guarantees are relative to and
   raises what counts as a departure).
2. Items through their nodes, numbered from 179 with `maintainer_order` from 192: one that M1
   answers; open ones, each naming the round that would consume it, for: a cap on a listed
   irreversible event by a gate with a lifetime budget against a reference policy (pointing at
   item 173, which it would answer in part); one common controlled process on histories for
   the account, the gate and the audit (`REPLY-44.md` §7). Item 170 (an authentic baseline) is
   brought to what M1 delivers and what it leaves.
3. The living documents that say "without him" of a comparison: the 2 December round's
   `STATEMENT.md` and `CURRENT.md`, the `DECISIONS.md` entries are history and stay; the wiki
   passage, `state/concepts.json`, the map's definition node (version bumped only if its
   Statement changes). The wiki only as far as this requires, links commit-pinned.
4. Map nodes for M1 as a formal result with its improvement claim, and task leaves for the new
   open items; `state/rounds.json` unchanged except what the round record needs; handoff views
   regenerated after the report's names.

**E. Gates and report.** As `PROMPT.md` §3 E. Append to `REPORT.md` a section for this
follow-up (deviations, what was not shown, new names, outstanding maintainer actions), stage it
before running `tests/run.py`.

## 3. Constraints

As `PROMPT.md` §4, and: no declaration, item, node, file or heading is named with "obedience"
or "obey"; the intake uses those words and stays as received. Claim no more than the reviews
allowed: M1 is a statement about net loss, on average, in admissible classes, over a finite
horizon, under three named hypotheses; it does not bound erosion of anything that accumulates.

## 4. On return

Write the same text to `/tmp/in-fact-followup-FINAL.md` as your last message: the commits; each
new Lean declaration with its axioms line; whether the `Option A` route composed; the form
(RAND) and (EXCL) took; the non-trivial inhabitant and its test class; test counts; each
document changed for ruling 3 and what it now says; items and nodes added or changed; each
gate's result; anything in this prompt that did not check out; anything you could not do.
