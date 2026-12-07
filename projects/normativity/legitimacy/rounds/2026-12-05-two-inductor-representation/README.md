# The design theorem for logical inductors: reading, representation, and the learner conditions

Round `2026-12-05-two-inductor-representation` and its two follow-ups of 2026-12-06.

`READING.md` records, source by source, what the derivation of the learner conditions (L1) to
(L3) and the balance condition (B4) of `../2026-12-05-design-theorem/STATEMENT.md` would rest on
when the adviser is a logical inductor: the paper, the pinned library, the corrigibility file,
the abstract theorem, the workspace's Lean tools, the trust-between-inductors notes, the
specification for choosing by an inductor's estimates, and the open items. It ends with a table
of the nearest existing theorem for each condition and what closing the gap takes.

`REPRESENTATION.md` is the signed-off representation: what each object and hypothesis of the
abstract theorem is for an inductor, the choices adopted, the obstacles, the target statements,
and the order of proof. Its rulings are `DECISIONS.md`,
`2026-12-06--two-inductor-representation-signed-off` and
`2026-12-06--two-inductor-existence-embeddedness-one-off-usefulness`. `REVIEWS.md` lists design
review 61 and where each of its findings is answered. `intake/` holds the amendments as
received, the review's brief and reply, and the review's checks.

`VERIFICATION.md` is the register of the two results of
`lean/Workspace/Deference/Contrib/CalledOffLearner.lean`: the called-off-bet lemma for a menu
and a quantity in `[0, 1]` (`called-off-bet.menu-unbiased-in-unit-interval`) and the three
inequalities of T1 for a learner over a record (`design.inductor-learner-three-inequalities`).
`CURRENT.md` says where the round stands and is the register of the lemma in its smallest form,
`lean/Workspace/Deference/Contrib/CalledOffBet.lean`
(`called-off-bet.unbiased-on-realised-occasions`).

`run.py` runs the exact-arithmetic checks: `python3 run.py` here, or `python3 tests/run.py`.

The report is `prompts/2026-12-05-two-inductor-representation/REPORT.md`. All names are
provisional.
