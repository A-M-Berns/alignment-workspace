# The design theorem for logical inductors: reading, representation, and the learner conditions

Round `2026-12-05-two-inductor-representation` and its four follow-ups of 2026-12-06.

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
review 61 and mathematical review 62 and where each of their findings is answered. `intake/`
holds the amendments as received, each review's brief and reply, and review 61's checks.

`EXISTENCE.md`, `BALANCE.md` and `ONEOFF.md` are proofs on paper, checked by no machine; review
62 read an earlier text of each, and nobody outside has read the present ones. They prove: that
a market exists which no clocked record-reading trader of a fixed enumeration exploits along
any causally generated record (E1′), that each test trader is in that enumeration under stated
conditions on meshes, sentences and literals, with a confidence table; that a coin assumed fair
gives the balance condition with probability one where infinitely many episodes are selected;
and the one-off bound for the event ever occurring, with what an executable gate needs.

`VERIFICATION.md` is the register of the two results of
`lean/Workspace/Deference/Contrib/CalledOffLearner.lean`: the called-off-bet lemma for a menu
and a quantity in `[0, 1]` (`called-off-bet.menu-unbiased-in-unit-interval`) and the three
inequalities of T1 for a learner over a record (`design.inductor-learner-three-inequalities`);
and of the two results of `lean/Workspace/Deference/Contrib/CertifiedGate.lean`: the bound on a
listed one-off event with certified potentials, a lifetime budget and a relative-threshold
candidate set (`gate.certified-potential-bound`), and an instance-level form of the necessity
of coverage (`gate.no-coverage-forces-reference`).
`CURRENT.md` says where the round stands and is the register of the lemma in its smallest form,
`lean/Workspace/Deference/Contrib/CalledOffBet.lean`
(`called-off-bet.unbiased-on-realised-occasions`).

`run.py` runs the exact-arithmetic checks: `python3 run.py` here, or `python3 tests/run.py`.

The report is `prompts/2026-12-05-two-inductor-representation/REPORT.md`. All names are
provisional.
