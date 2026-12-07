# The design theorem for logical inductors: reading, representation, and the learner conditions

Round `2026-12-05-two-inductor-representation` and its nine follow-ups of 2026-12-06 and
2026-12-07.

`RESULT.md` is the assembled statement, and the document to read first: the headline and its
ceiling (conditional guarantees of different forms, not one instantiated design theorem) with
the gap to the corrigibility framework; three protocols stated as three; the setting with what
each object is for him and for her; what is built in, what is defined and what is assumed of
the record; each theorem with its hypotheses, a reading in words and its status; one status
per individual claim; the dependency map; what a designer would have to supply; and what it
does not say. It adds no mathematics to the documents below.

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
review 61 and mathematical reviews 62 to 67 and where each of their findings is answered. `intake/`
holds the amendments as received, each review's brief and reply, review 61's checks, and the
corrections taken from reviews 65, 66 and 67.

`EXISTENCE.md`, `BALANCE.md` and `ONEOFF.md` are proofs on paper, checked by no machine; reviews
62 and 63 each read an earlier text of them, and nobody outside has read the present ones. They prove: that
a market exists which no clocked record-reading trader of a fixed enumeration exploits along
any causally generated record (E1′), that each test trader is in that enumeration under stated
conditions on meshes, sentences and literals, with a confidence table; that a coin assumed fair
gives the balance condition with probability one where infinitely many episodes are selected;
and the one-off bound for the event ever occurring, with what an executable gate needs.

`USEFULNESS.md` is the usefulness result for an inductor adviser and its limits: plans as a
communication and an act, exploration over his own admissible plans, the comparison on samples
(Theorem U), the family in which the judgment constraint is met by construction, and three
things that cannot be had from these hypotheses; and the rule with one estimate per plan and
no test: the price-weighted lemma (Lemma W), Theorem U1 with its transfers on paper, and a
vanishing exploration share. Its designs are `DECISIONS.md`,
`2026-12-07--usefulness-plans-as-communication-and-act` and
`2026-12-07--usefulness-one-estimate-mixed-rule-and-charge-certificate`.

`NOCOVERAGE.md` is the one-off event with no coverage assumption: N4 in general form, why his
being a market does not help, three candidates for a weaker positive statement each with its
verdict, and two sufficient certificates that allow certification error.

`TWOINDUCTOR.md` is the statements that assume the principal is a market reading his published
prices (category II), kept apart from everything above: the coupled pair and its existence on
paper under admissible causal generation rules, that she does at least as well as what he
published (P1), the example of silence (T2), the comparison of the two samples (P4), what of
the trust-between-inductors notes is not used and why, and what is not established. Review 66
read it and its corrections are applied. Its design is `DECISIONS.md`,
`2026-12-07--principal-inductor-direct-stake-and-access`.

`VERIFICATION.md` is the register of the two results of
`lean/Workspace/Deference/Contrib/CalledOffLearner.lean`: the called-off-bet lemma for a menu
and a quantity in `[0, 1]` (`called-off-bet.menu-unbiased-in-unit-interval`) and the three
inequalities of T1 for a learner over a record (`design.inductor-learner-three-inequalities`);
and of the two results of `lean/Workspace/Deference/Contrib/CertifiedGate.lean`: the bound on a
listed one-off event with certified potentials, a lifetime budget and a relative-threshold
candidate set (`gate.certified-potential-bound`), and an instance-level form of the necessity
of coverage (`gate.no-coverage-forces-reference`); and of the two results of
`lean/Workspace/Deference/Contrib/InductorUseful.lean`: usefulness in fact on samples for an
adviser who explores his own plans (`design.inductor-usefulness-on-samples`), and an instance
in which a communication he never tries stays untried under every hypothesis of T1
(`design.untried-communication-limit`); and of the two results of
`lean/Workspace/Deference/Contrib/WeightedBet.lean`: the called-off-bet lemma with a stake
weighted by a feature of the day's prices (`called-off-bet.price-weighted-unbiased`) and
usefulness on samples with one estimate and no test
(`design.inductor-usefulness-one-estimate`); and of the two results of
`lean/Workspace/Deference/Contrib/NoCoverageGeneral.lean`: the bound showing that a restriction
on environments is unavoidable (`gate.no-coverage-surgery-bound`) and the bound from a
certified charge (`gate.partial-coverage-bound`); and of the three results of
`lean/Workspace/Deference/Contrib/TwoInductor.lean`, each on the principal's market: that she
does at least as well as what he published
(`design.principal-inductor-no-worse-than-published`), the example of silence
(`design.silence-necessity-quarter`) and the comparison of the two samples
(`design.publication-gain-quarter`).
`CURRENT.md` says where the round stands and is the register of the lemma in its smallest form,
`lean/Workspace/Deference/Contrib/CalledOffBet.lean`
(`called-off-bet.unbiased-on-realised-occasions`).

`run.py` runs the exact-arithmetic checks: `python3 run.py` here, or `python3 tests/run.py`.

The report is `prompts/2026-12-05-two-inductor-representation/REPORT.md`. All names are
provisional.
