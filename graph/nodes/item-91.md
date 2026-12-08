---
id: item-91
kind: leaf
leaf_kind: question
action: "Work ATTENTION item 91: define the oracle-relativized inductor and check that its parts are computable relative to the stream."
who: agent
item: "91"
title: "Empirical settlement of activated securities: an oracle-relativized inductor"
section: "Deference line — second wave"
maintainer_order: 87
difficulty: "open"
project: deference
dispatchable: true
item_status: open
deliverable: "a paper-level theorem with its exact hypotheses and a witness that a real log's securities are determined relative to the stream; Lean where the pinned formalization's relativization admits it."
acceptance: "`python3 tests/run.py` green; Lean audits clean."
work:
  - {kind: decision, ref: 2026-09-15--corrigibility-nucleus-landed-item-90-split}
  - {kind: decision, ref: 2026-12-06--two-inductor-representation-signed-off}
  - {kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-07-existence}
  - {kind: decision, ref: 2026-12-07--real-existence-rulings}
  - {kind: decision, ref: 2026-12-07--existence-round-choices}
author: "@smithy-verity-opus55"
size: M
size_reason: "one open work order"
version: 1
---
## Statement
Logical induction relativized to an observation stream has its inductor,
traders and deductive process computable relative to the stream.

## Source
ATTENTION.md: "Empirical settlement of activated securities: an
oracle-relativized inductor"

## Notes
How the logical-induction level meets real logs: computable relative to a
non-computable stream, between levels (AI reading). ATTENTION #91, open.

## Item
The li-corrigibility round states its feedback extension by `thm:wubexp` for
comparisons *determined via `Γ`* — the sequenced-settlement pair with a finite horizon in
a closed finite model (`FEEDBACK_BOUNDARY.md`).  The paper's deductive process is
computable (`def:dedproc`); a trace of physical observations is not computable from the
day, so an activated security read off a real log is outside the framework as stated.
State and prove the oracle-relativized form: an inductor, traders and a deductive
process computable relative to an observation stream, with `thm:expprovind` and
`thm:wubexp` relative to the stream, and "determined via `Γ`" read as determined by `Γ`
plus the observed prefix; then show that a real log's activated securities, with an
explicit finite horizon on the occurrence, are determined relative to the stream.  This
is an extension of the feedback boundary, not a hypothesis of T1–T3′.

The design theorem for an adviser that is a logical inductor depends on this item
(`DECISIONS.md`, `2026-12-06--two-inductor-representation-signed-off`, amendment 1, and
`2026-12-06--two-inductor-existence-embeddedness-one-off-usefulness`, ruling 1): its existence
statement E1′ (`projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/REPRESENTATION.md`,
§5) is this item's inductor for a causally generated record. What E1′ asks: one causal market
algorithm, a function of the revealed prefix of the record and of past prices only, such that
for every environment (any rule, computable or not, producing the next record entries from the
revealed prefix, his proposals and outside randomness, with the deductive process consistent,
a bounded delay and a fair coin independent of what is revealed before it) the coupled run of
market, adviser and environment is well founded and no trader of a fixed effective enumeration
of causal record-aware traders exploits the market along the record the run generates. An
oracle for the completed record does not give that statement: it answers questions about future
coin tosses. The paper proof has seven steps to check, listed with E1′: the enumeration and
its syntactic guarantees; continuity in current prices with the prefix fixed; budgeting from
the revealed process only, valid under any consistent continuation; a price-selection step that
uses no future entry; the resource convention; the order of generation within a day;
measurability, so that the coin's independence gives the balance condition with probability
one. The standard, by ruling: that proof on paper, and a Lean inhabitation witness on a small
computable record; a full Lean proof of existence relative to a record is later work. The
witness is `Wit.learner` in `lean/Workspace/Deference/Contrib/CalledOffLearner.lean`, on a
periodic record with a market that is the even mixture of two worlds. The theorems that consume
E1′, `Learner.T1` and `menu_unbiased` there and `Bet.unbiased` in `CalledOffBet.lean`, are
stated against "these traders do not exploit the market" for an arbitrary process and ask of
the market otherwise only nonnegative prices.

The proof on paper is `EXISTENCE.md` in that round directory, checked by no machine. One
outside mathematical review (review 62, `REVIEWS.md` there) read an earlier text without the
paper's wording or the library's declarations; the present text answers it and has been read by
nobody outside.

*Proved on paper.* There is one total computable function from finite nested sequences of
revealed stages to belief states such that, along every infinite stage sequence, no trader of a
fixed enumeration of clocked oracle machines that read the revealed stages and past prices
exploits the resulting market relative to that sequence; so the statement holds along every
run that total generation rules and a fixed realisation of the outside inputs define. Each step
is proved there directly, the paper's lemmas named beside it: the budget property by the first
violation, for any nested finite stages; the price-selection bound from a clipped fixed point,
over every Boolean world; the firm from a bound computed from syntax; non-exploitation from
agreement of values along the one run. The conventions that make the function computable
(encodings, clocks, queries, charging, validation, search order) are fixed there. Each test
trader of `CalledOffLearner.lean` is the realised trader of one machine of the enumeration on
every record with stable literals revealed by the settlement deadline, when forecast-day
decoding, meshes, floors and sentences are computable in time polynomial in the day of use and
every mesh used on a day is polynomially bounded in that day; the proof writes out the
emitter's loops with polynomial bounds on encoded output, query cost and work, and the rank
check. That is membership in the document's own strategy encoding.

*What Lean work would need.* A statement of the construction for a `DeductiveProcess` given as
data and a sequence of traders that depends on the path: the library's `BudgeterAt` lemmas and
`marketMaker_not_exploited` already take an arbitrary process and trader, and `TradingFirmAt`
is for the library's own enumeration only. A machine model with a record oracle, with the
charging conventions, for the class and for the computability of the market. The emitter of
the test traders against the library's strategy decoder (`strategyOfOutput`), or a
polynomial-time translation to it. The correspondence of the fields of `Learner` with the
coupled run, which is at present a reading. Still wanted beside these: an outside reading of
the present text; the relativized `thm:expprovind` and `thm:wubexp` and the real-log statement
of the first paragraph, which `EXISTENCE.md` does not address.

*Done in Lean, in part* (round `2026-12-07-existence`;
`lean/Workspace/Deference/Contrib/FirmOverTraders.lean`; `MEMBERSHIP.md` §1 and `LIBRARY.md`
in `projects/normativity/legitimacy/rounds/2026-12-07-existence`). The first clause of the
Lean work named above: the trading firm and its dominance lemma over an arbitrary sequence of
traders, the market built from it by the library's market maker, non-exploitation for every
deductive process with no hypothesis, prefix determination, and, for a countable family of
traders that read the process causally and any causal record rule, a process generated by the
rule from the market's own prices along which no trader of the family exploits the market
(`exists_coupled_run`, registered as `design.market-for-causal-traders-coupled-run`). It needs
no machine model: the existence statement the design theorem consumes holds for any countable
causal family, so the enumeration of clocked machines, the charging conventions and the
polynomial bounds of the proof on paper are needed only for one market unexploited by every
polynomial-time record-reading trader, which no conclusion of the legitimacy line uses. Not in
Lean: computability of the market from the revealed stages; uniqueness of the generated
process; traders that compute on earlier prices; the test traders as such a family (item 205).
Untouched: the relativized `thm:expprovind` and `thm:wubexp` and the real-log statement of the
first paragraph.

*Deliverable shape:* a paper-level theorem with its exact hypotheses and a witness that
a real log's securities are determined relative to the stream; Lean where the pinned
formalization's relativization admits it.
*Acceptance check:* `python3 tests/run.py` green; Lean audits clean.

*Context:* `FEEDBACK_BOUNDARY.md` §4 of the round; item 87 (availability) for what the
securities are; item 90 for the certificate side.
*Consumed by:* T4 of the round, whose "determined via `Γ`" hypothesis this item realizes
for empirical logs; and E1′ of the representation named above, on the critical path of the
design theorem for an adviser that is a logical inductor.
*A solution ships:* the relativized theorem, or the negative with its witness.
