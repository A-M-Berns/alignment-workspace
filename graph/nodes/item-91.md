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

The proof on paper is `EXISTENCE.md` in that round directory, checked by no machine and by no
outside reader. Its theorem: there is one total computable function from finite nested
sequences of revealed stages to belief states such that, along every infinite stage sequence,
no trader of a fixed enumeration of clocked oracle machines that read the revealed stages and
past prices exploits the resulting market relative to that sequence; so the statement holds
along every realisation of every environment, and uses of the environment only that each day's
entries are a finite set. The proof runs the paper's construction (its §5.1 to §5.4) with the
stages as input and the realised traders in the place of its enumeration; computability of the
deductive process is used by the paper only to obtain the stage from the day. Its confidence
table classes each step. Named gaps: that the test traders are emitted in polynomial time is
checked by counting feature constructors and not in the paper's or the library's strategy
encoding, and needs forecast days recognisable in polynomial time, a mesh polynomially bounded
in the forecast day, sentence families generated in polynomial time and each record fact
revealed as a literal within the delay; computability of the market is argued from the paper's
proofs and not against a machine model, with no time bound; the exploitation step rests on
reading the paper's proof of its Lemma 5.3.3 as using of the enumeration only an index, and no
Lean declaration covers a sequence of traders that depends on the path. Still wanted: an
outside reading of that proof; those gaps; the relativized `thm:expprovind` and `thm:wubexp`
and the real-log statement of the first paragraph, which `EXISTENCE.md` does not address.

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
