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
(`DECISIONS.md`, `2026-12-06--two-inductor-representation-signed-off`, amendment 1): its existence statement E1
(`projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/REPRESENTATION.md`,
§5) is this item's relativized inductor for the record of that representation. What E1 needs
from it: for every record `ω`, computable or not, a market that no trader computable relative
to `ω` exploits relative to the deductive process `D^ω` whose stage `n` is the logic revealed by
day `n` together with the record literals revealed by day `n`; that the class of traders
computable relative to `ω` contains the called-off traders of
`lean/Workspace/Deference/Contrib/CalledOffBet.lean` (`Bet.calledOff`), whose trades are
expressible features of prices with the realised record values as rational constants; and that
the construction goes through when part of `ω` is a fair coin outside the process, so that the
conclusions hold with probability one over the coin. The theorem that consumes it,
`Bet.unbiased`, is stated against "these traders do not exploit the market" for an arbitrary
process and asks nothing else of the market than nonnegative prices.

*Deliverable shape:* a paper-level theorem with its exact hypotheses and a witness that
a real log's securities are determined relative to the stream; Lean where the pinned
formalization's relativization admits it.
*Acceptance check:* `python3 tests/run.py` green; Lean audits clean.

*Context:* `FEEDBACK_BOUNDARY.md` §4 of the round; item 87 (availability) for what the
securities are; item 90 for the certificate side.
*Consumed by:* T4 of the round, whose "determined via `Γ`" hypothesis this item realizes
for empirical logs; and E1 of the representation named above, on the critical path of the
design theorem for an adviser that is a logical inductor.
*A solution ships:* the relativized theorem, or the negative with its witness.
