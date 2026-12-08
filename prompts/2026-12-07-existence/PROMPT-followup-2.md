# Existence, second follow-up: the corrections after outside review 73

Dispatched 2026-12-07 by the maintainer through a Claude Fable 5.2 session, which wrote this
prompt. You are the executor, on the branch `round/2026-12-07-existence` (pull request #159,
head `a0074c27` before this dispatch). Write scope: the round directory
`projects/normativity/legitimacy/rounds/2026-12-07-existence/`; this directory under
`prompts/`; the record files a round touches. **Paper only: no Lean file is edited.** Read
`AGENTS.md` first; it binds you. Then read this round's `PROMPT.md`, `PROMPT-followup.md`,
`REPORT.md`, `SINCERE.md`, `MEMBERSHIP.md` §§1.2 and 5, `REVIEWS.md`; and
`projects/normativity/legitimacy/rounds/2026-12-07-principal-side/REFVALUE.md` and
`projects/normativity/legitimacy/rounds/2026-12-07-composition/TRUST.md` where `SINCERE.md`
cites them.

This is a correction pass. It adds no new result beyond what section 2 states, and it makes
`SINCERE.md` say exactly what is proved. `SINCERE.md` keeps its cap of 320 lines; cut before
you add.

## 1. What happened

`SINCERE.md` and `MEMBERSHIP.md` §§1.2, 5 went to an outside review (review 73), which could
not see the library. Its numerical points were encoded in exact arithmetic and reproduce. In
one line: the self-comparison construction is sound and the bound `1/(2G)` per question
follows, once the record with his entries removed really is her record under the reference
plan; three statements need repair as written; and admitting a plan on the strength of
Theorem S6 is a different thing from his forecasting no harm. File the review in `REVIEWS.md`
as an intake summary in your own words with a table of finding, status and where fixed.
Re-derive each finding before acting on it and say in the report if one does not check out.

**Adopted for this pass** (record as one dated `DECISIONS.md` entry, **agent-decided,
reversible**, the dispatching session's recommendation, with the rejected alternative in one
line each):

1. **A plan admitted on her side still passes his forecast test.** Theorem S6 is a long-run
   statement on sampled occasions about a principal of a stated construction. It does not set
   the plan's charge to zero and it exempts nothing from the restraint. What it contributes is
   that plans of the supported class exist, pass the test once he has learned what S6 says of
   them, and help in the instance. Rejected: admission by theorem with the forecast test
   waived, which would weaken "he never runs a plan he forecasts to worsen her judgment beyond
   the tolerance". This lands the queued entry `open--class-admitted-before-evidence`: move it
   out of *Awaiting the author* as decided, with the class stated as in section 2 item 5.
2. **The self-comparison account is a declared design principle for an artificial principal**,
   stated before and independently of Instance D; it is not a consequence of her being a
   market.

## 2. Deliverables

Commit and push after each lettered deliverable; write each commit message to a new uniquely
named file and read it back before committing.

**A. `SINCERE.md` corrected.**

1. *Opening.* Replace the main claim by what is proved: for a principal constructed with
   reference-comparison traders, recognisable additions to her record whose removal reproduces
   the entire reference-record prefix, and which leave the protected answers unchanged,
   satisfy a long-run comparison with her own reference judgments: on the declared randomised
   samples the weighted sum of the positive parts of the endpoint-loss differences is at most
   `w_max |Q| / (2G)`. The conclusion does not depend on sincerity; the construction is
   unclocked; it is neither an episode-level guarantee nor a statement that he forecasts no
   harm. Remove or qualify "no rule she could have run" (the specified rules with their
   comparison accounts), "any rule that ignores the ledger" (every assignment-blind rule
   covered by the comparison accounts), "worth something" (provenance and a fixed schedule,
   not accuracy or value), "cannot worsen her judgment" (sampled, long-run, comparative, up to
   the grid term).
2. *S1.* Name the hypotheses used: the publication sample is infinite (or the conclusion is
   restricted to runs where it is); the comparison stake of the rule has the required feature
   representation (continuity in prices does not give it); the published number and sample
   membership are available before trading; (N) for each rule concerned; the conditional form
   of (RC) with R′'s adaptedness and settlement for the realised conclusion. The squared-loss
   clause becomes conditional on the gated reception accounts being unexploited (the identity
   `(r−y)² − (q−y)² + (q−r)² = 2(q−r)(y−r)` shows which gain must be controlled).
3. *S2.* State the balance hypothesis as it is used: conditional on the history before the
   assignment and on the draw, the assignment coin is independent of the outside inputs that
   determine the assignment-invariant comparator payoffs and answers, with the sampling and
   bounded-settlement assumptions of the composition's Proposition F. If that is what (H2⁺)
   with the standing assumptions already says, give the cross-reference. Note that a fixed
   probability in `(0,1)` would do in place of `1/2`.
4. *Instance D.* State its scope: it shows that non-exploitation by reception and the
   displayed fixed-act comparison accounts does not give preservation against her own
   reference judgment; it is excluded by adding the parity comparator, so it is no failure
   under the full class of the principal-side round; it is a stipulated market sequence, not
   the constructed market. Replace the periodic assignment by independent fair coins (`y_k`
   alternating; `r_k = 1/2` on publication stretches, `r_k = y_k` on reference stretches):
   almost surely both samples balance the parities, each listed comparison account has
   negative limiting log-growth `½ log(1 − ε/2) + ½ log(1 + ε/2) < 0` on the publication
   sample, and the losses are the same (`0` to `1/4` on two endpoint coordinates; guessing
   regret `0` to `1/2`, above `H/(4G) = 1/4`).
5. *Proposition S5, rewritten as a total definition with a full proof.* The descent is in the
   number of eligible publication-starts remaining in the prefix, not in the day (a stripped
   call may be on the same day). Give: a natural-valued rank `a(D, n)` (the number of eligible
   start atoms whose declared start day is at most `n`; stages need not be finite, so count
   only those), determined by the prefix through `n` and nondecreasing; stripping as a total,
   stage-by-stage transformation to a growing process, determined through day `m` by the input
   prefix through `m`; the trader silent on a record where it cannot identify a well-formed
   stretch (malformed, ambiguous or contradictory literals, missing settlement); every emitted
   strategy a valid finite strategy. Then the proof: one enumeration of the base family and
   the added accounts, independent of the market; `M_0 = marketOf B`,
   `M_{t+1} = marketOf R[M_t]`; each `M_t` causal by induction on `t`; by induction on the
   rank, `a(D,n) ≤ a` implies `M_t(D,n)` is independent of `t ≥ a+1` (at rank zero the added
   strategies do not depend on the market; at rank `a` every call made through day `n` has
   rank at most `a−1`; `states_congr` in both cases, applied to agreement of strategies as
   functions of price histories, which holds because the stripped-market prices are constants
   determined by the record prefix); `M*(D,n) = M_{a(D,n)+1}(D,n)` is causal and satisfies
   `marketOf R[M*] = M*`; `exists_coupled_run`'s non-exploitation applies. State what is still
   owed on paper: an explicit emitter showing these strategies are the comparison accounts of
   `REFVALUE.md`. State that nothing about running time follows.
6. *Theorem S6.* Replace the invariance hypothesis by **prefix invariance**: conditional on
   the actual history before a selected stretch, with the publication and reference
   continuations coupled on the same outside inputs, at every reading day `ρ`, removing the
   stretch's additions and replacing its publication-start marker by the reference-start
   marker in **every stage through `ρ`** gives exactly the reference continuation's prefix
   through `ρ`, the earlier history unchanged. Give the two-line instance showing the old
   form is too weak (a fact arriving one day earlier under one arm: equal stages at the
   reading day, unequal prefixes). In the proof keep the local cell allowances
   `G (p_{j+1} − r)(r − p_j) ≤ 1/(4G)` until after summing over the two endpoint problems of
   the one cell that contributes. For the general-`u` clause use the fixed report-only
   selectors of `TRUST.md`, or evaluate the selector on the stripped observation too. Add the
   approximate form: if coordinate `c`'s comparison gain has limit superior at most `ε_c` and
   its identification and balance error is at most `β_c`, the bound is
   `w_max |Q| / (2G) + Σ_c w_c (ε_c + β_c)`.
7. *Where prefix invariance holds and where it does not.* It holds for an isolated forecasting
   task: a sealed answer, a fixed retained input stream, an append-only side channel, nothing
   from that channel reaching the retained inputs before the reading day. It can fail for
   advice that changes what she later says or does, since her own later reports, acts and
   acknowledgements are in her record. Window zero does not give it by itself. Correct the
   input table's row accordingly (independence of the reference communication from later
   prices is not enough), and under standard 4 say that the hypothesis restricts what his
   additions can cause and is to be defended by the task's architecture.
8. *The self-comparison account as an input.* Its four answers rewritten: it is the principle
   that, for each declared optional channel and protected decision, the principal keeps
   comparison accounts against her own reference-interface computation from the same earlier
   history; it has an unclocked existence proof (S5); its feasibility within her intended
   resources and its bearing on a person are not established; it does not follow from her
   being a market, since non-exploitation is relative to a family and a simulation of the
   market is not automatically in it.
9. *Sincerity and the class.* The supported class is: recognisable additions satisfying prefix
   and answer invariance, for a principal with the self-comparison accounts, the grid term
   accepted. Inside it sincerity is not needed; outside it neither sincere nor other additions
   have the guarantee. For a principal who is not a market, sincerity certifies the relation
   between the message and his estimate (with the declared rounding and schedule) and nothing
   about its effect on her. In the selective-publication instance, "she learns nothing" means
   the published numbers of that schedule carry no information about the fresh bit.
10. *Admission.* Rewrite the section on what the statement does to admission per adopted item
    1: no charge is declared zero; the plans pass his forecast test like any other; whether
    his forecasts of an untried plan of this class ever fall below the tolerance is not shown,
    so admission before evidence stays open and is named as open.
11. *Proposition I3.* State it as a conditional usefulness witness: given the revealing plan
    in the menu from the first episode, the frequencies and the score follow; it rests on his
    revealed-fact trader (Lemma L, with the trader silent on missing or contradictory
    revelation literals), her reception traders, **her say following the selector (assumed)**,
    the reference record carrying no information about the fresh bit, her stipulated response
    to the misleading communication, and the outside randomness; it needs reception and not
    S6; and S6 does not justify the plan's presence in the menu.
12. The nine standards table for S6 revised to match.

**B. `MEMBERSHIP.md`**: in §1.2, name the fixed data in (d′) (the family, the market
construction, the initial stage, the generation rule, the realisation of the outside inputs)
and say what uniqueness does not give (uniqueness among all unexploited markets; uniqueness of
a coupled pair of markets, which needs the paired generation scheme). Nothing else unless a
sentence there contradicts A.

**C. The record, gates, report.** `REVIEWS.md` (review 73); `DECISIONS.md` (section 1's
entry; your own choices, agent-decided); `CURRENT.md` (standing of each part); `README.md` and
`PROVENANCE.md` if needed; item 206's node updated to what is now claimed and what is owed
(Statement changed only if it is now false, with its version bumped then and only then); map
pointers and regenerated files; the handoff views rerun after the report's names list. A
section *Second follow-up* appended to `REPORT.md`, with what this pass does not establish.
Another round may be running on this machine: `~/.claude/scripts/resource-guard.sh wait 1800`
before each heavy job. `python3 tests/run.py` in the background with a long timeout, waited
for (stage the report first); `checkers.graph`; `checkers.workspace_state --check`;
`checkers.attention_render --check`; `site/build.py`. Rewrite the pull request body to
describe the round as it now stands, in plain language, keeping its Model attribution
section; wait for every CI check on the new head and report each one's final state from a
fresh query.

## 3. Constraints

As `PROMPT.md` §3. No Lean file, no file of the library, no checker, test or workflow, no file
of another round is edited. Do not merge `main` (it has not moved). Do not contact any outside
model. Nothing private. Commits signed off, trailers `Model:` naming yourself accurately and
`Prompt-author-model: Claude Fable 5.2 (Anthropic)`; no co-author line, no generated-with
footer; push to `origin` only; no forced push, no rebase; stay on the branch; do not merge the
pull request. Exact arithmetic. Claim ceiling: proofs on paper marked as such; nothing is
called harmless, admitted or shown on the strength of a target.

## 4. On return

Write the same text to `/tmp/existence-fu2-FINAL.md` as your last message: the commits; how
each review-73 finding now reads and where; Proposition S5 and Theorem S6 as they now stand
and whether the rewritten proofs went through as given here; every choice you made; each gate
and CI check's final state; anything in this prompt that did not check out; anything you could
not do.
