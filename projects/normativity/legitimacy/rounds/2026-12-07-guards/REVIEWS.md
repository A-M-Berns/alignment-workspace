# Reviews of the guards

Outside review 74 read `GUARDS.md` at commit `08d18df2`, without access to the corrigibility kernel. This page is an
intake summary in the round's words; the review's text is not in the repository, and its findings reached the round as
content in `prompts/2026-12-07-guards/PROMPT-followup.md`, which says the review's numerical points were encoded in
exact arithmetic and reproduce. The first follow-up's executor re-derived each finding before acting on it, with every
instance recomputed in rational arithmetic by a script kept outside the repository. Nobody outside has read
`GUARDS.md` as corrected. Provenance `ci-only`.

**What stood.** Force counted independently of payoff, with the score separation under $\lambda>1+\delta$;
Proposition NC; Lemma S and the chain with her say against the reference plan; Proposition P; the pathwise ceiling of
Proposition D1 (a); the statements of what §3 and §8 do not give.

**What fell, and where it is now.**

| # | finding | re-derived | status | where |
|---|---|---|---|---|
| 1 | the rule of §3 read as excluding coercion and bribery; it bounds his estimated regret of each response | yes | renamed branchwise continuation optimality; coercion and bribery filed open | §§0, 1, 3 (b), (c); item 209 |
| 2 | a punishment can be the best continuation by her own evaluation: $\tfrac8{10}$ against $\tfrac6{10}$ | yes | stated | §3 (c) 1 |
| 3 | a consequence made irreversible before her answer passes; "excluded within one episode" does not hold | yes | stated; table row corrected | §3 (c) 2, (g) |
| 4 | conditional estimates have no decision semantics: a response better in each case, worse on the observed averages, $\tfrac{27}{50}$ against $\tfrac{37}{50}$ | yes, with a two-case table built for it | stated; substitution of responses named as what the rule needs | §3 (c) 3 |
| 5 | learning and pretext not separated | yes | stated | §3 (c) 4 |
| 6 | what $\hat g$ estimates was not fixed | yes | her evaluation over the continuations the authority constraints permit, not the penalised score | §3 (a) |
| 7 | verdicts of the table too strong: an announced threat need not be false; retaliation excluded only beyond the slack; a true warning still under forecast restraint; "if he could continue, not admitted"; same-matter bargaining treated as innocent; a small pairwise difference treated as sufficient | yes | corrected; underdetermined cases marked with what would decide each; the table headed as the rule's verdicts | §3 (b), (d), (g) |
| 8 | §4: zero slack read as removing all strategic choice; "her own reasons cancel"; the response channel said to vanish when the reference responses are near-best; "a residual nothing bounds"; the execution loss read as a pressure detector; $L^x$ undefined at $D=0$ | yes, except the bound on the residual (row 15) | each restated | §4 |
| 9 | the table of §1 read as a taxonomy; authority and execution fidelity merged; deception about what follows her answer without a place | yes | headed as overlapping mechanisms; split; placed in the judgment row and the response row | §1 |
| 10 | "respects her authority by construction" derived from the three checks | yes | stated as incomplete: landed foreclosure, allocation completeness, a local authorisation gate after approval; a finite penalty is strict priority between realised histories, exact instance $\tfrac{49}{50}$ against $\tfrac12$ | §2 |
| 11 | Target BI does not give its conclusion: $\varepsilon_O=1$ with the move best for her overall; complementary closures $0$, $0$, then $1$; small losses add | yes | replaced by Target B and Target O | §5; item 208 |
| 12 | D1 (b) is a probability statement, not about a logical inductor; an average undercharge tending to zero is not enough | yes (undercharge $1/(t+1)$) | D1 (b) pathwise with a cumulative undercharge; the expectation form marked as about a probability model | §6 |
| 13 | the per-step margin does not stop a crossing by small steps (eleven of $\tfrac1{10}$); recovery lacks its overshoot term | yes | Reinforcement 2 is the ceiling at most the bound; recovery $(K-c+B)/\eta$ | §6; item 207 |
| 14 | §7: the conditions read as replacing a guarantee per episode; outside draws read as controlling where the tolerance is used; "independence is nowhere stated" | yes | restated | §7 |
| 15 | the residual of Proposition P is at most $2D$ (as the dispatch states it) | **no**: the residual term reaches $3D$ in an exact instance, while $\varepsilon_S\le2D$ always | the bound stated as informative only below $2D$, the $3D$ instance given | §4 (i) |
| 16 | remove "dependency is only the slow form of opportunity loss" | the sentence does not occur in `GUARDS.md` at `08d18df2` | nothing to remove | — |
