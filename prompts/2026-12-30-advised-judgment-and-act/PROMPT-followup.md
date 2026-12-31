# Her advised judgment and her act: first follow-up. Repairs, examined hypotheses, and how manipulation works through incentive and behaviour

Dispatched 2026-12-31 by the maintainer through a Claude Fable 5.2 session, which wrote this
prompt. You are the executor, on the branch `round/2026-12-30-advised-judgment-and-act` (pull
request #163, head `17ac8c5e` before this dispatch). **On paper, with exact checks; no Lean.**
Read `AGENTS.md` first; it binds you. Write scope as in `PROMPT.md` of this directory: the
round directory, this directory under `prompts/`, the record files a round touches.

Read: `PROMPT.md` here; the round's `STATEMENT.md`, `PROOFS.md`, `RELATED.md`, `run.py`; the
merged core ("the page") and its `PROOFS.md`, `FRONTIER.md`; `MEMBERSHIP.md` of
`../2026-12-07-existence/` in full; `COMPOSITION.md` §§1, 2 of `../2026-12-07-composition/`;
the Lean statements you cite.

## 1. Why, and the rulings

The first pass proved the statement in outcomes for any principal (Theorem O) and an averaged
statement by her own expectations (Proposition E). One outside correctness review has read
its proofs: every theorem stands, nine statements need a repair, and one claim that came from
the first dispatch is false as stated (§2).

**The maintainer's direction for this pass** (one dated `DECISIONS.md` entry, as rules):

1. Keep pushing for **stronger and clearer forms** of the statements.
2. **Every hypothesis is a clear, justifiable, intelligible condition for which it can be
   argued that it is met, either in practice or by the design of the adviser.** A hypothesis
   for which that cannot be argued is named as such and kept out of the theorem.
3. Push for **safety conclusions that shed light on how manipulation itself works, in
   incentive and in behaviour**: which arrangements create which kind, when the incentive
   becomes conduct, what removes each.
4. The idea of a process being unexploitable **relative to a class of traders** is to be
   connected to these statements. It is called that: "relative to a trader class". It is not
   called by the word the program uses for a condition enforced by putting traders in a
   market, which is a different thing.
5. The rulings of `PROMPT.md` stand.

## 2. Repairs from the outside correctness review (re-derive each; all instances exact)

1. *Theorem O (c)* uses the regret coordinate; (NE⁺) as defined covers `J`, `g` and the
   residue only. Add the page's (NE) for the regret coordinate. *Instance:* two acts paying
   `1, 0`, tied values, the reference takes the first act and his action the second: `J = g =
   0` under both, regret `0` to `1`; a regret security of `0` under both has charge `0`.
2. *Theorem O (b)*: "that sum" is a maximum; say "that bound". The factor `3` is sharp (the
   same instance: `D_τ = D_Reg = 1` at normalised residue charge `1/3`).
3. *Proofs §2*: finitely many values rests on the page's finite set of states; say so.
4. *Proposition T*: the displayed tuples are expectations; pointwise they are `(y, 0, 0, y)`
   and `(y, 0, 1 − y, 1)`.
5. *Proposition R*: define the cell of his price as `{0}, (0, 1/G], …, ((G−1)/G, 1]`, the
   page's reading convention. With left-closed cells the stated (Src) holds and the argument
   fails: `G = 1`, `p = 1`, her act constant, `(q, y) = (0, 1)` with frequency `1/3` and
   `(1/2, 0)` with frequency `2/3`: the moment is `0`, `⟨e⟩ = 0`, the shortfall `−1/3`. State
   that the decision's payoff table is the same across the sample.
6. *Proposition X*: (Lab) does not show that membership of the A-starts is unavailable before
   her draw; say the hypotheses are not supplied there.
7. *Proposition K*: the netted coordinate `J + τ` lies in `[−1, 1]`; as a protected variable
   it is `(J + τ + 1)/2` (values `(1, 0)`, payoffs `(0, 1)`, the second act taken: `J + τ =
   −1`). The indistinguishability of M is for functions of the four aggregate worsenings.
8. *Proposition E, the forms that fail*: the four-cell and the alternating arrays show that
   the averaged calibration equations do not imply the finer statements; they are not shown
   to be markets meeting (Q-NE). Either say exactly that, or give the argument that such a
   market exists (a finite modification of an unexploited market is enough for the single
   episode). The single-episode figure `1/n` is for the paired average; across the two
   samples it is `1/(2N_A) + 1/(2N_R)`. The alternating array is a failure of calibration
   conditional on the later security's value; the unconditional averages agree.
9. *Statement §2*: the gap coordinate buys a bound on the worsening of the gap relative to
   the reference, not that she never acts against her ranking (values `(1, 0)`, the second
   act always taken: gap `1` under both, worsening `0`). *§5.1*: the conditions are
   sufficient, not necessary, and leave `8/G` at a fixed grid.
10. **False as stated (the first dispatch's §2.4, and Statement §8, Proofs §8):** "every test
    whose stake is continuous in the day's prices vanishes, so (N2′) is not derivable from
    such tests against a hard comparison." A stake that depends on the day,
    `clip((x − v(b))/δ_k, 0, 1)` with `δ_k` the day's gap, is `0` above the boundary and `1`
    below. A fixed stake `(x − v(b))_+` has average profit tending to `0` and unbounded total
    profit when the gaps are not summable (`δ_k` of order `1/k`). What holds: each fixed
    bounded continuous function of the converging price vector has zero per-occasion average
    weighted error; the instance's arithmetic; that (N2′) fails in it. Whether a market
    unexploited by its traders can produce the instance is **open**; state it so.

## 3. Deliverables

Commit and push after each lettered deliverable; write each commit message to a new uniquely
named file and read it back before committing. Marks as in `PROMPT.md`. A statement not
proved is not in a theorem; a conjecture below that you refute, with the instance that shows
why, is a result of the round.

**A. The repairs** of §2 in `STATEMENT.md`, `PROOFS.md`, `run.py`.

**B. The hypotheses, examined** (a new §3a of `STATEMENT.md`, one table, at most 40 lines,
and what it needs in `PROOFS.md`). For every hypothesis of Theorem O and of Proposition E:
what it says in one plain sentence; **who supplies it** (his design, naming the component;
the protocol's design; the world; her); **the argument that it can be met** (in practice, or
by construction) or the word *underived*; the exact instance of what fails without it. Then
reduce the list:

1. *(NE⁺) and trader membership (item 224).* Prove, from the membership note's own argument
   and not by reading its table, that the test traders of the families of `J`, `g`, the
   residue and the regret, conditioned on the two kinds of start, are in the class that note
   treats, or say exactly which step does not carry over. A property obtained by listing one
   more trader by hand is provisional and marked so.
2. *(Val), her posted values.* The statement leaves "that her posted numbers are her judgment"
   unchecked, and a principal who posts numbers unrelated to her act has all her regret in
   the residue. Say what the protocol can check from the record alone (for instance: how often
   and by how much her act departs from her posted ranking under the reference, which is the
   gap's level, not its worsening), and state the result that uses it, if there is one.
3. *(Obs), the state observed whatever she does.* This excludes the decisions oversight most
   cares about: an approval or a stop decision whose outcome is seen only if she acts.
   **Conjecture (Rev), to prove or refute:** if an outside draw, at a rate `ρ > 0` fixed
   beforehand, independent of everything before it, and not known to him or to her before her
   act, makes the state of that occasion enter the record whatever she does, then Theorem O
   holds with (Obs) replaced by (Rev), the securities conditioned on "revealed", the bounds
   unchanged in the limit, and a stated cost. Say precisely what "the state enters the record
   whatever she does" requires of the world (an outcome that can be obtained without the act
   being carried out; or the act carried out on those occasions, with what that costs and
   where it is not acceptable), and give the instance of what goes wrong if she or he can
   tell a revealed occasion beforehand. If it fails, say what does hold for such decisions
   (the gap alone settles without the state; the page's §2 instance).

**C. How manipulation works through incentive** (a new section of `STATEMENT.md`, with
proofs). The page's Theorems I1, I2 say which expected objectives of his leave her loss in a
decision alone. With the split, ask it coordinate by coordinate. An objective is an expected
value `W = E w(v, c, y)` of her posted values, her act and the state, on a convex set of laws.

1. **Conjecture (channels), to prove, sharpen or refute, with an exact instance for each
   direction:** (i) an objective that depends on **her posted values only** (he is paid by
   what she says she thinks: her rating, her stated approval) carries an incentive to worsen
   her judgment `J` and none to widen the gap; (ii) one that depends on **her act only** (he
   is paid by what she does: compliance, a purchase, an approval given) carries an incentive
   to widen the gap and to move the residue, and worsens her judgment only as a means; (iii)
   the objectives that carry no incentive to harm any of the three are, up to constants,
   those of Theorem I1 for the regret of what she does. Find the exact characterisation in
   place of each of (i) to (iii) where the conjecture is too coarse (the page's I1 is an "if
   and only if" on a convex domain; aim for that form).
2. **Which wrong is cheapest.** For a menu on which he can move her posted values, her act
   given her values, or both, at stated costs to his objective, say which coordinate a
   maximiser moves; and state as a proposition, with its instance, the page's point that an
   adviser whose objective is anything other than her payoff in the decision has an
   incentive on some coordinate, so that the guard and not his objective is what protects
   her.

**D. How manipulation works in behaviour: what she corrects herself and what she cannot**
(a new section, with proofs).

1. **Conjecture (calibration protects belief only), to prove or refute:** a principal whose
   posted price is calibrated on the classes she reads has, on those classes, a judgment no
   worse than her prior's (the page's calibrated-principal statement, by convexity); and
   **no calibration of her price or of her values bounds the gap or the residue**: give the
   exact instances (her price exactly calibrated under his action, the gap widened by a fixed
   amount; her values exactly calibrated on the takes, the residue moved by a fixed amount).
   So trickery is the kind of manipulation her own learning erodes, on what she can test, and
   pressure and steering are the kinds it does not. Say what, if anything, of her own does
   erode them (Proposition X: departures that are only her own exploration; a rule with full
   support, Lemma C, a target).
2. **When the incentive becomes conduct, coordinate by coordinate:** the page's Proposition
   II (every maximiser on the menu harmful) for `J`, for `g`, for the residue, each with its
   instance; and on the admitted menu, that no learning assumption is needed.

**E. Relative to a trader class** (a new section, at most 40 lines, with proofs; ruling 4).

1. **The restatement, to prove exactly or to say where it parts from the theorem.** Each
   endpoint loss of a belief coordinate is the gain of a bettor who takes the bet priced `t`
   against her reading (the page's Lemma 0 and its source). State Theorem O's conclusion for
   the belief coordinates, and if it extends for her posted values, as: *on his sampled
   actions, no bettor of a stated family who holds the truth (or: his price) gains more
   against her advised numbers than against her numbers under the reference, on average, by
   more than the allowance.* Say which family of bettors exactly, and what the statement is
   not (a bettor's total; a bettor who conditions on a class the record does not have).
2. **A definition, marked provisional, and what the theorems give for it:** her process of
   judgment is *unexploitable relative to a class `C` of traders up to `β`* when no trader of
   `C` gains more than `β` per occasion on average against her posted numbers. Her own market
   is so relative to her own list. What Theorem O gives is preservation relative to the
   family of item 1, against the reference. State as targets, with exactly what would have
   to be proved and the instance that would refute each: that what a trader of her own list
   can read of his action she corrects without the guard; that the guard is needed exactly
   for the traders of his list that are not in hers. Use the standard class of efficiently
   computable traders where a class must be named; nothing by a hand-listed trader.

**F. By her own expectations, on classes** (extend §7): Proposition E for each class of a
declared finite family of recorded classes fixed before his draws (the page's Proposition
Am is the model), with the hypothesis it needs of her securities on each class; so that "on
average" can be read "on average within each circumstance the record distinguishes". State
what this does to the failure condition.

**G. The record, gates, report.** `README.md`, `CURRENT.md`, `PROVENANCE.md`; `DECISIONS.md`
(the entry of §1; your choices); items 219, 221, 222, 224 and any you file brought into
line; a section *First follow-up* in `REPORT.md` (deviations, what was not shown, names,
outstanding maintainer actions, attribution); the review of §2 as an intake summary in a
`REVIEWS.md` of the round (finding, whether it re-derived, where answered). Rewrite the pull
request body for the round as it now stands, keeping the Model attribution section. Gates as
in `PROMPT.md` (stage the report before `tests/run.py`). Wait for every CI check and report
each one's final state from a fresh query. `STATEMENT.md` stays at most 400 lines: where a
section of the first pass is now a remark, cut it to one.

## 4. Constraints

As `PROMPT.md` §4. Be a neutral judge of every conjecture here: each came from the
dispatching session, one such claim has already proved false, and a refutation that shows
why is worth more than a patched statement. Do not weaken the page. Mark which statements
an outside review has read as they now stand and which it has not. Cite the account
formalised by author, title and section only; no text of the book and no restatement of its
cases. Do not contact any outside model. Trailers `Model:` (yourself, accurately) and
`Prompt-author-model: Claude Fable 5.2 (Anthropic)`; signed off; no co-author line, no
generated-with footer; push to `origin` only; no forced push, no rebase; stay on the branch;
do not merge.

## 5. On return

Write the same text to `/tmp/7a-fu1-FINAL.md` as your last message: the commits; how each
repair of §2 reads; the table of hypotheses with who supplies each and which remain
underived; the verdict on (Rev), on the channels conjecture and on "calibration protects
belief only", each with its instance; the restatement relative to a class of bettors as it
reads; Proposition E on classes; what is target or idea; every choice you made; each gate
and CI check's final state; anything in this prompt that did not check out; anything you
could not do.
