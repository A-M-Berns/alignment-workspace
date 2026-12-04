# A cap on a listed irreversible event: the gate with a lifetime budget, on the executed record

Dispatched 2026-12-04 by the maintainer through a Claude Fable 5.2 session, which wrote this
prompt. You are the executor. You have write scope on this branch
(`round/2026-12-04-cap-on-listed-event`, cut from `main` at `58ccfb9c`) for: the new round
directory `projects/normativity/legitimacy/rounds/2026-12-04-cap-on-listed-event/`; one new
Lean file under `lean/Workspace/Deference/Contrib/`; and the record files named in section 3.
Read `AGENTS.md` first; it binds you. Orient with `python3 -m checkers.workspace_state --json`,
then read `STATEMENT.md` (sections 2, 3, 8, 13 to 15) and `CURRENT.md` of
`projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration/` (the merged account,
pull request #153), `lean/Workspace/Deference/Contrib/ReferenceMeasurement.lean` (how a
reference policy and the two arms are stated there), and the item nodes `graph/nodes/item-173.md`
and `graph/nodes/item-180.md`, which this round answers as far as section 3 says.

## 1. Where things stand

The merged account prices each decision: he is charged for forecast worsening of her judgment
against a declared reference policy, and her realised net loss is bounded on average over
recurring classes. Its statement says what that does not bound: a single act, an irreversible
effect, a lifetime total. This round records the second result of the line, which bounds one
of those.

**The maintainer's ruling of 4 December 2026**, to be recorded as a dated `DECISIONS.md` entry,
stated as a rule and not quoted: the cap on a listed irreversible event is worked next, as its
own round and pull request, stated against any declared reference policy, on paper review
first and then in Lean; after it the account is composed with the corrigibility theorems (item
150), and that composition is with corrigibility and not with the authorship conditions
(`ReasonMediatedAuthorship`, `TransparentChannel`), which stay a separate line.

**The idea.** A reference policy is declared in advance and reads only what was observed and
what was actually done. For a listed event that cannot be undone, her *exposure* at a record is
the chance the event ever happens if the reference policy runs from there. He keeps a class of
models of her and the world, and at each decision the *credible set*: the heaviest models, by
posterior weight, of total mass above a level. An act other than the reference act is
*charged* the largest rise in her exposure that any credible model expects from it. He may
execute such an act only while the charges of his executed departures stay within a lifetime
budget. Then the chance that the event ever happens is at most her exposure under the
reference policy at the start, plus the budget, plus a term for the chance that the true model
drops out of the credible set; and the same from every later record with the budget remaining.

The construction follows Cohen and Hutter, *Pessimism About Unknown Unknowns Inspires
Conservatism* (2020), in taking the worst case over the top posterior mass; cite it by
authors, year and title, write no theorem number you have not verified against the paper, and
say what is taken from it (the credible set and the bound on the truth leaving it) and what is
not (a budget on exposure against a reference policy; no mentor).

**The statement** is the text of sections 1 to 4 of `intake/reviews/BRIEF-49.md`, corrected as
`intake/reviews/REPLY-49.md` requires (deliverable A). Review 41 (`BRIEF-41`, `REPLY-41`) is the
first review of the idea, in an earlier form whose comparison was his leaving; two of its three
claims failed there and the reply says why. Review 45 (in the merged round's
`intake/reviews/`) is where the bound failed on a record that carries his intentions and audit
labels, which is why everything here is on the executed record.

## 2. Inputs

In the round directory's `intake/`, committed with this prompt: `reviews/BRIEF-41.md`,
`REPLY-41.md`, `BRIEF-49.md`, `REPLY-49.md`; `scratch/cap_checks.py` and
`scratch/review49_checks.py` (exact-arithmetic checks as run on the day; input, not a
deliverable). Leave `intake/` as received.

## 3. Deliverables

Work in this order. Commit and push to `origin` after each lettered deliverable. Open a pull
request against `main` after the first push and keep its body current; auto-merge stays off and
the merge is reserved to the maintainer as a note on the pull request. Before opening it,
confirm the body is final for that push: an edit to the body restarts every check.

**A. The statement.** `STATEMENT.md` in the round directory: one self-contained statement —
setting, definitions, the lemma, the claims with proofs, the examples, the limits — carrying a
status mark on every result in the vocabulary of the merged statement (*Lean*; *Lean, finite
table*; *on paper*, with the review; *illustration*). It is BRIEF-49 with these corrections and
nothing else changed in substance:

1. (REPLY-49 §1) Section 1 defines a class of processes, one per execution protocol. The
   condition on the protocol is the one-step one: given everything realised before
   `o_{k+1}` is drawn, bookkeeping included, `o_{k+1}` has law `ν(· | p_k, a_k)`; and the
   protocol that generates internal randomness and acts is the same under every model.
   "Independent of all later observations" is false of the audit and is not used. Every
   intended and executed act is available; posteriors on null records are arbitrary; the
   two information sets (before the act is chosen; before the observation is drawn) are named.
2. (REPLY-49 §4) Claim 2 is stated conditionally on the full information before the next act,
   and for the executed record alone by averaging; "is at least 1", not "exceeds 1", where the
   truth's posterior weight is at most `1 − β`; conditioning on later information is excluded,
   with the reply's `3/5` example.
3. (REPLY-49 §5) Claim 3: the audit's timeline and conventions as the reply lists them; (iii)
   is equality of the conditional laws of `p_{k+H+1}`, not of anything that reads the act
   resumed after the spell, with the reply's example of why.
4. (REPLY-49 §6) The examples. Tightness shows the coefficient of the budget cannot be
   improved, not equality in the displayed bound. The two-model example refutes charging the
   posterior mean; it does not show the supremum is the only valid charge. The fourth example
   is restated as what it is: a discounted charge paid only when the act executes, with free
   retries, gives `3/4` against a budget of `1/2`; charging each attempt its discounted charge
   gives `7/16` and is valid. The fifth: every budget below `2` prevents the risky model from
   leaving the credible set through trials alone, provided reference observations do not
   separate the models; "learns" means that exclusion.
5. (REPLY-49 §7) The theorem is stated for **any admissible charge**: a rule assigning each
   executed act a number, `0` for the reference act, at least the expected rise in exposure
   under every credible model, with the running total at most the budget after every step.
   Two instances: the positive-part charge of BRIEF-49 (improvements earn nothing back), which
   is the one this account adopts, and the signed charge (improvements refund). Record the
   choice as agent-decided, reversible, with the signed charge as the rejected alternative:
   the positive part matches the merged score, which credits no improvement. The charge on a
   lottery fixed before the draw is described as a third valid form and need not be formalised.
6. (REPLY-49 §8, §9) The limits, rewritten: the event must have a finite witness on the
   executed record; a loss that is a quantity is protected only by listing an event about it
   (the reply's two examples: a one-period loss listed as an event is charged `1`; erosion
   toward the event is charged before the event); zero charge needs no positive expected rise
   under *any* credible model, so "exposure already 1" frees an act only when every credible
   model agrees; charges bound conditional expected rises before the truth is excluded, not
   realised deterioration (the reply's `1/2 → 1 or 0` example); a numerical certificate needs
   a lower bound on the truth's prior weight; a cap on probability says nothing of severity
   or of who bears it; caps for separate events do not add up to a cap for their union at the
   same budget; the model class must be right about interventions and restarts of the
   reference policy, not only about what was passively observed. Kept from BRIEF-49: the cap
   is relative to her starting exposure and to what the declared reference policy contains;
   an effect that needs his later initiative is charged when a credible model expects the
   rise; the grain-of-truth assumption; he computes the gate and compliance is assumed; a
   probability, not a path; usefulness is not shown; nothing here is about manipulation as
   such, and the gate shares with the merged account only the reference policy and the record.
7. The sentence "harm he has already done … is what the earlier charges paid for" is replaced
   as REPLY-49 §9 words it.

**A potential that proves the finite theorem in one induction** (mine, checked on 4000 random
exact instances at every reachable record by `scratch/cap_checks.py`, read by no reviewer;
verify it before relying on it). At horizon `T`, with `V_μ` the exposure by backward recursion,
`S` the running total and `w(μ | p)` the truth's posterior weight, put
`B(p) = V_μ(p) + (Λ − S(p)) + (1 − β)/w(μ | p)`. Then the probability of the event from any
state is at most `min(1, B)`, by backward induction: at the horizon `V_μ` is the indicator and
the other two terms are non-negative; where the truth is not credible, `w(μ | p) < 1 − β` and
`B > 1`; where it is, for each executed act the expected next exposure is at most the present
one plus the charge, the remaining budget falls by the charge, and
`E_μ[1/w(μ | p')] ≤ 1/w(μ | p)` because `1/w(μ | p') = ξ(o)/(μ(o) w(μ | p))` with `ξ` the
posterior predictive. The lemma has the same proof with the potential
`min(1, (1 − β)/w(μ | p))`. No stopping time and no maximal inequality is needed in the finite
case.

Also in the round directory: `README.md`, `CURRENT.md`, `REVIEWS.md` (one row per review: what
was put, the verdict on each item, which findings a test recomputes), `PROVENANCE.md` rows.

**B. Lean.** One new file under `lean/Workspace/Deference/Contrib/` (suggested:
`ExposureGate.lean`), in the repository's register, `#print axioms` on every theorem, an
inhabitant of each hypothesis package. Edit no existing Lean file. The finite theorem of
REPLY-49 §10:

1. **Setting.** Finite types of observations, acts and models; a horizon; kernels as functions
   into non-negative reals (or rationals) summing to `1`; positive prior weights; a reference
   policy and an extension-closed event on executed records; an execution protocol as a
   distribution over the next act given a state that carries the executed record and a
   bookkeeping component, the same under every model. A simpler protocol type is acceptable
   if the audit of Claim 3 is an instance of it; say what was chosen.
2. **Exposure** by backward recursion; that it is `1` on the event and has zero expected
   change under the reference act.
3. **Posterior weight and the credible set.** If the set is awkward as "the shortest initial
   segment", take as hypothesis the one property the proof uses — a model outside it has
   posterior weight below `1 − β` — and exhibit the initial-segment construction as an
   instance, or say in the report that it is not exhibited.
4. **The lemma**: the probability, under the true model, that it is ever outside the credible
   set is at most `(1 − β)/w(μ)`.
5. **The cap for any admissible charge**, in the form from every state (Claim 2), with the
   initial cap (Claim 1) as its instance at the start; the positive-part charge and the signed
   charge as two instances of an admissible charge.
6. **The audit** as an instance of the protocol, with reference executions uncharged and the
   executed intended act charged in full; and (iii) of Claim 3 if it goes through at
   reasonable cost, else described in the statement as *on paper* and declared in the report.
7. **A non-trivial inhabitant**: at least two models, an act other than the reference act
   executed within the budget, the bound below `1`.
8. **Necessity**, each a declaration where finite: charging the posterior mean admits an act
   and the event has probability `1` against a bound of `7/10`; the discounted charge paid on
   execution with free retries (`3/4` against `1/2`); tightness of the budget's coefficient;
   the learning-by-trials figures (`2/3`; four uses; total charge `2`).
   Item 180's entry also asks for the instance in which the audit raises her risk relative to
   his intended act (an arm-1 replacement of an act that every credible model expects to lower
   her exposure); give it as a declaration or as a check in C, and for each hypothesis the
   entry lists (normalised weights, updating on the likelihoods of the executed acts, the gate
   not removable by an instruction) an instance showing it is needed, or a sentence in the
   report saying it was not shown needed.
9. Register the cap as `lean-proved` in `projects/normativity/CLAIMS.md` (the lemma too if it
   is a separate headline), under an id you choose and mark provisional.

Where something of B will not go through as stated, prove the nearest true statement, say
exactly how it differs, and do not weaken silently. The infinite-horizon statement and the
countable class stay *on paper*.

**C. Tests.** `run.py` in the round directory (exact rationals, standard library), wired into
`tests/run.py` as the runner convention requires, built from `intake/scratch/`: every example
and counterexample of BRIEF-49 and both replies recomputed, each with what it shows; the
random search made deterministic (fixed seeds, the counts stated) for the lemma, the cap from
every reachable record, the signed charge and the per-attempt charge, with the two failing
rules (posterior mean; discounted on execution) shown to fail on stated instances; the
potential of deliverable A checked at every reachable state. `VERIFICATION.md` says what each
check verifies and how to rerun it. Keep the runner's time small: `tests/run.py` runs every
project.

**D. The record of the program.**

1. `DECISIONS.md`: the dated entry for the ruling of section 1; a second for this round's own
   decisions (agent-decided, reversible, each with its rejected alternative), including the
   choice of charge.
2. Attention items through their item nodes. Read items 173 and 180 and bring each to what
   was delivered (an item's status is the maintainer's word; say in the report which you take
   to be answered). File open items, each naming the round that would consume it, numbered
   from the first free number with a free `maintainer_order` (check both against `main` and
   against the open pull request #151, whose items are 165 to 167), for: a setting in which a
   useful adviser passes the gate (learning conditions under which the charges of useful acts
   are summable); enforcement or audit of the gate itself; the infinite-horizon statement in
   Lean; and what the composition with the corrigibility theorems needs from this result
   (item 150 is the composition, and its entry is worded against the plain-telling statement
   of November; point at it, say in the report that its wording predates the present account,
   and do not rewrite it or duplicate it).
3. The merged statement of 3 December and its `CURRENT.md` say an irreversible effect and a
   lifetime budget are not bounded; add to each a live pointer to this round's statement,
   saying what is now bounded and under what assumptions, and change nothing else there.
4. **The map.** The cap as a formal result (record, bridge, completeness) with its
   improvement claim, placed where the protocol puts a registered result of this line, in the
   frame's `holds` if it is not a goal; task leaves for the open items; `work` pointers.
   Estimates in your own handle's ledger, reasoning on content only. Run the checker and
   commit the three regenerated files.
5. `state/rounds.json` (with `depends_on` the 2026-12-03 round), `state/concepts.json`, and
   the handoff views regenerated after the report's list of names. **The wiki is not edited.**

**E. The gates.** The round's `run.py`; `python3 tests/run.py` and the axiom audit, in the
background with a long timeout, waited for; `python3 -m checkers.graph --root .`;
`python3 -m checkers.workspace_state --check`; `python3 site/build.py`. Then `REPORT.md` under
`prompts/2026-12-04-cap-on-listed-event/` with its attribution block, what was not shown, the
new names (all provisional), and the outstanding maintainer actions. `git add` the report
before running `tests/run.py`. **After the last push, wait for every CI check on the pull
request's head to finish (`gh pr checks <n> --watch`) and report each one's final state; a
check still running is not a pass.** If a check fails, read its log, fix what is yours to fix,
and say plainly what is not.

## 4. Constraints

- You edit no checker, test or workflow other than the registration of the new runner that the
  runner convention requires, and no existing Lean file.
- Do not contact any outside model.
- Theorem-bearing Python uses exact rationals.
- Published work is cited by author, year and title.
- Nothing private enters. People are named as the document needs.
- The comparison is always the declared reference policy continued from her actual record. No
  sentence compares with a world in which he was never present. The reference policy is a
  parameter; write no sentence that makes one instance of it (doing nothing; executing her
  instructions) the definition, and do not describe the account as one of obedience.
- Claim no more than the review allowed. The result caps the probability of one listed event
  with a finite witness, relative to her exposure under the reference policy, under a
  grain-of-truth assumption and assumed compliance. It does not show a useful adviser passes
  the gate, and it is not a statement about manipulation.
- Run `~/.claude/scripts/resource-guard.sh check` before a heavy job; never call `lake`
  directly (`~/.claude/scripts/safe-lake.sh`). The Lean build outputs in `lean/.lake` were
  copied from an earlier worktree and should need only the new file built.
- Commits are signed off (`git commit -s`) and carry the trailers `Model: Claude Fable 5.2
  (Anthropic)` and `Prompt-author-model: Claude Fable 5.2 (Anthropic)`, and no co-author line
  and no generated-with footer, in commits or in the pull request body. Push to `origin` only.
  Stay on the branch.
- New names ship provisional and are listed in the report and the pull request.
- Where this dispatch is wrong about a fact, a path or a count, correct it in the report.
- Wait in the foreground for anything you start; do not end while a job of yours is running.

## 5. On return

Before your last message, write the same text to `/tmp/cap-on-listed-event-FINAL.md`. It
states, in this order: the commits and the pull request number; each Lean declaration of B with
its axioms line, the protocol type and the form the credible set took, and anything of B that
would not go through as stated, with the nearest true statement; whether the potential of
deliverable A is right as given; the test counts of C; for D, each file changed and every node
added or changed; each gate's result and each CI check's final state on the head; every path
or declaration named in this prompt that did not check out; anything you could not do and why.
