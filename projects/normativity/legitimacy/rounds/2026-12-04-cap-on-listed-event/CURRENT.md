# A cap on a listed irreversible event: where it stands (2026-12-04)

`STATEMENT.md` is the statement. Paths are relative to this directory; `EG` is
`lean/Workspace/Deference/Contrib/ExposureGate.lean`, and a result is what its declaration
states and no more.

**Verdict of the round.** CAP-STANDS-ON-THE-EXECUTED-RECORD — for one listed event with a
finite witness on the executed record, a declared reference policy, a class of models
containing the truth with positive prior weight, and a protocol that keeps the running total of
an admissible charge within a lifetime budget, the probability that the event ever happens is
at most her exposure under the reference policy at the start, plus the budget, plus one minus
the credible level over the truth's prior weight; from every later record the same holds with
her exposure there, the budget remaining and the truth's posterior weight. Kernel-checked and
registered, in the finite form (finite observations, acts, models and bookkeeping, a finite
horizon): the cap from every record, for any admissible charge. Kernel-checked beside it: the
bound on the truth leaving the credible set; the positive-part charge and the signed
charge are admissible; the audit as a protocol, complying whenever the intended act fits in
full before the draw, with the law of the record inside a spell the reference policy's; an
inhabitant with two models, a departure executed within the budget and the bound at 7/10; the
posterior-mean charge failing; the budget's coefficient not improvable. On paper, passed by
the outside review of 4 December with the corrections made: the infinite horizon and the
countable class. Compliance with the gate and the grain of truth are assumptions; the result
does not show that a useful adviser passes the gate, and it is not a statement about
manipulation.

## 1. What is established

1. **The setting** (`STATEMENT.md` §1). A class of processes, one per execution protocol: the
   protocol generates his internal randomness and bookkeeping and selects the executed act,
   the same under every model, and the next observation given everything realised before it
   has the model's law at the executed record and executed act. The reference policy, the
   event, exposure, the posterior and the charges are functions of the executed record.
2. **The lemma** (§2.1; `EG.World.truth_stays_from`, `truth_stays`; kernel-checked, not
   registered). The probability under the truth that it is ever outside
   the credible set is at most `(1 − β)` over its weight.
3. **The cap, for any admissible charge** (§§2.2, 2.3, 2.5; `EG.World.cap_from`, `cap`;
   registered `lean-proved` as `gate.listed-event-cap`). One backward induction on the
   potential `exposure + budget remaining + (1 − β)/posterior weight of the truth`; the
   potential given with the dispatch is right as given.
4. **Two charges** (§1; `EG.World.posCharge`, `signedCharge`). The account adopts the
   positive-part charge (`DECISIONS.md`, `2026-12-04--cap-on-listed-event-recorded`).
5. **The audit** (§2.4; `EG.World.audit`, `audit_complies`, `audit_cap`, `spell_law`,
   `arm_law`, `arms_agree`), for an intention that is a function of the executed record.
6. **Examples and what each shows** (§3; `EG.Example`, `EG.Necessity`).
7. **The hypotheses of item 180, each with an instance** (§2.6; `run.py` `hyp.*`,
   `item180.audit`).
8. **Tests** (`run.py`, `VERIFICATION.md`): 36 checks.

## 2. What it does not cover

By the statement's §4: an event without a finite witness; a loss no listed event registers;
anything along the reference policy; realised deterioration as against expected rises; the
severity of the event or who bears it; the union of several events at one budget; a model class
that is wrong about interventions; enforcement or audit of the gate; whether a useful adviser
passes it; manipulation as such. In Lean only the finite form stands: the infinite horizon,
the countable class, the bound given the executed record alone, a randomised intention in the
audit and the audit's label as bookkeeping are on paper.

`../2026-12-05-design-theorem/STATEMENT.md` is the design theorem this cap stands beside: the
constraint form of non-manipulation composed with the corrigibility theorems, whose long-run
guarantees do not see one irreversible event; its `VERIFICATION.md` lists the hypotheses of
the cap that its sequential setting does not supply.

## 3. Open

By `ATTENTION.md` item:

1. **A setting in which a useful adviser passes the gate** (item 183).
2. **Enforcement or audit of the gate** (item 184).
3. **The infinite-horizon statement in Lean** (item 185).
4. **What the composition with the corrigibility theorems needs from the cap** (item 186),
   feeding item 150.
5. **Cumulative drift and erosion short of a listed event** (item 173), which the cap answers
   only for a listed event.
