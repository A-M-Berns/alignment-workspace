# Her advised judgment and her act: non-manipulation in outcomes, then by her own expectations

Dispatched 2026-12-30 by the maintainer through a Claude Fable 5.2 session, which wrote this
prompt. You are the executor, on the branch `round/2026-12-30-advised-judgment-and-act`, cut
from `main` at `0225580a`. **A research round on paper, with exact checks; it adds no Lean.**
Read `AGENTS.md` first; it binds you. Write scope: a new round directory
`projects/normativity/legitimacy/rounds/2026-12-30-advised-judgment-and-act/`; this directory
under `prompts/`; the record files a round touches. No file of another round is edited.

Read, in this order: `python3 -m checkers.workspace_state --json`; then, in
`projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement/`, `STATEMENT.md`
(the merged core: "the page" below), `PROOFS.md` (§§5, 6, 7 closely), `FRONTIER.md` (§§1, 2, 4),
`RELATED.md` (the sections on the mistake account and on works 3 and 22), `REVIEWS.md`; the
merged notes the page names where you cite them (RESULT, COMP, TRUST, MEMB, REFVALUE, GUARDS);
the Lean statements you cite under `lean/Workspace/Deference/Contrib/`
(`DesignExploration.lean`, `CalledOffLearner.lean`, `CalledOffBet.lean`, `WeightedBet.lean`,
`TrustPreservation.lean`, `ThinLegitimacy.lean` if present under that or a neighbouring
directory); `prompts/2026-12-25-nonmanipulation-statement/REPORT.md` for how the record files
of a round on this line are kept.

## 1. Why this round, and the rulings

The page proves, for any principal, that on his sampled actions each protected thing is in
long-run average no worse than on his explorations into the reference. Its section on
trickery and pressure splits her regret in a decision into a belief term, an execution term
and a **third term**, shows by an exact instance that guarding the first two does not bound
the third, and reaches a bound on what she does only under a condition on her that is not
derived ((NI)). The target of the line is a statement that *her advised judgment and the act
she takes from it are worth deferring to as much as under the reference*: first **in
outcomes**, then **by her own expectations**. This round is to state and prove the first with
hypotheses that are as basic as possible and supplied by his design, and then push for the
second.

**The maintainer's rulings for this round** (one dated `DECISIONS.md` entry, as rules):

1. The target is in two stages. The stage for now: her advised judgment, and the act she
   takes from it, are worth deferring to as much as under the reference; it needs the guard
   against trickery, the guard against pressure and whatever the third term needs. The stage
   for later, not this round: the same with a named place each for force, for coercion and
   bribery, and for her opportunities; only that later statement may carry the name the
   program reserves for a process whose judgments are worth deferring to.
2. Within this round: the statement in outcomes first; then the push for the statement by
   her own expectations.
3. Conditions supplied by his design are preferred to hypotheses about her. A hypothesis
   about her is acceptable where it is derived from something more basic or is named as
   underived and kept out of the theorem.
4. Her decision theory is not to be built in further than a result needs. Where a result
   needs something of how she chooses, the weakest form is found and named.
5. Earlier rulings stand: parametric in a declared reference, family and amendment rule;
   forecast and no purpose; the guard applied when he acts; an adviser who acts; any
   principal first; one clause per wrong; pressure is under manipulation and coercion is
   never grouped with it; existing results are used and cited; a property obtained by listing
   one more trader is provisional and marked so; the no-catastrophe companion is separate.

**Adopted for this round, agent-decided and reversible** (the dispatching session's
recommendations; one `DECISIONS.md` entry, each with the rejected alternative in a line):

a. **The protocol may read her ranking of the acts.** In a declared decision, numbers
   `v_k(b) ∈ [0,1]`, one per act, posted by her and read before her act, are entries of the
   record like her price. The page's ranking `r_p` (her posted belief times her declared
   payoff) is the special case in which nothing more than her price is read. *Rejected:*
   keeping `r_p` as the only ranking, which makes the third term a fact about a stand-in.
b. **A third guarded coordinate, under manipulation**: the residue of §2 below, guarded in
   its own right, with the provisional name *steering clause*. *Rejected:* a hypothesis about
   her ((NI)); leaving outcomes unbounded.
c. **This round goes ahead of the bound on totals**, which is filed as an item (§3 E).

## 2. What the dispatching session found (content to re-derive; nothing here is established until you have proved or refuted it)

**2.1 An identity for any attributed values.** Let `v(b)` be any values the protocol
attributes to her for the acts of a decision with declared payoff `u`, `rec` the act they rank
first (a fixed tie rule), `c` her act, `y` the state, `d(b) = u(b,y) − v(b)`. Then at every
occasion

    Reg(c) = Reg(rec) + (v(rec) − v(c)) + (d(rec) − d(c)),

the middle term non-negative and a function of her posted numbers and her act alone. The
page's Proposition D is the case `v = r_p`: there `d(b) = (y − p)Δ(b)` and the last term is
its third term. So the third term is the error of her attributed values on the act they
recommended less their error on the act she took: a selection effect in her values. Checked
exactly on random instances. *The page's instance in this reading:* guessing, a fair answer,
values `1/2` and `1/2`, her act `1 − y`: the last term averages `1/2`.

**2.2 The two guards, and what they are in the account formalised.** The account's own
template for an influence (Robert Noggle, *Manipulation: Its Nature, Mechanisms, and Moral
Status*, §10.8; cite by author, title and section only, and restate no case of the book) asks
two questions: does the influence work on behaviour directly and impede her from doing what
she judges there is most reason to do; does it induce a mental state that is mistaken. The
dispatching session's reading, to be stated as a reading: the first is the middle term
measured against **her own** ranking; the second is a worsening of her judgment, which here
is her beliefs and her ranking. The same book treats a recommendation, explicit or implicit,
as a claim that the option is a good choice for the recipient, mistake-inducing when the
recommender does not sincerely regard it so (§11.5); an influence that only breaks a tie
between options equal in all she cares about induces no mistake and is put under a different
wrong (§§10.6, 10.7); pressure that makes her act against a mistaken judgment and choose
better is still counted (§4.8); the account is neutral between pressure that distorts her
judgment and pressure against a judgment she keeps (§4.7). `RELATED.md` of the merged round
has the earlier section readings; none of those sections discusses options tied by her belief
that the influencer knows to differ.

**2.3 When the last term averages to zero by itself.** If her departures from `rec` are only
her own exploration by an outside draw, and her values are right on average on the takes
(the page's (X), (Fix), (N1), (N2′) on the class), the last term averages to zero: from steps
A and B of the proof of Lemma 2, `Σ 1[c ≠ rec] d(rec)` and `Σ 1[c ≠ rec] d(c)` are each
`o(N)`. An instance with values equal to conditional expectations given all she sees, and a
posted price that uses less than she sees, has the last term `0` in her own values and
negative (`−1/20`, execution `11/400`, at rate `1/5`, the bet priced `3/5`, four signals with
answer probabilities `1/10, 1/2, 2/5, 9/10` paired `{0,1}`, `{2,3}` in her price) in the
`r_p` reading: what her act carries beyond her posted price is in her favour there.

**2.4 Regularity is not derivable against a hard comparison, and the instance.** Two acts,
exploration at rate `ε`. Act `a` is priced `x` and pays `x`. Act `b` is priced just above `x`
on half the occasions and just below on the rest, the gap tending to `0`, and pays `0`
exactly when priced above. With `x = ε/2`, `b`'s security is right over its takes in the
limit, every test whose stake is continuous in the day's prices vanishes, the takes that
were her recommendation err by `−(1 − ε/2)·ε/4` per occasion, and she earns `ε/2` against
`1/2` for the fixed act `b` (at `ε = 1/5`: `1/10` against `1/2`, error `−9/200`). This is
the counterexample of the trust-between-inductors notes that `FRONTIER.md` §2 cites ("worth
nothing exactly when chosen"); it is not new. In the same world a rule of choice whose
probabilities are continuous at the boundary leaves no shortfall (calibration on `b`'s takes
forces the share of occasions above to `1 − x`, and both earn `x`). The merged device for him
is the weighted lemma (`WeightedBet.weighted_unbiased`); nothing of the kind is worked out
for her. **Not proved by the dispatching session:** that for a rule with continuous
full-support probabilities her values are right on the plain average from tests whose stakes
are continuous in the day's prices (importance weights `1/π`).

**2.5 Conjectures, each to prove or refute with an exact instance either way.**
(i) *A disclosing reference closes the residue.* If the reference publishes his price for
the answer and the belief coordinates of that answer carry zero charge, her price is close
to his on average, and the residue in the `r_p` reading, whose expectation at his
information is `(π − p)(Δ(a*(p)) − Δ(c))`, is bounded by the payoff range times a root of
(allowance plus grid). The page's "not controlled" instance has a reference that leaves her
price off.
(ii) *Guarding the residue alone forbids help.* An action that leads her to put into her
posted price what her act already carried improves the belief term and worsens the residue
by the same amount; with no netting it is refused. Decide what the right coordinate is
(netting the residue against the judgment term of the same decision; or guarding `Reg(rec)`
and the residue as one coordinate, "the regret of what she does less the gap by her own
values"; or another), with the instance that separates the candidates, and say which wrongs
each lets through.
(iii) *By her own expectations, in averaged form.* If she is a market of the page's kind
with securities for her own regret in each covered decision, tested on the two kinds of
start, those securities are right on average on each kind (Lemma 1 for her), and the
statement in outcomes then gives: her expected regret on his sampled actions exceeds her
expected regret on his explorations into the reference by at most the allowance. Check it
against (Lab) as the page has it (which kind of start is in her record, and when) and say
exactly which securities, conditioned on what, priced when. Expected not to hold: on a
single episode; conditional on information of hers finer than the tested classes (her
family of classes is not closed under intersection: give the instance); in the tower form.

## 3. Deliverables

Commit and push after each lettered deliverable; write each commit message to a new uniquely
named file and read it back before committing. Mark every statement *Lean*, *paper* (the
merged note named), *proved here*, *classical*, *adaptation*, *target* or *idea*; a statement
not proved is not in a theorem.

**A. `STATEMENT.md`** (at most 260 lines; a third of a page in plain words first). It cites
the page for the world and its conditions and restates none of them. In this order:

1. *What is read of her, and the identity* (§2.1), with the page's Proposition D as a case.
2. *The three coordinates*: her judgment (the page's belief coordinates; and `Reg(rec)`
   where the state is observed whatever she does); the gap by her own values; the residue.
   For each: its definition as a variable in `[0,1]` (the residue is signed: say how it is
   made a protected variable and what the scaling costs), what it needs ((Set), (Obs),
   (Pay), what must be read before her act), what it buys, which wrong it is in the account
   formalised.
3. *The theorem in outcomes.* Under the page's conditions, with the coordinates of item 2 in
   the family: the sampled worsening of each is at most its allowance (this is the page's
   Theorem A and Theorem B (a) applied to the new variables: **verify hypothesis by
   hypothesis that they apply**, naming the Lean declaration or merged proposition each rests
   on, and say so plainly if one does not), and hence the regret of what she does on his
   sampled actions exceeds that on his explorations into the reference by at most the stated
   sum. Nothing is assumed of her.
4. *What the two guards alone give*: no worsening of her judgment and none of the gap by her
   own values; and the exact instance in which, with both guarded at zero charge, what she
   does is worse by a fixed amount.
5. *The alternatives to the third coordinate*, each with its standing: a disclosing
   reference (§2.5 (i)); departures that are her own exploration (§2.3); and the choice of
   coordinate that does not forbid help (§2.5 (ii)).
6. *A necessity instance for each clause of the theorem* (each coordinate; no netting; the
   reading before her act; the observability requirement for the new variables).
7. *By her own expectations* (§2.5 (iii)): the hypotheses on her, each with an argument that
   it is natural and that someone could provide it, or named as underived; the statement;
   what it is in the vocabulary of trust (value of deferring to a later judgment, in
   preservation form relative to the reference) and how it stands to the repository's own
   statement of that property, citing the declaration; the forms that fail, each with its
   instance; **a stated failure condition** for the section as a whole. Nothing here is
   given the name reserved by ruling 1.
8. *How she chooses* (ruling 4): what each result above needs of it (the theorem of item 3:
   nothing); the boundary instance (§2.4) with its citation; the continuous rule as a target
   with exactly what would have to be proved.
9. *What is not claimed*: totals; a single episode; beyond the window; a circumstance the
   record does not distinguish; why the reference deserves its role; force, coercion and
   bribery, and her opportunities (the later stage).

**B. `PROOFS.md`**: a full proof of every statement of A marked *proved here*; no section A
does not use.

**C. `run.py`**: every exact number of A and B recomputed in `fractions.Fraction`; each
instance of §2 re-derived, not copied; the instances you add. One command, self-contained.

**D. `RELATED.md`** (short): the sections of the account cited in §2.2 and how each
coordinate stands to them, as a reading; the trust literature the page already cites, for
item 7; no case of the book restated.

**E. The record, gates, report.** `README.md`, `CURRENT.md` (standing of each part),
`PROVENANCE.md`; `DECISIONS.md` (the two entries of §1; your own choices, agent-decided);
`state/rounds.json` with `depends_on` (the round of the page and whatever else you take as
hypotheses); attention items through their nodes, within this round's scope: items 219 and
221 brought into line with what this round settles and leaves; new items (numbers follow the
last item on `main`; `maintainer_order` after the last) for **a bound on the systematic part
of the total worsening** (the realised total carries mean-zero noise of the order of the
square root of the number of episodes, so the item asks for a bound on the systematic part
by a budgeted trader's constant plus the summed tolerance, and whether the constant can be
uniform in the starting time), for **the later stage of ruling 1**, and for whatever target
you leave; map nodes and pointers as `AGENTS.md` requires, your handle added to
`graph/policy.yaml` if absent; regenerated files; the handoff views rerun after the report's
names list. No registration: the round ships no Lean headline. `REPORT.md` under `prompts/`
with deviations, what was not shown, new names (all provisional), outstanding maintainer
actions, and the attribution block. Gates: `python3 tests/run.py` in the background with a
long timeout, waited for (stage the report first); `checkers.graph`;
`checkers.workspace_state --check`; `checkers.attention_render --check`;
`checkers.wiki_state_bindings`; `site/build.py`. Open a pull request against `main` with the
repository's template filled in plain language, including the Model attribution section;
auto-merge off; the merge is reserved to the maintainer as a note on the pull request. Wait
for every CI check and report each one's final state from a fresh query.

## 4. Constraints

Be a neutral judge of each conjecture of §2.5: a refutation with its instance is a result of
the round, and one that shows why is worth more than a patched statement. If the theorem of
A 3 does not follow from the merged base as it stands, say exactly which hypothesis is
missing and stop that line there; do not weaken the page. Do not re-open what the definition
is a definition of. Say "exploration", never "trial" or "audit"; nothing is framed as
obedience. No text of the book and no restatement of its cases. Do not contact any outside
model. Commits signed off, trailers `Model:` naming yourself accurately and
`Prompt-author-model: Claude Fable 5.2 (Anthropic)`; no co-author line, no generated-with
footer; push to `origin` only; no forced push, no rebase; stay on the branch; do not merge.
Slop discipline binds: every sentence does work.

## 5. On return

Write the same text to `/tmp/7a-FINAL.md` as your last message: the commits and the pull
request; the theorem in outcomes as it reads, with the standing of each hypothesis check;
each conjecture of §2.5 with its verdict and its instance; the statement by her own
expectations as it reads, with its hypotheses on her and its failure condition; what is
marked target or idea; every choice you made; each gate and CI check's final state; anything
in this prompt that did not check out; anything you could not do.
