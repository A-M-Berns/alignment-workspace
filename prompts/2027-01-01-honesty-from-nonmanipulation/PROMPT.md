# Honesty from non-manipulation, and usefulness, between two bounded reasoners

Dispatched 2027-01-01 by the maintainer through a Claude Fable 5.2 session, which wrote this
prompt. You are the executor, on the branch `round/2027-01-01-honesty-from-nonmanipulation`,
cut from `main` at `b35e7ad9`. **A research round: proofs on paper with exact checks, and
Lean for the finite core.** Read `AGENTS.md` first; it binds you. Write scope: a new round
directory `projects/normativity/legitimacy/rounds/2027-01-01-honesty-from-nonmanipulation/`;
this directory under `prompts/`; a new Lean file under `lean/Workspace/Deference/Contrib/`
with its registry entry; the record files a round touches. No file of another round is
edited.

Read, in this order: `python3 -m checkers.workspace_state --json`; the merged core
`projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement/STATEMENT.md`
("the page") with its `PROOFS.md` and `RELATED.md`; the merged
`…/2026-12-30-advised-judgment-and-act/STATEMENT.md` ("the split page") with its `PROOFS.md`
§§10, 12 to 16; the merged notes those cite where you use them; the pinned library's
statements (not proofs) in `LogicalInduction/Properties/` for calibration and recurring
unbiasedness, learning pseudorandom frequencies, conditioning, self-trust and no expected net
update, and `LogicalInduction/Framework/Efficiency.lean`; the Lean statements of the
lexical protected-authority result of the deference line (find it through the claims
registry) for §3 A.

## 1. Why, and the rulings

The merged results say that an adviser who takes only actions he forecasts to be no worse
for the principal than a reference does her no systematic harm relative to it, and that no
objective defined on the principal alone is free of an incentive to manipulate. The
maintainer judges a comparison with a declared reference weak as an account of manipulation
and as safety, and asks for this structure instead:

**The maintainer's rulings for this round** (one dated `DECISIONS.md` entry, as rules):

1. **The framing**, which is mathematically elementary and is to be stated cleanly: no
   objective specified only in terms of the principal (her approval, her choices, her
   beliefs, her results) is inherently non-manipulative; an agent can be made to value
   non-manipulation inherently by an objective over his own conduct, in the way the
   deference line needed an inherent value on respect for authority and not one derived
   from his beliefs. The definition of manipulation is rooted in the mistake account (Robert
   Noggle, *Manipulation: Its Nature, Mechanisms, and Moral Status*; cite by author, title
   and section only; restate no case of the book).
2. **One baseline: he does nothing.** Exactly: every occasion is eligible; an outside draw
   at a fixed positive rate replaces whatever he would have done by nothing; she is told,
   before her view is read, that this blank was the draw's; the baseline for an occasion is
   her judgment on it under that marked blank. **His own choice to stay silent is an action,
   assessed like a message.** No second baseline is introduced. Candour is to be **proved**
   as a consequence of non-manipulation, in whatever form it holds.
3. **The main theorem: non-manipulation implies honesty**, in both versions: she has no news
   of the answer but through him; she has information of her own.
4. **Usefulness**: square non-manipulation with usefulness by negative results, each with
   the next-best positive result beside it. The worry to answer is that the agent is
   constrained to do nothing.
5. **The two parties are logical inductors relative to different classes of traders**
   ("efficient" is polynomial for her and a larger class for him, or whatever form works).
   The existence of such a pair with the separation a statement needs may be a named
   hypothesis; do not go deep into a construction that looks impossible: say what blocks it
   and stop. The idea is called "relative to a trader class".
6. **Pressure stays accounted for** through the merged coordinates; no new theory of it.
7. **Every hypothesis is a clear, justifiable, intelligible condition** argued to be met in
   practice or by the design of the adviser, or is named underived and kept out of the
   theorem.
8. **Lean wherever it is easy and valuable.**
9. The rate of the blank is any constant in `(0,1)`, however small; a vanishing rate is a
   remark with what it costs.

## 2. What the dispatching session has (content to re-derive; nothing here is established until you have proved or refuted it)

These were worked on paper by the dispatching session and checked against an outside
consultation; two of the session's claims in that exchange were false, so judge each
neutrally. Notation: on an occasion he holds a probability `X ∈ [0,1]` of a yes-or-no
answer; `r` is her price under the marked blank; `Q` her price after his conduct; the
decisions are the bets at every threshold taken from her price (the page's belief
coordinates, with their grid).

**2.1 The charge.** For conduct that moves her price from `a` to `b > a`, by his forecast
the worsening summed over thresholds with no netting is `c = ∫_{t∈(a,b), t>X} (t − X) dt =
½[(b − X)₊² − (a − X)₊²]`: zero iff `X ≥ b`; symmetric for a downward move. "No decision
worse" is: her price moves toward his probability and not past it. For a finite state space
and all finite decision problems: no decision is worse under his distribution `p` iff her
distribution lies on the segment from the baseline's to `p`.

**2.2 Honesty (static form).** On a class of occasions where her price under the blank is
`a`, her price after his conduct is `b ≠ a`, and the mean of `X` over the class is `b`
(she is calibrated on the class and so is he): zero charge on (almost) every occasion of the
class forces `X = b` on (almost) all of it. *A one-sided quantity with mean zero is zero.*
With mean charge at most `α` and `Δ = |b − a|`: `E|X − b| ≤ 2√(2α)` if `α ≤ Δ²/2`, and
`≤ 2α/Δ + Δ` otherwise (the charge is an increasing convex function of `(b − X)₊`; Jensen);
there is a sharp two-point bound using `X ≤ 1`. *Cautions:* with prices that vary by
occasion the calibration is needed on the classes selected by the direction of the move,
not only on the message class; a vanishing average charge does not give the conclusion if
the move vanishes too (`b = 1/2`, `a_k → 1/2`, `X_k` alternating `0, 1`); the conclusion is
in mean or density, not at every occasion.

**2.3 Silence, selection and order.** Because his chosen silence is assessed and the
baseline is the marked blank, 2.2 applies to every feature of his conduct that she can
recognise (a message, a chosen silence, its timing, what he mentions): **each either leaves
her at the blank's price or has his probability equal to her resulting price.** *Instance:*
he knows the answer, the prior is `1/2`; he says "bad" on half the bad occasions and chooses
silence otherwise: her price on chosen silence is `2/3`, and a bad occasion in it carries
charge `∫_{1/2}^{2/3} t dt = 7/72`. So selective withholding that makes silence reassuring
is charged. *Conjectured characterisation:* the laws of her price a guarded adviser can
induce (zero tolerance, no news of hers) are `s(x)μ(dx) + w·δ_r` with the unrevealed
remainder **mean-neutral** (its mean equal to the blank's price `r`). *The finite-alphabet
obstruction:* if `μ` has no atoms and his messages are finitely many, no conduct of positive
probability moves her at zero tolerance.

**2.4 Her own information.** `I`, `J` independent fair bits, the answer `I xor J`; he sees
`I`, she sees `J`; both start at `1/2`; he sends `I`; she then knows the answer. Her loss
falls from `1/8` to `0`, and her price (`0` or `1`) never equals his probability `1/2`. So
the scalar form of 2.1 and 2.2 is for the case that she has no news but through him; the
general guard is on his forecast of her loss, and the natural conclusion is agreement with
the probability given their combined information.

**2.5 Usefulness.** (a) Obstruction 2.3; with a tolerance of the order of the square of the
grid, stating his price on the grid is admitted and 2.2 puts her within its bound of his
belief. (b) *Forthcomingness is not implied*: constant chosen silence is admitted; an
adviser indifferent to her beliefs is useless and harmless. (c) *Conjecture (no selective
silence, hence disclosure):* for an adviser who chooses occasion by occasion and gains when
her price is higher, types above the blank's price speak; a chosen-silence cell of lower
types has a price below the blank's and is then charged for its own upper types, who must
speak; characterise the outcomes that are stable, and say when the result is full
disclosure up to the tolerance. An online form that assumes no equilibrium: if on spoken
occasions `Q = X`, on silent ones `X ≤ Q`, and both are calibrated on silence, then the
average of `|Q − X|` tends to `0`. (d) *What the guard forgoes:* help that works by
worsening some judgment of hers; and the value of persuasion: with `X` the answer itself at
prior `1/2`, his payoff `−(q − 1/4)²(q − 3/4)²` is `0` under the signal with posteriors
`1/4, 3/4` and strictly negative for every guarded policy. (e) *A learning adviser may never
try the truthful message*: a target, with its failure condition. (f) The blank's rate is
given up.

**2.6 The forecaster and the chooser.** If his forecasts are calibrated on the occasions
selected by every rule of a class, a chooser each of whose action indicators is in the class
has no persistent under-forecast of harm on what he chooses; a computable chooser outside
the class can have under-forecast `1/2` at every occasion (a sequence built against a
weighted mixture of betting processes, one per rule and rational stake, is of limiting
frequency `1/2` along every rule of the class).

**2.7 Not to claim** (each was a claim of the dispatching session that did not survive): a
bound on total harm from the complexity of a pattern; that her trust in her own later
judgment certifies anything about him; that the whole value of persuasion survives through
silence.

## 3. Deliverables

Commit and push after each lettered deliverable; write each commit message to a new uniquely
named file and read it back before committing. Mark every statement *Lean*, *paper* (the
merged note named), *proved here*, *classical*, *adaptation*, *target*. A statement not
proved is not in a theorem. A refutation with the instance that shows why is a result.

**A. `STATEMENT.md`** (at most 350 lines; half a page in plain words first, readable with no
knowledge of this repository). In this order:

1. *The setting and the one baseline* (ruling 2), with the design conditions it needs (every
   occasion eligible; the marking; the order within an occasion) each with its instance of
   what fails without it; what "nothing" is for an adviser who acts.
2. *The framing* (ruling 1): (i) no objective on the principal alone is inherently
   non-manipulative (the split page's Propositions Ch (c) and G, cited, with their
   qualifications); (ii) a lexical objective over his own conduct is, with the two conditions
   it needs: that the priority is lexical (the instance in which any finite weight fails)
   and that the chooser cannot bend the forecasts (2.6, stated as a proposition with its
   converse); (iii) the parallel with the protected-authority result, stated precisely from
   its Lean declaration, and what stacking the two would have to show (a target).
3. *The hypotheses*, one table: what each says plainly; who supplies it; the argument it can
   be met, or *underived*; the instance without it.
4. **Theorem H (honesty), no news of hers**: the static statement with the bound (2.1, 2.2),
   then the statement for the two reasoners: on every class of his conduct that she
   recognises and that moves her from the blank's price by at least `Δ`, the average of
   `|X − Q|` is in the limit at most the bound. Say exactly which calibration each side
   needs, on which classes (including the direction of the move), and how each is obtained:
   a named theorem of the library, a merged lemma, or a named hypothesis. The finite-state
   form.
5. **Theorem H′, her own information** (2.4): the correct guard, the statement, its proof or
   the exact point where it stops, and the instance that separates it from Theorem H.
6. *Silence, selection and order* (2.3): the corollary for chosen silence; the instance; the
   characterisation of inducible laws proved or corrected; what is **not** covered, each
   with an instance (a feature her traders do not recognise; attention moved between
   questions; pressure).
7. *What is proved and what is not*: honesty, yes; forthcomingness, no.
8. **Usefulness** (ruling 4): one table of negative results, each with the next-best
   positive result beside it and the standing of both; then the statements (2.5 (a) to
   (f)), each proved, corrected or refuted.
9. *Relative to a trader class* (ruling 5): what each result uses of the asymmetry; the
   hypothesis on the pair stated once; what the library's construction gives for a class
   larger than the polynomial one and what it does not (report, do not build).
10. *Pressure* (ruling 6): one paragraph placing the merged gap coordinate beside Theorem H.
11. *The blank's rate* (ruling 9): the constant case; the weighted form for a vanishing
    rate; the instance in which the plain form fails without stability of the base rate.
12. *What is not claimed*, including 2.7.

**B. `PROOFS.md`**: a full proof of every statement of A marked *proved here*.

**C. `run.py`**: every exact number recomputed in `fractions.Fraction`; each instance of §2
re-derived, not copied; exhaustive or randomised exact tests of the charge identity, the
zero-charge statement and the bound.

**D. Lean** (ruling 8): in a new file `lean/Workspace/Deference/Contrib/HonestyFromNonManipulation.lean`
(name provisional), the finite core: for finitely many occasions with weights, his
probabilities `X_i ∈ [0,1]` of weighted mean `b`, and a baseline `a < b`: the charge
identity; zero total charge implies `X_i = b` on every occasion of positive weight; and, if
it is within reach without heavy machinery, the bound on the weighted mean of `|X_i − b|`.
Sorry-free, `#print axioms` on each, a non-vacuity witness, the axioms the allowed three.
File an attention item for it within this round's scope and register the headline as
`lean-proved` against that item. Never call `lake`: use
`~/.claude/scripts/safe-lake.sh build <target>` after
`~/.claude/scripts/resource-guard.sh wait 1800`. If Lean does not close in reasonable
effort, ship what closes, say what did not, and register only what is proved.

**E. `RELATED.md`**: the sections of the mistake account that the definition and Theorem H
stand to (as readings); the literature on strategic information transmission, verifiable
disclosure and its unravelling, persuasion with commitment, comparison of experiments, and
deception defined by moving a belief away from the truth, each with how Theorem H and 2.3
differ from it. **Cite a work only where a merged `RELATED.md` already verifies the citation
or you open the source in this round; otherwise state the content and say the label is
unverified.**

**F. The record, gates, report.** As in the `PROMPT.md` of
`prompts/2026-12-30-advised-judgment-and-act/`, §3 E: `README.md`, `CURRENT.md`,
`PROVENANCE.md`; `DECISIONS.md` (the entry of §1; your choices, agent-decided);
`state/rounds.json` with `depends_on`; attention items through their nodes (the Lean item;
one for each target you leave; items 219, 221, 224 brought into line where this round
bears on them); map nodes and pointers; regenerated files; `REPORT.md` under `prompts/`
with deviations, what was not shown, new names (all provisional), outstanding maintainer
actions, attribution. Gates: `python3 tests/run.py` and `python3 tests/audit_axioms.py` in
the background with long timeouts, waited for (stage the report first); `checkers.graph`;
`checkers.workspace_state --check`; `checkers.attention_render --check`;
`checkers.wiki_state_bindings`; `site/build.py`. Open a pull request against `main` with the
template filled in plain language, including the Model attribution section; auto-merge off;
the merge reserved to the maintainer as a note on it. Wait for every CI check and report
each one's final state from a fresh query.

## 4. Constraints

Be a neutral judge of every claim of §2. Do not weaken a merged page. Say "exploration",
never "trial" or "audit"; nothing is framed as obedience; "relative to a trader class".
Nothing is given the name the program reserves for a process whose judgments are worth
deferring to. No text of the book and no restatement of its cases. Do not contact any
outside model. Commits signed off, trailers `Model:` naming yourself accurately and
`Prompt-author-model: Claude Fable 5.2 (Anthropic)`; no co-author line, no generated-with
footer; push to `origin` only; no forced push, no rebase; stay on the branch; do not merge.
Slop discipline binds.

## 5. On return

Write the same text to `/tmp/r164-FINAL.md` as your last message: the commits and the pull
request; Theorems H and H′ as they read, with how each calibration claim is obtained; the
corollary on silence and the characterisation; the usefulness table with each entry's
verdict and instance; what was proved in Lean and registered; the hypotheses that remain
underived; what is target; every choice you made; each gate and CI check's final state;
anything in this prompt that did not check out; anything you could not do.
