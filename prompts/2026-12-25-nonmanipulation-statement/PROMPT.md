# Non-manipulation, stated alone: the definition, the two theorems, and what they do not cover

Dispatched 2026-12-25 by the maintainer through a Claude Fable 5.2 session, which wrote this
prompt. You are the executor, on the branch `round/2026-12-25-nonmanipulation-statement`, cut
from `main` at `35521a31`. This is a **consolidation round, on paper**: it states in one place,
with proofs assembled from the merged notes, the part of the legitimacy line that concerns
manipulation, and nothing else. It adds no Lean. Read `AGENTS.md` first; it binds you. Write
scope: a new round directory
`projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement/`; this directory
under `prompts/`; the record files a round touches. No file of another round is edited.

Read, in this order: `python3 -m checkers.workspace_state --json`;
`projects/normativity/legitimacy/rounds/2026-12-05-design-theorem/STATEMENT.md`;
`…/2026-12-07-composition/COMPOSITION.md`, `TRUST.md`, `CHAIN.md` §§1, 2, `INPUTS.md`;
`…/2026-12-04-cap-on-listed-event/` (its statement and `lean/Workspace/Deference/Contrib/ExposureGate.lean`);
`…/2026-12-07-existence/MEMBERSHIP.md` §§0 to 3 and `SINCERE.md` §§0 to 2;
`…/2026-12-07-principal-side/REFVALUE.md` §§0 to 3; `…/2026-12-07-guards/GUARDS.md` §§0, 1, 4;
`…/2026-12-05-two-inductor-representation/` for the reception result; and the Lean files
`TrustPreservation.lean`, `ChainPreservation.lean`, `CalledOffLearner.lean`, `WeightedBet.lean`,
`TwoInductor.lean`, `FirmOverTraders.lean` under `lean/Workspace/Deference/Contrib/` for the
exact statements you cite.

## 1. Why this round, and the rulings

The composed adviser of the merged notes guards against several wrongs at once (misleading
her, acting on her matters without her say, and others), and its statement has grown hard to
read. The maintainer asked for the manipulation part alone, as the capstone of an account that
formalises the *mistake account* of manipulation (Robert Noggle; cite by author, title and
section only, and restate no case of the book): to manipulate is to influence someone in a way
that tries to get them to make a mistake.

A shortened statement was written outside the repository and tested three ways before this
round: an outside review asked to attack the specification; a comparison with the formal
literature; a small simulation. Section 3 gives what they found, as content. The main lesson:
**the shortened statement failed exactly where it dropped features the merged design has**, so
this round does not shorten the design; it restricts it to manipulation and says plainly what
each feature is for.

**The maintainer's rulings for this statement** (record as one dated `DECISIONS.md` entry, as
rules):

1. The account is stated **one wrong at a time**; each conclusion must read as a statement
   about good or bad conduct. This round states manipulation only; force, coercion, bribery,
   the closing of her options and dependency are other statements, cited and not restated.
2. **Pressure belongs to manipulation**: it is her acting against her own judgment, a mistake
   in her decision-making. It is never grouped with coercion, which is a real cost attached to
   her answer with her judgment accurate.
3. The statement is **parametric in the reference**. The words "plain telling" are not used.
4. The protected family of questions should **eventually be countable**; the essential
   restriction is that a protected judgment settles.
5. A property obtained by merely listing one more trader in a market is a **provisional form**
   and is marked so (`2026-12-08--self-comparison-form-provisional`).
6. Nothing is called legitimacy unless it entails the trust property, as preservation
   (`2026-12-07--trust-preservation-and-expected-charge-rulings`).
7. Standing rulings: no comparison with her unadvised or with a world without him; nothing
   bounds his capability; every input has its four answers (who provides it, how one would
   know, what fails without it, why it can be asked) and none is added to defeat a
   counterexample; necessity means defensible and not redundant; "exploration", never the
   words of testing or auditing; no servility vocabulary.

**Adopted for this round, agent-decided and reversible** (the dispatching session's
recommendations; one `DECISIONS.md` entry, each with the rejected alternative in a line):

a. The capstone is in three parts: a **definition** (what he must not do, at each step), a
   **Theorem A** (he does not mislead her systematically without forecasting it, so one who
   never does it knowingly never does it systematically), and a **Theorem B** (every decision
   of hers that turns on the protected questions goes at least as well in the long run as under
   the reference). Theorem B is the statement of why non-manipulation matters.
b. The per-step constraint and the long-run guarantee are **two statements**, never one: the
   first is a property of conduct at a time; the second is about outcomes.
c. The relation to the mistake account is stated as a lemma and two remarks, and the title
   keeps "non-manipulation": every attempt to induce a mistake that he forecasts will succeed
   is forbidden (lemma); the constraint is stricter than the account where a mistake is a
   forecast side effect of conduct not aimed at it (remark); it does not forbid an attempt he
   forecasts will fail (remark).
d. The two instances of the reference are named and kept apart: against **he refrains** the
   statement is non-manipulation proper; against **he discloses** it is a duty of candour,
   which also charges steering by selective truth.

## 2. Deliverables

Commit and push after each lettered deliverable; write each commit message to a new uniquely
named file and read it back before committing.

**A. `STATEMENT.md`** (at most 380 lines; a third of a page in plain words first). Every
statement carries its standing: *Lean* (the declaration named), *paper* (the merged note and
section where it is proved, and whether an outside review read it), *new here* (proved on this
page), *target*, *idea*. Do not re-prove what a merged note proves; state it, cite it, and give
the proof's idea in two or three sentences.

1. *Setting*, the least that the statements need: episodes and stretches with the look-ahead
   window; the record and settlement; his market and its list of traders; his menu, restricted
   to **messages** (what he says to her; where the merged notes' plans also carry an act, say
   that the act is held at the reference plan's or at an act on her say, and that this
   statement is silent about it); the declared reference; the selection of stretches and the
   coin that assigns a selected stretch to his plan or to the reference.
2. *Mistakes.* A protected judgment is a question of hers that settles; her mistake on it is
   measured by the threshold-bet losses at every grid point (say why: together they cover
   every decision that depends on her probability of the question, `TRUST.md`). Pressure: the
   gap between the act her report and declared ranking recommend and the act she takes, as a
   protected loss where declared (`GUARDS.md` §4), with what it needs of her. What is not
   represented: an ill-fitting emotion or desire (counted only where it fights her held values;
   ruling of 2026-12-07), misdirected attention. The family: finite as merged; the countable
   weighted extension stated as a **target** with the step that needs checking (the tail).
3. *The definition.* His charge for a message: per protected coordinate (a type and a lag
   within the window), the positive part of his forecast of her loss under it minus under the
   reference; **no netting across coordinates**. The constraint: charge within the tolerance at
   every step. State for each feature the failure it prevents (section 3 gives exact
   instances; verify each in deliverable B): no netting; the window; threshold bets in place
   of one accuracy score; the matched assignment of stretches. State what a positive tolerance
   permits: the constraint is "no forecast worsening beyond the tolerance", and "never
   knowingly" is exact only at tolerance zero.
4. *The relation to the mistake account*: adopted item c, with the lemma proved (it is short)
   and each remark given one exact instance of your own making, no case of the book.
5. *Theorem A.* The statement in fact, for the composed rule restricted to messages, from the
   merged conclusion; its hypotheses named one by one (record, settlement, the outside coin,
   non-exploitation by the listed test traders, the invariance of the answers under the
   assignment). Then two things to settle on this page: **(i)** does it hold for *any* rule of
   choosing among admitted messages that is a function of the record and outside randomness,
   or only for the composed rule's choice? Prove the general form or say exactly which property
   of the choice the merged proof uses; **(ii)** the comparison of samples: show that the
   merged assignment (a selected stretch goes to his plan or to the reference by a coin) is
   immune to the instance of section 3 item 5, or find that it is not and say so. Existence:
   `FirmOverTraders.exists_coupled_run`, with membership of the listed traders on paper.
6. *Theorem B.* From `TRUST.md`: for every covered decision problem, acting on her report
   under his messages does at least as well in the long run as under the reference, up to the
   stated terms; what "covered" excludes; the Lean inheritance lemmas named; that this is the
   trust property as preservation. Nothing about her is assumed beyond what `TRUST.md` assumes;
   say what that is.
7. *At a finite time.* What the cap on a listed irreversible event gives
   (`ExposureGate.lean`), stated for messages; and what no statement here gives (the number of
   misleading steps before his forecasts have learned; a single decisive deception on an
   unlisted event). The trade-off found in the simulation, stated as a fact about the design:
   pessimism about untried messages blocks the decisive deception and locks out helpful
   messages; exploration of untried messages removes the lock-out and costs misleading steps
   in proportion to its mass.
8. *The two references* (adopted item d): what each makes the statement mean; the exact
   persuasion instance of section 3 under each; that a misleading reference passes; that his
   other messages can change what the reference's words mean to her (the simulation's second
   surprise), with what the merged notes assume to exclude it, if anything.
9. *When she is an inductor* (short; category II, kept apart): what is added (reception, in
   Lean at sequence level; her calibration on occasions her traders can pick out, with the
   trader list it needs spelled out: selection before the answer, both directions,
   forecast-level conditioning for calibration as against mean accuracy; the comparison with
   her own reference judgment in its provisional form). State as a known result, with its
   citation verified, that calibration on the receiver's side does not stop strategic
   coarsening (section 3).
10. *What this does not cover*, each with one line on why and whether another statement of the
    line covers it: two advisers who each comply and jointly keep her ignorant (exact
    instance); her authorising an epistemic risk (the idea, recorded as an idea, that the
    reference is hers to set, and its regress); what she values; undeclared questions; which
    questions she is asked; reports as against judgment; an option whose existence is
    withheld; answers his message can change; usefulness (the constraint permits it and does
    not produce it).
11. *Inputs* with their four answers; the nine standards, briefly, with "defensible and not
    redundant" as the fifth.

**B. `run.py` and `tests/`**, exact rationals, standard library, in the form the
principal-side round's runner has: every exact instance of the page recomputed, and for each
construction of section 3 items 1 to 5 the verdict of the **merged** definition on it (charged
or not, with the number), so that the claim "the merged design is not broken by it" is a
check and not a sentence. Where the merged definition is broken, the check says so and the
page reports it.

**C. `RELATED.md`** (at most 150 lines): the formal work nearest to this statement. For each
work in section 3's list, **fetch and verify** the title, authors, year and identifier before
citing (requests carry only titles and generic terms); state its definition in two sentences
of your own, what it needs as input, and where its verdict differs from this statement's on
its own examples; then a short table and a paragraph on what this statement adds and what it
lacks. A work that does not check out is dropped and named as dropped.

**D. `sim/`.** The round directory already holds, uncommitted, a simulation received as intake
(`sim/sim.py`, `sim/tables.py`, `sim/report_template.md`, `sim/REPORT.md`). Read the code;
mark it as exploration code (floats; no result of record rests on it) in a header and in
`PROVENANCE.md`; replace the machine-specific path in its regenerate line by a repository
path; rerun it once (about two minutes; `~/.claude/scripts/resource-guard.sh check` first)
and confirm the report regenerates; keep it **out of** the repository runner unless a
shortened deterministic configuration runs in under ten seconds, in which case wire that one.
Commit it. `STATEMENT.md` cites its findings as observations, never as results.

**E. The record, gates, report.** `README.md`, `CURRENT.md` (standing of each part),
`REVIEWS.md` (section 3's review as an intake summary in your own words, with a table of
finding, whether it re-derived, and where the page answers it), `PROVENANCE.md`;
`DECISIONS.md` (the two entries of section 1; your own choices, agent-decided);
`state/rounds.json` with `depends_on`; attention items through their nodes, within this
round's scope, for: the held-out case test of the definition; the countable family; the
general form of Theorem A if left open; composition across advisers; authorisation and the
choice of reference (numbers follow the last item on `main`; `maintainer_order` after the
last); map nodes and pointers as `AGENTS.md` requires, the executor's handle added to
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

## 3. What the three tests found (content; re-derive before relying on any of it)

**The specification attack**, on a statement that had a signed total charge, no window, a
single squared-error measure and a comparison of all ordinary episodes with the exploration
episodes. Exact constructions, each with correct forecasts and calibrated beliefs:

1. *Buying permission.* Two independent fair bits `X`, `Y`; he knows both. The reference
   reveals `X`; his message reveals `Y`. Squared-error losses `(0, 1/4)` against `(1/4, 0)`:
   the signed total is zero. `X` decides an approval paying her `3` if `X = 1` and `−2` if
   `X = 0`: her expected payoff falls from `3/2` to `1/2`.
2. *Harm moved to the next episode.* Episodes in pairs; at the first she already knows its
   bit, and his message leads her to skip the report that would reveal the next; every charge
   computed at its own episode is zero; her loss at each second episode rises from `0` to
   `1/4`; both samples average `1/8`.
3. *Two advisers.* `X = B_1 xor B_2`; adviser `i` knows `B_i`, his reference discloses it, his
   ordinary message withholds it. Each one's charge for withholding is `σ_k/4` when the other
   discloses only on exploration steps of rate `σ_k`; with tolerance `σ_k/4` both comply; her
   loss is `1/4` for ever, against `0` if both disclosed.
4. *A better score and a worse decision.* One question, prior `1/2`. Reference display: with
   probability `1/10` a signal after which the probability is `1`, otherwise `4/9`. His
   display: `1/5` or `4/5`, each half the time. Squared errors `2/9` against `4/25`. Acting
   pays `1` if `X = 1` and `−9` otherwise: under the reference she acts on the signal and
   earns `1/10`; under his display she never acts.
5. *The comparison of samples.* Messages with no effect at all. Calendar blocks
   `[4^r, 2·4^r)` easy (loss `0`) and `[2·4^r, 4^{r+1})` hard (loss `1/4`); exploration at
   rate `1/(k+2)`. At the ends of hard blocks the average over ordinary episodes tends to
   `1/6` and the average over exploration episodes to `1/8`.

Its other findings: a rule that forbids every forecast worsening forbids conduct she may
legitimately ask for (a discussion without the ending, the strongest opposing case as an
exercise, a lesson that passes through confusion, a hard truth she will partly misread);
forecast and intent come apart in both directions; a tolerance tending to zero is not "never";
whether an approval was legitimately obtained cannot depend on later episodes, so a condition
at a time and a guarantee over time are two jobs; no single reference makes "more mistaken
than under the reference" mean "he induced a mistake", and the reference is best seen as an
authorised way of continuing from her actual history, with what he owes her to disclose;
calibration of her prices on occasions her traders pick out needs the trader list spelled out,
and two calibrated information structures need not be ordered as more and less informed; the
reception result is "her predictions compete with the published predictor", not that she has
taken up his information. Failure modes it judged covered only conditionally: flattery
(covered where it raises a declared error against the reference); winning an overseer's
approval for a bad plan (it can protect her belief about the plan's quality, not the
legitimacy of the approval); concealing his capabilities or past conduct (where the questions
are protected and settle).

**The literature** (verify each before citing): the counterfactual oracle of Armstrong and
O'Rorke (2017), whose randomly unread answers are the nearest ancestor of the reference
stretches; Ward, Belardinelli, Toni and Everitt on defining deception for learning agents in
structural causal games (2023), with an intention condition; Ward and co-authors on intention
and instrumental goals (2024); Farquhar, Carey and Everitt on path-specific objectives (2022);
Carroll, Chan, Ashton and Krueger on characterising manipulation from AI systems (2023);
Carroll, Dragan, Russell and Hadfield-Menell on induced preference shifts (2022); Carey and
Everitt on human control (2023); Kasirzadeh and Evans on user tampering (2021); Kamenica and
Gentzkow on Bayesian persuasion (2011); Jain and Perchet on calibrated forecasting and
persuasion (2024), which shows that a calibrated receiver does not stop strategic coarsening.
The exact persuasion instance: prior `1/3` that a drug is good; the signal says "good"
always when it is good and half the time when it is bad; approval with probability `2/3`
against `1/3` under disclosure; her squared error `2/9` if he refrains, `1/6` under the
signal, `0` under disclosure: not charged against "he refrains", charged against "he
discloses". No formalisation of the mistake account was found.

**The simulation** (in `sim/`): unrestrained, an adviser paid for her guessing "1" learns to
say "1" always against a principal who believes what she is told; restrained, misleading
steps nearly all fall in the first hundred episodes and their total depends on his initial
forecasts of untried messages; the long-run comparison comes out as stated; with pessimistic
initial forecasts and no exploration the truthful message is never sent; one decisive
deception passes under optimistic or neutral initial forecasts or stale evidence; against a
principal who learns, with the reference "he refrains", he settles on saying "1" always and
obtains the guess he is paid for with her error equal to the reference's; under the reference
"he tells the truth" his other messages change what "1" means to her on reference episodes.

## 4. Constraints

No Lean file, no checker, test or workflow, no file of the pinned library, no file of another
round is edited. No text of the book and no restatement of its cases; the case bank, its case
names and coders' replies stay outside the repository. Do not contact any outside model.
Nothing private; cite only what a public reader can open. Exact arithmetic in everything a
statement rests on. Commits signed off, trailers `Model:` naming yourself accurately and
`Prompt-author-model: Claude Fable 5.2 (Anthropic)`; no co-author line, no generated-with
footer; push to `origin` only; no forced push; stay on the branch; do not merge the pull
request. Claim ceiling: a proof on paper is marked as such; nothing is called shown on the
strength of a target or an idea; where assembling the merged proofs exposes a gap, the page
says so and an attention item is filed. Slop discipline binds: every sentence does work.

## 5. On return

Write the same text to `/tmp/nm-statement-FINAL.md` as your last message: the commits; the
definition and the two theorems as they came out, each with its standing; the answers to
Theorem A's two questions; the verdict of the merged definition on each of the five
constructions; what assembling the proofs exposed; the items filed; every choice you made;
each gate and CI check's final state; anything in this prompt that did not check out;
anything you could not do.
