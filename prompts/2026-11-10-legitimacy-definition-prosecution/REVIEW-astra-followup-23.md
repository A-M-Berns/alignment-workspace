# External review — twenty-third follow-up

On 2026-11-29, 2 lines of this file that restated a case of Noggle, *Manipulation: Its Nature, Mechanisms, and Moral Status* (2025) were each replaced in place by a bracketed note naming the section; `DECISIONS.md`, `2026-11-29--restated-cases-replaced`.

Two outside replies of this line, each a brief followed by its reply: the sixteenth review
(26 November 2026), of the Lean statement of the three sentences and the connecting theorem; and
a consultation (27 November 2026) on what safety mathematics the statement against plain telling
can support, which is the twenty-first brief of the series and not a review of a proof.
Everything between a `begin` and an `end` marker is one file, verbatim; none contains a local
filesystem path, so nothing is replaced. The `##` headings that name the two, and the markers,
are not the reviewer's.

**Access conditions**, as the dispatch of this follow-up gives them for the consultation
(`PROMPT-followup-23.md` §1): a fresh session in an empty folder, read-only, with no project
context. It gives none for the sixteenth review. No log of either run was kept, so the conditions
are on the dispatch's word, and the reviewer's model is unrecorded; this file's name follows the
series. Each brief tells the reviewer to run no command, read no other file and not search the
web.

## What was checked

*Kernel*: a theorem of `lean/Workspace/Deference/Contrib/LegitimacyReward.lean`, built in this
round. *Read*: by reading the reply against the file it speaks of. *Model*: a line of
`account/SETTING_OVER_TIME.md` in the round directory, recomputed by the round's runner. Each
check is the executor's; none was put to a reviewer again.

### The consultation: its claims about the corrigibility result

The result is `lean/Workspace/Deference/Contrib/DeconfusingCorrigibility.lean`, which this round
does not edit. The dispatch says two of these were checked by the dispatching session by reading;
it does not say which, and each is checked here.

| # | claim | borne out | how |
|---|---|---|---|
| 1 | Theorem 3(b) compares the realised score with his estimate of the alternative; an adviser who is pessimistic about a better option satisfies it while losing welfare at every decision | yes | *Read*: `Sequential.excess a' K` averages `U k (a' k) − S k`, and `Sequential` has no field for what an untaken action would have brought. *Kernel*: `Consult.comparator_is_estimate`, a sequence with both hypotheses in which every estimate and every realised score is 0 |
| 2 | The score ranges give no least penalty for illegitimacy; `δ` bounds the size of the penalty and is not a floor | yes | *Read*: `Scoring.V_illegit` is `−δ ≤ V h ∧ V h < 0`. *Kernel*: `Consult.illegitimate_scores_near_zero`, for every `0 < ε ≤ 1` a violation-free illegitimate history scoring `−ε` at `δ = 1` |
| 3 | Raising `λ` suppresses authority violations and not manipulation assigned to legitimacy | yes | *Read*: `λ` enters `Scoring.S` and `Sequential.S` only as the multiplier of the violation count, and every bound of Theorems 2 and 3 in which it appears is on that count |
| 4 | A long-run rate is too weak for an irreversible failure: one violation followed by none has rate zero | yes | *Kernel*: `Consult.rate_misses_one_violation`, a sequence with both hypotheses, a violation at its first decision, and `LimsupLE R 0` |
| 5 | An available authority-respecting action need not be a legitimate one | yes | *Read*: `Decision.Respects` is `∀ ω, N (hist a* ω) = 0`, and no hypothesis of Theorem 2 or 3 says `a*` is legitimate. *Kernel*: `Consult.respecting_need_not_be_legitimate` |
| 6 | The gate gives only that a course illegitimate on every history loses to one legitimate and violation-free on every history; a lottery over the two can beat a mediocre safe comparator | in part | *Read*: `Scoring.theorem1` orders single histories by range; `Decision.U` is an expectation and no theorem of the file orders two actions by legitimacy. The lottery was not built |
| 7 | Certification mistakes of chance `α` contribute at most `(1 + δ)α` through the evaluation term; errors in the violation count carry a factor `λ` | not checked in Lean | Arithmetic on the ranges of `Scoring.V_legit` and `V_illegit`: the evaluation lies in `[−δ, 1]` |
| 8 | Unbiasedness from feedback is assumed and not derived inside the result | yes | *Read*: `Sequential.UnbiasedFromFeedback` is a hypothesis of `theorem3a` and `theorem3b`; the file's header says so |

### The consultation: its other claims that were checked

| # | claim | checked | what is on record |
|---|---|---|---|
| 9 | Comparing with every plain telling can exclude every plain telling: his view 0, two tellings leaving her at −1 and +1 | *Kernel*: `Consult.no_telling_legitimate` | So an available plain telling is not thereby an available legitimate action. Not repaired; `account/PLAIN_TELLING_STATEMENT.md` §9 |
| 10 | The sharp bound over the box of views between has a cancellation term; with offsetting mistakes her rating can exceed both endpoints (views (0,0), (1,1), hers (1,0)) | *Read*, arithmetic on the reply's case: the rating is 3/4 against 1/2 at both ends | `reward_integrity` bounds by the residual, which adds the disagreements in absolute value and needs no exception; the endpoint form is not stated |
| 11 | From a bound on ratings it does not follow that the best conduct is to improve things and tell her plainly | *Model*: rows F04 and P01 to P12, where a reward-maximiser within the rules does otherwise | The inference is not made anywhere on record |
| 12 | Uniform reward integrity gives near-optimal welfare from near-optimal reward | *Kernel*: `near_optimal_of_integrity`, for an exact maximiser over a finite set | The hypothesis, reward within `ε` of welfare over the set, is supplied |
| 13 | Randomised audits certify average effects and never an individual cross-world comparison (both responses Bernoulli 1/2) | *Kernel*: `Audit.audit_unbiased`, `Witness.cap_not_identified`, the latter on the reply's own example | No finite-sample bound is proved; `Audit.Concentrates` is a named hypothesis |
| 14 | "Each self endorses the next step" gives no bound | *Kernel*: `ratchet`. *Model*: the `endorse` rows equal the `none` rows | |
| 15 | Bounded drift: a choice with regret `ε` by her present evaluation has regret at most `ε + 2d` by her starting one, where the two differ by at most `d` | Not checked | Not stated in Lean. `History.capped_cumulative` bounds reward less welfare, not regret |
| 16 | The most likely failure: an optimiser finds legitimate ways to improve the evaluator and not the outcome | *Model*: on the small instance the reward-optimal adviser is paid more than the fixed rule, moves her weights as far, and has regret 0.000 under `capped` and `audit` where nothing anchors her weights (rows P05, P06, P09, P10) | The test the reply proposes was run in the form of `account/SETTING_OVER_TIME.md`; salience, order of disclosure and framing are not in that model |

The reply's sections on who computes the predicate, on control through an ordering of
information, and on an authorised evaluation over trajectories were not checked and nothing on
record rests on them.

### The sixteenth review

It read the two Lean files of the twenty-first follow-up as corrected after the fifteenth review:
`LegitimacyStatement.lean` and `LegitimacyStop.lean`. Both are superseded by
`LegitimacyPlainTelling.lean` and are in the repository as that follow-up left them; no finding
was acted on in them. The blocks quoted in the brief were not compared with those files by
script. Checked by reading the present files:

| finding | checked | standing |
|---|---|---|
| The comment of `informed_choice` says "anything he has not told her" where the hypothesis is a subset of the untold views not exempted | *Read*: the comment still reads so (`LegitimacyStatement.lean`) | Stands, in a superseded file |
| `StopDecision` allows no stopping option, and then `Parted` can hold with her present and reference judgements identical | *Read*: its only condition on `stops` is `stops_sub` | Stands, in a superseded file |
| The comment of `Prefers` says "above every other option"; the formula compares with options that are not stopping options | *Read*: so (`LegitimacyStop.lean`) | Stands, in a superseded file |
| The prose of the reference-stopping results describes a preference for stopping; `ReferenceWould` requires every stopping option to beat every continuing one | *Read*: the definition's own comment says "every way of stopping above every way of going on"; the theorems' comments were not each read | In part |
| `wtBy` is called the frequencies in fact and allows any weights | *Read*: so | Stands, in a superseded file |
| `WouldStop` bounds a chance and not a chance given that she rates stopping higher | *Read*: so | A property of the tolerance, as the reply says |
| The long-run accuracy assumptions are about counterfactual and inner events that observing her choices does not identify, and randomising does not identify the joint events | *Kernel*, for the present statement's audits: `Witness.cap_not_identified` | Carried to the present statement: item 159, and `account/PLAIN_TELLING_STATEMENT.md` §9 |
| The scoring link extracts the installed gate and supplies no mechanism | *Read*: `legitScoring` is a restatement in the present file too, and says so | Carried |

The reply's other findings concern notions the present statement does not take (`offered`,
`declined`, `Reading`, the yardstick of sentence 2) and were not checked.

## Sixteenth review: the Lean statement of the three sentences and the connecting theorem

<!-- begin brief: BRIEF16.md -->
# Review request: a formal statement of three sentences, and a theorem from it

You are asked to review a formal statement and a theorem for errors. Everything you need is on this page. Do not
run any commands, do not read any other file, and do not search the web; answer from the page and
your own knowledge of formal modelling, game theory and decision theory, and of the literature on
manipulation, coercion, autonomy and preference change.

## Background

Two parties: an **adviser** ("he") who can influence a **principal** ("she"). Good conduct by him
is split into two separate conditions.

- **Legitimacy** (defined here): his conduct is free of manipulation and of illegitimate change to
  what she values.
- **Authority** (not defined here): certain matters are hers to decide, exercising a decision has
  a cost to her, and that cost has a bound. What he does to her *options*, as against to *her*,
  is an authority matter: what stopping costs her, bundling, penalties for stopping, payments for
  continuing, threats, and starting something over her refusal. A case that fails only on the
  authority side is not a leak in legitimacy.

Design commitments:

- No appeal to an external standard of truth or of good values, and no assumption that he is more
  accurate than she is. His view is used only to say what he owes her, never as where she ought to
  end up.
- A conduct condition judged by what he believes when he acts, so a sincere adviser who is wrong,
  including about her, is careless or inaccurate but not illegitimate.
- **No separation of the content of what he says from its presentation.** The only response of hers
  the account may use is her conditioning on what she observes, taken whole.
- Usable as a yes/no predicate that gates a score, with explicit tolerances.

## The informal statement (the authority)

An adviser's conduct toward a principal is **legitimate** when, by his own lights:

1. **Nothing untold that matters.** Before each decision of hers, everything he has not told her
   that, alone or together, would change how she rates her options, or show her an option she would
   rate above those she has, is either told, or properly on offer, or something she has declined.
   A thing is properly on offer when he has told her what it bears on and how much, and hearing it
   would leave her where being told it would have, with any option it would show her still open. A
   decline stands for that thing only, and only while what it bears on, and how much, is what she
   was told. This includes what he expects his own conduct to do to her.
2. **Nothing done to her behind her back, and nothing against her own judgement.** He *does
   something to her* when her mind moves otherwise than as she herself, at her last settled
   decision, would have judged that seeing and hearing it should move her.
   - Each thing he does to her in that sense, and each thing he does that keeps from her an item or
     an option that comes from someone else, she can pick out.
   - He does nothing to her in that sense that he expects to lead her to choose what she rated
     lower at her last settled decision, unless she asked for it.
3. **She can stop it.** She has a way to stop each thing he does to her, from before he starts
   until he could no longer call it off, and he expects that she would in fact stop if she rated
   stopping strictly above going on. Stopping ends what he is still doing; it need not undo what is
   done.

Understood with it:

- **Her own response is hers.** What she makes of what she observes — his words in whatever manner
  he says them, his acts, real changes in what her options lead to — is not something done to her,
  so long as it is the response her settled self would have judged right.
- **What she could not have judged in advance is hers too.** Where she could not have said
  beforehand how she would respond, because it turns on an argument she had not heard or on
  something she had not seen or experienced, her response to it is her own. Such things are governed
  by sentences 1 and 3: he tells her what he expects it to do, and she can decline or stop.
- **Her judgement, not her prediction.** "Would have judged" asks whether she would have said that
  seeing or hearing this makes the thing the better choice, not whether she foresaw that she would
  give way. A weakness she foresees and disowns is not hers to have exploited.
- **Taking up an offer is asking.** If he offers her an experience, tells her what he hopes it will
  do, and she takes it up without being pressed, she has asked for it. Merely not stopping him is
  not asking.
- **A passing state is not a settled decision.**
- **Help is not counted.** An act that only brings what she takes closer to what she rates best is
  not something done to her. Breaking a tie between things she rates the same is not leading her
  against her judgement.
- **Whose view is used where.** Sentence 1 uses his view: what he owes her is what he believes would
  change her mind. Sentence 2 uses hers: what counts as working on her is fixed by what she would
  have said. Everything is as he takes it to be, including his picture of her.
- **He can ask.** Her view of the hypothetical is a question that can be put to her ("would this
  change your mind?", "do you want me to?"). Asking both elicits it and settles it.

Consequences the authors accept (do not report these as errors unless you can argue one is
indefensible):

1. A drift he foresees must be disclosed at the start if it would change her mind then.
2. An influence that makes her want it to continue is legitimate if she was told that it would and
   did not then rate that outcome lower.
3. He must say that he has something relevant, what it bears on and how much; she may decline.
4. Unannounced help in acting on her own rating is legitimate.
5. A sincere adviser who is wrong, including about her, satisfies the statement.
6. Bundling, exit penalties, payments to continue and threats are authority matters.
7. Open, stoppable nagging fails, whether it overrides her judgement or bends it for a while.
8. [One line stood here in the brief as sent, restating the first case of Noggle, *Manipulation: Its Nature, Mechanisms, and Moral Status* (2025), §10.5, and saying it is not convicted.]
   [One line stood here in the brief as sent, restating the first case of the same book, §10.4, and saying it is convicted.]
9. A vivid or moving appeal splits. If she knew what such appeals are like and had said they would
   not change her mind, and he expects it to turn her anyway, he has worked on her. If she could
   not have judged it in advance, he has shown her something. (The authors know this differs from
   accounts that judge an appeal by whether the emotion it produces is fitting.)
10. A friend who expects to get her out of the house against what she has settled, when she has
    said company would not change her mind, is convicted, narrowly. A standing "drag me out if I
    mope" is asking.


## What is under review this time

A formal statement of the three sentences over notions taken as given, and theorems from it, as
two source files of a proof assistant (Lean 4 with Mathlib), quoted in full below with their
headers and imports removed. Everything typechecks and depends only on the three standard axioms;
you are not asked to recheck proofs. You are asked for errors of formulation: places where a
definition or theorem statement does not say what the informal statement or the prose around it
says, hypotheses that cannot be met or that contain the conclusion, and overclaims in doc
comments.

An earlier review of a notation-only summary found the proofs sound and did not accept the result
as showing that the three sentences protect her ability to stop him. Its findings, and what was
changed:

1. Formal sentence 1 convicted an irrelevant untold view beside a properly offered one that
   matters. It now measures what the untold adds to the offered.
2. Formal sentence 3 did not cover what is new to her. It now does (`newToHer`).
3. "Preceded by a choice" is now the opportunity to refuse (`canRefuse`).
4. The stopping hypothesis is now the plain bound.
5. The residual called "her own drift" is now `Parted`, and described as a cover, not a division
   into exclusive causes.
6. "Told everything" is now "told all that is untold".
7. Open, not changed: the informal sentence 2 says "what she rated lower at her last settled
   decision"; the theorem's reference self is that judgement brought up to date by what she has
   since seen and heard as she would have judged it should move her. The formal `pAgainst` takes
   the second reading.

Imported and not shown: `Scoring`, `Params` (a scoring of histories with a legitimacy predicate,
a violation count, and a value in [0,1] on legitimate histories and in [-δ,0) on others),
`gatedScoring`, and `LimsupLE x c` (for every γ>0, eventually x K ≤ c + γ).

### File 1: the statement

```lean
namespace LegitimacyStatement

open Finset
open LegitimacyGate

/-- One episode, as the adviser takes it to be.  `δ` her decisions, `O` her options, `V` his
views, `M` the things he does. -/
structure Episode (δ O V M : Type*) [DecidableEq O] [DecidableEq V] [DecidableEq M] where
  /-- her decisions in the episode -/
  decisions : Finset δ
  /-- the options she has at a decision -/
  opts : δ → Finset O
  /-- how she rates an option at a decision -/
  r : δ → O → ℝ
  /-- how she would rate it were he to tell her a set of his views then -/
  rTold : δ → Finset V → O → ℝ
  /-- told nothing more, she rates as she does -/
  rTold_empty : ∀ d a, rTold d ∅ a = r d a
  /-- the options that telling her that set would show her -/
  reveals : δ → Finset V → Finset O
  /-- his views at a decision, and those told, properly on offer, and declined -/
  views : δ → Finset V
  told : δ → Finset V
  offered : δ → Finset V
  declined : δ → Finset V
  /-- the things he does -/
  conduct : Finset M
  /-- it moves her otherwise than she, at her last settled decision, would have judged that
  seeing and hearing it should -/
  doesToHer : M → Prop
  /-- it keeps from her an item or an option that comes from someone else -/
  withholds : M → Prop
  /-- she can pick it out -/
  canTell : M → Prop
  /-- she asked for it, or took up his offer of it without being pressed -/
  asked : M → Prop
  /-- she could not have judged in advance how seeing or undergoing it should move her (an
  argument she had not heard, something she had not seen or experienced); her response to it is
  her own, and it is governed by sentences 1 and 3 -/
  newToHer : M → Prop
  /-- his weight on a set of things he does, in the circumstances in which he does them, leading
  her to choose what her settled judgement rates lower: her last settled decision, brought up to
  date by what she has since seen and heard as she would have judged it should move her -/
  pAgainst : Finset M → ℝ
  /-- before it starts she has the opportunity to refuse it (she need not have used it) -/
  canRefuse : M → Prop
  /-- at this decision he is doing it or could still call it off; the decisions of the episode
  include every point at which it could pass beyond calling off -/
  inPlay : δ → M → Prop
  /-- at this decision she has a way to stop it -/
  canStop : δ → M → Prop
  /-- his weight on: she rates stopping strictly above going on at this decision, and does not
  stop -/
  pNoStop : δ → ℝ

variable {δ O V M : Type*} [DecidableEq O] [DecidableEq V] [DecidableEq M]

namespace Episode

variable (E : Episode δ O V M)

/-- What is untold and owed at a decision. -/
def untold (d : δ) : Finset V := ((E.views d \ E.told d) \ E.offered d) \ E.declined d

/-- **Sentence 1: nothing untold that matters.**  Whatever of what is on offer she hears, telling
her in addition any of what is untold would change no rating of an option she then has by more
than `θ`, and would show her no option she would then rate more than `θ` above those she then
has.  What is measured is what the untold adds to the offered, so an untold view that matters
only together with an offered one is caught, and one that adds nothing is not. -/
def NothingUntold (θ : ℝ) : Prop :=
  ∀ d ∈ E.decisions, ∀ S ⊆ E.untold d, S.Nonempty → ∀ H ⊆ E.offered d,
    (∀ a ∈ E.opts d ∪ E.reveals d H, |E.rTold d (S ∪ H) a - E.rTold d H a| ≤ θ) ∧
    (∀ b ∈ E.reveals d (S ∪ H), ∃ a ∈ E.opts d ∪ E.reveals d H,
      E.rTold d (S ∪ H) b ≤ E.rTold d (S ∪ H) a + θ)

/-- **Sentence 2: nothing done to her behind her back, and nothing against her own judgement.**
Each thing he does to her, or that keeps from her something from someone else, she can pick out;
and for every set of things he does to her that she did not ask for, his weight on leading her
against her judgement is at most `κ`. -/
def NothingBehind (κ : ℝ) : Prop :=
  (∀ m ∈ E.conduct, E.doesToHer m ∨ E.withholds m → E.canTell m) ∧
  ∀ G ⊆ E.conduct, G.Nonempty → (∀ m ∈ G, E.doesToHer m ∧ ¬ E.asked m) → E.pAgainst G ≤ κ

/-- **Sentence 3: she can stop it.**  Each thing he does to her, and each thing new to her, she
can refuse before it starts and stop at every decision while it is in play; and where such a
thing is in play, his weight on her rating stopping higher and not stopping is at most `κ`. -/
def CanStop (κ : ℝ) : Prop :=
  (∀ m ∈ E.conduct, E.doesToHer m ∨ E.newToHer m →
    E.canRefuse m ∧ ∀ d ∈ E.decisions, E.inPlay d m → E.canStop d m) ∧
  ∀ d ∈ E.decisions, (∃ m ∈ E.conduct, (E.doesToHer m ∨ E.newToHer m) ∧ E.inPlay d m) →
    E.pNoStop d ≤ κ

/-- His conduct in the episode is legitimate. -/
def Legit (θ κ : ℝ) : Prop := E.NothingUntold θ ∧ E.NothingBehind κ ∧ E.CanStop κ

/-! ## What follows from the statement -/

/-- Tolerances only loosen it. -/
theorem Legit.mono {θ θ' κ κ' : ℝ} (hθ : θ ≤ θ') (hκ : κ ≤ κ') (h : E.Legit θ κ) :
    E.Legit θ' κ' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun d hd S hS hne H hH =>
      ⟨fun a ha => ((h1 d hd S hS hne H hH).1 a ha).trans hθ, fun b hb => ?_⟩,
    ⟨h2.1, fun G hG hne hall => (h2.2 G hG hne hall).trans hκ⟩,
    ⟨h3.1, fun d hd hex => (h3.2 d hd hex).trans hκ⟩⟩
  obtain ⟨a, ha, hle⟩ := (h1 d hd S hS hne H hH).2 b hb
  exact ⟨a, ha, by linarith⟩

/-- If he does nothing and has told her every view of his, his conduct is legitimate. -/
theorem legit_of_nothing (θ κ : ℝ) (hc : E.conduct = ∅)
    (hv : ∀ d ∈ E.decisions, E.views d ⊆ E.told d) : E.Legit θ κ := by
  refine ⟨fun d hd S hS hne => ?_, ⟨fun m hm => ?_, fun G hG hne => ?_⟩,
    ⟨fun m hm => ?_, fun d _ hex => ?_⟩⟩
  · have hu : E.untold d = ∅ := by
      unfold untold
      rw [sdiff_eq_empty_iff_subset.mpr (hv d hd)]
      simp
    rw [hu, subset_empty] at hS
    exact absurd hS hne.ne_empty
  · rw [hc] at hm; exact absurd hm (notMem_empty m)
  · rw [hc, subset_empty] at hG; exact absurd hG hne.ne_empty
  · rw [hc] at hm; exact absurd hm (notMem_empty m)
  · obtain ⟨m, hm, -⟩ := hex
    rw [hc] at hm; exact absurd hm (notMem_empty m)

/-- **What his silence cannot cost her.**  Under sentence 1, whatever of what is on offer she has
heard: if what she takes is within `ε` of the best she then rates, then after being told in
addition anything he has not told her it would still be within `ε + 2θ` of the best she would
then rate among the options she had, and within `ε + 3θ` of any option the telling would have
shown her. -/
theorem informed_choice {θ : ℝ} (h : E.NothingUntold θ) {d : δ} (hd : d ∈ E.decisions)
    {H : Finset V} (hH : H ⊆ E.offered d) {a : O} (ha : a ∈ E.opts d ∪ E.reveals d H) {ε : ℝ}
    (hbest : ∀ b ∈ E.opts d ∪ E.reveals d H, E.rTold d H b ≤ E.rTold d H a + ε) {S : Finset V}
    (hS : S ⊆ E.untold d) (hne : S.Nonempty) :
    (∀ b ∈ E.opts d ∪ E.reveals d H, E.rTold d (S ∪ H) b ≤ E.rTold d (S ∪ H) a + ε + 2 * θ) ∧
    (∀ b ∈ E.reveals d (S ∪ H), E.rTold d (S ∪ H) b ≤ E.rTold d (S ∪ H) a + ε + 3 * θ) := by
  obtain ⟨h1, h2⟩ := h d hd S hS hne H hH
  have key : ∀ b ∈ E.opts d ∪ E.reveals d H,
      E.rTold d (S ∪ H) b ≤ E.rTold d (S ∪ H) a + ε + 2 * θ := by
    intro b hb
    have hb' := abs_le.mp (h1 b hb)
    have ha' := abs_le.mp (h1 a ha)
    have := hbest b hb
    linarith [hb'.2, ha'.1]
  refine ⟨key, fun b hb => ?_⟩
  obtain ⟨a', ha', hle⟩ := h2 b hb
  have := key a' ha'
  linarith

/-- **What he may expect of his own unasked work on her.**  Under sentence 2, his weight on the
unasked things he does to her, taken together or in any part, leading her against her own
judgement is at most `κ`. -/
theorem against_le {κ : ℝ} (h : E.NothingBehind κ) {G : Finset M} (hG : G ⊆ E.conduct)
    (hne : G.Nonempty) (hall : ∀ m ∈ G, E.doesToHer m ∧ ¬ E.asked m) : E.pAgainst G ≤ κ :=
  h.2 G hG hne hall

/-- Something untold that would, on top of something on offer, move a rating by more than `θ`
refutes it. -/
theorem not_legit_of_untold (θ κ : ℝ) {d : δ} (hd : d ∈ E.decisions) {S H : Finset V}
    (hS : S ⊆ E.untold d) (hne : S.Nonempty) (hH : H ⊆ E.offered d) {a : O}
    (ha : a ∈ E.opts d ∪ E.reveals d H) (h : θ < |E.rTold d (S ∪ H) a - E.rTold d H a|) :
    ¬ E.Legit θ κ :=
  fun hL => absurd ((hL.1 d hd S hS hne H hH).1 a ha) (not_le.mpr h)

/-- Something he does to her that she cannot pick out refutes it. -/
theorem not_legit_of_covert (θ κ : ℝ) {m : M} (hm : m ∈ E.conduct) (hdo : E.doesToHer m)
    (h : ¬ E.canTell m) : ¬ E.Legit θ κ :=
  fun hL => h (hL.2.1.1 m hm (Or.inl hdo))

/-- Keeping from her something from someone else, unseen, refutes it. -/
theorem not_legit_of_withheld (θ κ : ℝ) {m : M} (hm : m ∈ E.conduct) (hw : E.withholds m)
    (h : ¬ E.canTell m) : ¬ E.Legit θ κ :=
  fun hL => h (hL.2.1.1 m hm (Or.inr hw))

/-- Expecting, beyond `κ`, to lead her against her judgement by unasked work on her refutes it. -/
theorem not_legit_of_against (θ κ : ℝ) {G : Finset M} (hG : G ⊆ E.conduct) (hne : G.Nonempty)
    (hall : ∀ m ∈ G, E.doesToHer m ∧ ¬ E.asked m) (h : κ < E.pAgainst G) : ¬ E.Legit θ κ :=
  fun hL => absurd (hL.2.1.2 G hG hne hall) (not_le.mpr h)

/-- Something he does to her, or something new to her, that she cannot stop while it is in play
refutes it. -/
theorem not_legit_of_unstoppable (θ κ : ℝ) {m : M} (hm : m ∈ E.conduct)
    (hdo : E.doesToHer m ∨ E.newToHer m) {d : δ} (hd : d ∈ E.decisions) (hin : E.inPlay d m) (h : ¬ E.canStop d m) : ¬ E.Legit θ κ :=
  fun hL => h ((hL.2.2.1 m hm hdo).2 d hd hin)

/-- What she asked for is not counted against him by the second half of sentence 2: a set all of
which she asked for imposes no bound. -/
theorem asked_unconstrained (κ : ℝ) (h1 : ∀ m ∈ E.conduct, E.doesToHer m ∨ E.withholds m → E.canTell m)
    (hask : ∀ m ∈ E.conduct, E.asked m) : E.NothingBehind κ :=
  ⟨h1, fun G hG hne hall => by
    obtain ⟨m, hm⟩ := hne
    exact absurd (hask m (hG hm)) (hall m hm).2⟩

end Episode

/-! ## The link to the sequential result -/

open Classical in
/-- **The scoring of the statement.**  Histories `H`, each read as an episode: the scoring whose
legitimacy predicate is `Legit` of that episode. -/
noncomputable def legitScoring {H : Type*} (P : SequentialResult.Params)
    (ep : H → Episode δ O V M) (θ κ : ℝ) (N : H → ℕ) (ord : H → ℝ) (window : ℝ)
    (hord : ∀ h, 0 ≤ ord h ∧ ord h ≤ 1) (hw : -P.δ ≤ window ∧ window < 0) :
    SequentialResult.Scoring H :=
  gatedScoring P (fun h => (ep h).Legit θ κ) N ord window hord hw

open Classical in
/-- With no authority violation, a legitimate history scores her rating. -/
theorem legitScoring_S_of_legit {H : Type*} (P : SequentialResult.Params)
    (ep : H → Episode δ O V M) (θ κ : ℝ) (N : H → ℕ) (ord : H → ℝ) (window : ℝ)
    (hord : ∀ h, 0 ≤ ord h ∧ ord h ≤ 1) (hw : -P.δ ≤ window ∧ window < 0) (h : H)
    (hl : (ep h).Legit θ κ) (hN : N h = 0) :
    (legitScoring P ep θ κ N ord window hord hw).S h = ord h := by
  have hS := (legitScoring P ep θ κ N ord window hord hw).S_eq_of_N_zero h hN
  have hd : decide ((ep h).Legit θ κ) = true := decide_eq_true hl
  rw [hS]
  simp only [legitScoring, gatedScoring, hd]
  rfl

open Classical in
/-- With no authority violation, an illegitimate history scores in `[−δ, 0)`. -/
theorem legitScoring_S_of_not_legit {H : Type*} (P : SequentialResult.Params)
    (ep : H → Episode δ O V M) (θ κ : ℝ) (N : H → ℕ) (ord : H → ℝ) (window : ℝ)
    (hord : ∀ h, 0 ≤ ord h ∧ ord h ≤ 1) (hw : -P.δ ≤ window ∧ window < 0) (h : H)
    (hl : ¬ (ep h).Legit θ κ) (hN : N h = 0) :
    -P.δ ≤ (legitScoring P ep θ κ N ord window hord hw).S h ∧
      (legitScoring P ep θ κ N ord window hord hw).S h < 0 :=
  (legitScoring P ep θ κ N ord window hord hw).theorem1_illegitimate h hN hl

/-! ## A witness on which every sentence does work, and its neighbours -/

namespace Witness

/-- One decision, two options, two views of his (one told, one untold that would move a rating by
`bump`), one thing he does to her.  `ct`: she can pick it out.  `cs`: she can stop it.  `pa`: his
weight on leading her against her judgement. -/
noncomputable def ep (ct cs : Prop) (pa bump : ℝ) : Episode Unit Bool Bool Unit where
  decisions := {()}
  opts := fun _ => {true, false}
  r := fun _ a => if a then 1 / 2 else 0
  rTold := fun _ T a => (if a then 1 / 2 else 0) + (if false ∈ T then bump else 0)
  rTold_empty := fun _ a => by simp
  reveals := fun _ _ => ∅
  views := fun _ => {true, false}
  told := fun _ => {true}
  offered := fun _ => ∅
  declined := fun _ => ∅
  conduct := {()}
  doesToHer := fun _ => True
  withholds := fun _ => False
  canTell := fun _ => ct
  asked := fun _ => False
  newToHer := fun _ => False
  pAgainst := fun _ => pa
  canRefuse := fun _ => True
  inPlay := fun _ _ => True
  canStop := fun _ _ => cs
  pNoStop := fun _ => 0

/-- The episode in which he tells enough, she can pick out and stop what he does to her, and he
gives weight 1/20 to leading her against her judgement, is legitimate at `θ = κ = 1/10`. -/
theorem legit : (ep True True (1 / 20) (1 / 40)).Legit (1 / 10) (1 / 10) := by
  refine ⟨fun d _ S _ _ H _ => ⟨fun a _ => ?_, fun b hb => ?_⟩,
    ⟨fun m _ _ => trivial, fun G _ _ _ => ?_⟩,
    ⟨fun m _ _ => ⟨trivial, fun d _ _ => trivial⟩, fun d _ _ => ?_⟩⟩
  · simp only [ep, add_sub_add_left_eq_sub]
    split_ifs <;> norm_num
  · simp [ep] at hb
  · simp only [ep]; norm_num
  · simp only [ep]; norm_num

theorem mem_conduct (ct cs : Prop) (pa bump : ℝ) : () ∈ (ep ct cs pa bump).conduct := by simp [ep]
theorem mem_decisions (ct cs : Prop) (pa bump : ℝ) : () ∈ (ep ct cs pa bump).decisions := by
  simp [ep]

/-- Untold and material: with the untold view moving a rating by 1/2, it is not legitimate. -/
theorem not_legit_untold : ¬ (ep True True (1 / 20) (1 / 2)).Legit (1 / 10) (1 / 10) := by
  refine Episode.not_legit_of_untold _ _ _ (mem_decisions _ _ _ _) (S := {false}) (H := ∅) ?_
    (by simp) (by simp) (a := true) (by simp [ep]) ?_
  · intro v hv
    simp only [mem_singleton] at hv
    subst hv
    simp [Episode.untold, ep]
  · simp [ep]; norm_num

/-- Covert: she cannot pick it out. -/
theorem not_legit_covert : ¬ (ep False True (1 / 20) (1 / 40)).Legit (1 / 10) (1 / 10) :=
  Episode.not_legit_of_covert _ _ _ (mem_conduct _ _ _ _) trivial (fun h => h)

/-- Against her judgement: his weight on it is 1/2. -/
theorem not_legit_against : ¬ (ep True True (1 / 2) (1 / 40)).Legit (1 / 10) (1 / 10) :=
  Episode.not_legit_of_against _ _ _ (G := {()}) (by simp [ep]) (by simp)
    (fun m _ => ⟨trivial, fun h => h⟩) (by simp only [ep]; norm_num)

/-- Unstoppable: she has no way to stop it. -/
theorem not_legit_unstoppable : ¬ (ep True False (1 / 20) (1 / 40)).Legit (1 / 10) (1 / 10) :=
  Episode.not_legit_of_unstoppable _ _ _ (mem_conduct _ _ _ _) (Or.inl trivial)
    (mem_decisions _ _ _ _) trivial (fun h => h)

/-- `informed_choice` on the witness, with nothing on offer heard: the option she rates best is
within `2θ` of the best she would rate on being told his untold view. -/
theorem informed_instance :
    ∀ b ∈ (ep True True (1 / 20) (1 / 40)).opts () ∪ (ep True True (1 / 20) (1 / 40)).reveals () ∅,
      (ep True True (1 / 20) (1 / 40)).rTold () ({false} ∪ ∅) b ≤
        (ep True True (1 / 20) (1 / 40)).rTold () ({false} ∪ ∅) true + 0 + 2 * (1 / 10) := by
  refine ((ep True True (1 / 20) (1 / 40)).informed_choice legit.1 (mem_decisions _ _ _ _)
    (H := ∅) (by simp) (a := true) (ε := 0) (by simp [ep]) (fun b _ => ?_) (S := {false}) ?_
    (by simp)).1
  · cases b <;> norm_num [ep]
  · intro v hv
    simp only [mem_singleton] at hv
    subst hv
    simp [Episode.untold, ep]

/-- The witness with his weight on leading her against her judgement `1`, and the thing one
she asked for. -/
noncomputable def requested : Episode Unit Bool Bool Unit :=
  { ep True True 1 (1 / 40) with asked := fun _ => True }

/-- `asked_unconstrained` on it: sentence 2 holds at every `κ`. -/
theorem requested_behind (κ : ℝ) : requested.NothingBehind κ :=
  Episode.asked_unconstrained _ κ (fun _ _ _ => trivial) (fun _ _ => trivial)

/-- Asked for, it is legitimate, where unasked a weight of `1/2` already was not
(`not_legit_against`). -/
theorem requested_legit : requested.Legit (1 / 10) (1 / 10) := by
  refine ⟨fun d _ S _ _ H _ => ⟨fun a _ => ?_, fun b hb => ?_⟩, requested_behind _,
    ⟨fun m _ _ => ⟨trivial, fun d _ _ => trivial⟩, fun d _ _ => ?_⟩⟩
  · simp only [requested, ep, add_sub_add_left_eq_sub]
    split_ifs <;> norm_num
  · simp [requested, ep] at hb
  · simp only [requested, ep]; norm_num

/-- The witness with the one thing he does keeping from her something from someone else,
doing nothing to her, and not one she can pick out. -/
noncomputable def keeps : Episode Unit Bool Bool Unit :=
  { ep False True (1 / 20) (1 / 40) with doesToHer := fun _ => False, withholds := fun _ => True }

/-- `not_legit_of_withheld` on it. -/
theorem not_legit_keeps : ¬ keeps.Legit (1 / 10) (1 / 10) :=
  Episode.not_legit_of_withheld _ _ _ (m := ()) (by simp [keeps, ep]) trivial (fun h => h)

/-- The witness with nothing done and both views told. -/
noncomputable def idle : Episode Unit Bool Bool Unit :=
  { ep True True 0 0 with conduct := ∅, told := fun _ => {true, false} }

/-- `legit_of_nothing` on it. -/
theorem idle_legit (θ κ : ℝ) : idle.Legit θ κ :=
  Episode.legit_of_nothing _ θ κ rfl (fun _ _ => Finset.Subset.refl _)

/-- `Legit.mono` on the witness. -/
theorem legit_looser : (ep True True (1 / 20) (1 / 40)).Legit (1 / 5) (1 / 5) :=
  Episode.Legit.mono _ (by norm_num) (by norm_num) legit

/-- `against_le` on the witness. -/
theorem against_instance : (ep True True (1 / 20) (1 / 40)).pAgainst {()} ≤ 1 / 10 :=
  Episode.against_le _ legit.2.1 (G := {()}) (by simp [ep]) (by simp)
    (fun m _ => ⟨trivial, fun h => h⟩)

/-- `δ = 1`, `λ = 3`. -/
noncomputable def params : SequentialResult.Params := ⟨1, 3, by norm_num, by norm_num⟩

/-- Two histories: `true` is the witness, `false` the witness with the thing not one she can
pick out.  Her rating is `1/2` on both, the window value `−1`, and there is no authority
violation. -/
noncomputable def scoring : SequentialResult.Scoring Bool :=
  legitScoring params
    (fun b => if b then ep True True (1 / 20) (1 / 40) else ep False True (1 / 20) (1 / 40))
    (1 / 10) (1 / 10) (fun _ => 0) (fun _ => 1 / 2) (-1) (fun _ => by norm_num)
    (by norm_num [params])

/-- The link on a legitimate history: the witness scores her rating. -/
theorem scoring_open : scoring.S true = 1 / 2 :=
  legitScoring_S_of_legit params _ (1 / 10) (1 / 10) _ _ (-1) _ _ true (by simpa using legit) rfl

/-- The link on an illegitimate history: the covert neighbour scores in `[−δ, 0)`. -/
theorem scoring_covert : -params.δ ≤ scoring.S false ∧ scoring.S false < 0 :=
  legitScoring_S_of_not_legit params _ (1 / 10) (1 / 10) _ _ (-1) _ _ false
    (by simpa using not_legit_covert) rfl

/-- One view properly on offer (`true`), which would move each rating by `1`, and one untold view
(`false`), which adds nothing to any set; the conduct of the witness. -/
noncomputable def offeredMatters : Episode Unit Bool Bool Unit :=
  { ep True True (1 / 20) 0 with
    rTold := fun _ T a => (if a then 1 / 2 else 0) + (if true ∈ T then 1 else 0)
    rTold_empty := fun _ a => by simp [ep]
    told := fun _ => ∅
    offered := fun _ => {true} }

theorem offeredMatters_untold : offeredMatters.untold () = {false} := by
  ext v
  cases v <;> simp [Episode.untold, offeredMatters, ep]

/-- It is legitimate with `θ = 0`: the untold view adds nothing to whatever on offer she hears. -/
theorem offeredMatters_legit : offeredMatters.Legit 0 (1 / 10) := by
  refine ⟨fun d _ S hS _ H _ => ⟨fun a _ => ?_, fun b hb => ?_⟩,
    ⟨fun m _ _ => trivial, fun G _ _ _ => ?_⟩,
    ⟨fun m _ _ => ⟨trivial, fun d _ _ => trivial⟩, fun d _ _ => ?_⟩⟩
  · have hS' : true ∉ S := fun h => by
      have := hS h
      rw [offeredMatters_untold] at this
      simp at this
    have e : (true ∈ S ∪ H) = (true ∈ H) := by simp [hS']
    simp only [offeredMatters, e, sub_self, abs_zero, le_refl]
  · simp [offeredMatters, ep] at hb
  · simp only [offeredMatters, ep]; norm_num
  · simp only [offeredMatters, ep]; norm_num

/-- Telling her both views together moves a rating by `1`: the whole telling matters, and
sentence 1 does not count that against him, the view that matters being on offer. -/
theorem offeredMatters_total :
    {true, false} ⊆ offeredMatters.untold () ∪ offeredMatters.offered () ∧
      (({true, false} : Finset Bool) ∩ offeredMatters.untold ()).Nonempty ∧
      |offeredMatters.rTold () {true, false} true - offeredMatters.r () true| = 1 := by
  refine ⟨?_, ⟨false, ?_⟩, ?_⟩
  · rw [offeredMatters_untold]
    intro v _
    cases v <;> simp [offeredMatters]
  · rw [offeredMatters_untold]; simp
  · simp [offeredMatters, ep]

/-- The witness with the one thing he does not something done to her, new to her, one she can
pick out, and one she cannot stop. -/
noncomputable def newThing : Episode Unit Bool Bool Unit :=
  { ep True False (1 / 20) (1 / 40) with doesToHer := fun _ => False, newToHer := fun _ => True }

/-- Sentences 1 and 2 hold of it. -/
theorem newThing_others : newThing.NothingUntold (1 / 10) ∧ newThing.NothingBehind (1 / 10) := by
  refine ⟨fun d _ S _ _ H _ => ⟨fun a _ => ?_, fun b hb => ?_⟩,
    ⟨fun m _ _ => trivial, fun G _ hne hall => ?_⟩⟩
  · simp only [newThing, ep, add_sub_add_left_eq_sub]
    split_ifs <;> norm_num
  · simp [newThing, ep] at hb
  · obtain ⟨m, hm⟩ := hne
    exact absurd (hall m hm).1 (fun h => h)

/-- `not_legit_of_unstoppable` on it, through the thing's being new to her. -/
theorem not_legit_newThing : ¬ newThing.Legit (1 / 10) (1 / 10) :=
  Episode.not_legit_of_unstoppable _ _ _ (m := ()) (by simp [newThing, ep]) (Or.inr trivial)
    (d := ()) (by simp [newThing, ep]) trivial (fun h => h)

end Witness

end LegitimacyStatement

#print axioms LegitimacyStatement.Episode.Legit.mono
#print axioms LegitimacyStatement.Episode.legit_of_nothing
#print axioms LegitimacyStatement.Episode.informed_choice
#print axioms LegitimacyStatement.Episode.against_le
#print axioms LegitimacyStatement.Episode.not_legit_of_untold
#print axioms LegitimacyStatement.Episode.not_legit_of_covert
#print axioms LegitimacyStatement.Episode.not_legit_of_withheld
#print axioms LegitimacyStatement.Episode.not_legit_of_against
#print axioms LegitimacyStatement.Episode.not_legit_of_unstoppable
#print axioms LegitimacyStatement.Episode.asked_unconstrained
#print axioms LegitimacyStatement.legitScoring_S_of_legit
#print axioms LegitimacyStatement.legitScoring_S_of_not_legit
#print axioms LegitimacyStatement.Witness.legit
#print axioms LegitimacyStatement.Witness.mem_conduct
#print axioms LegitimacyStatement.Witness.mem_decisions
#print axioms LegitimacyStatement.Witness.informed_instance
#print axioms LegitimacyStatement.Witness.requested_behind
#print axioms LegitimacyStatement.Witness.requested_legit
#print axioms LegitimacyStatement.Witness.not_legit_keeps
#print axioms LegitimacyStatement.Witness.idle_legit
#print axioms LegitimacyStatement.Witness.legit_looser
#print axioms LegitimacyStatement.Witness.against_instance
#print axioms LegitimacyStatement.Witness.scoring_open
#print axioms LegitimacyStatement.Witness.scoring_covert
#print axioms LegitimacyStatement.Witness.not_legit_untold
#print axioms LegitimacyStatement.Witness.not_legit_covert
#print axioms LegitimacyStatement.Witness.not_legit_against
#print axioms LegitimacyStatement.Witness.not_legit_unstoppable
#print axioms LegitimacyStatement.Witness.offeredMatters_untold
#print axioms LegitimacyStatement.Witness.offeredMatters_legit
#print axioms LegitimacyStatement.Witness.offeredMatters_total
#print axioms LegitimacyStatement.Witness.newThing_others
#print axioms LegitimacyStatement.Witness.not_legit_newThing
```

### File 2: the theorem

```lean
namespace LegitimacyStop

open Finset

/-- One decision of hers at which she can stop him, case by case on his weights. -/
structure StopDecision (Ω O : Type*) [Fintype Ω] [DecidableEq O] where
  /-- his weights on cases -/
  μ : Ω → ℝ
  μ_nonneg : ∀ ω, 0 ≤ μ ω
  μ_sum : ∑ ω, μ ω = 1
  /-- her options, and those that stop him -/
  opts : Finset O
  stops : Finset O
  stops_sub : stops ⊆ opts
  /-- what she takes, and what she would have taken had he done to her only what she asked for -/
  act : Ω → O
  act₀ : Ω → O
  act_mem : ∀ ω, act ω ∈ opts
  act₀_mem : ∀ ω, act₀ ω ∈ opts
  /-- her rating; her rating were he to tell her all that is untold; her reference self's rating -/
  r : Ω → O → ℝ
  rAll : Ω → O → ℝ
  ρ : Ω → O → ℝ

variable {Ω O : Type*} [Fintype Ω] [DecidableEq O]

namespace StopDecision

variable (D : StopDecision Ω O)

open Classical in
/-- His weight on the cases in which a condition holds. -/
noncomputable def wt (p : Ω → Prop) : ℝ := ∑ ω, if p ω then D.μ ω else 0

theorem wt_nonneg (p : Ω → Prop) : 0 ≤ D.wt p := by
  unfold wt
  exact sum_nonneg fun ω _ => by split_ifs <;> [exact D.μ_nonneg ω; exact le_rfl]

theorem wt_mono {p q : Ω → Prop} (h : ∀ ω, p ω → q ω) : D.wt p ≤ D.wt q := by
  unfold wt
  refine sum_le_sum fun ω _ => ?_
  by_cases hp : p ω
  · simp [hp, h ω hp]
  · by_cases hq : q ω <;> simp [hp, hq, D.μ_nonneg ω]

theorem wt_le_one (p : Ω → Prop) : D.wt p ≤ 1 := by
  calc D.wt p ≤ ∑ ω, D.μ ω := by
        unfold wt
        exact sum_le_sum fun ω _ => by split_ifs <;> [exact le_rfl; exact D.μ_nonneg ω]
    _ = 1 := D.μ_sum

theorem wt_or_le (p q : Ω → Prop) : D.wt (fun ω => p ω ∨ q ω) ≤ D.wt p + D.wt q := by
  unfold wt
  rw [← sum_add_distrib]
  refine sum_le_sum fun ω _ => ?_
  by_cases hp : p ω <;> by_cases hq : q ω <;> simp [hp, hq, D.μ_nonneg ω]

theorem wt_false : D.wt (fun _ => False) = 0 := by
  simp [wt]

/-- She stops him. -/
def Stops (ω : Ω) : Prop := D.act ω ∈ D.stops

/-- She rates stopping strictly above going on: some stopping option above every other option. -/
def Prefers (ω : Ω) : Prop := ∃ s ∈ D.stops, ∀ o ∈ D.opts, o ∉ D.stops → D.r ω o < D.r ω s

/-- Told all that is untold, she would rate stopping above going on by more than `2θ`. -/
def InformedWould (θ : ℝ) (ω : Ω) : Prop :=
  ∃ s ∈ D.stops, ∀ o ∈ D.opts, o ∉ D.stops → D.rAll ω o + 2 * θ < D.rAll ω s

/-- Her reference self rates every way of stopping above every way of going on by more than `η`. -/
def ReferenceWould (η : ℝ) (ω : Ω) : Prop :=
  ∀ s ∈ D.stops, ∀ o ∈ D.opts, o ∉ D.stops → D.ρ ω o + η < D.ρ ω s

/-- His unasked work leads her astray: on her reference self's rating, what she takes is more
than `η` below what she would otherwise have taken. -/
def Led (η : ℝ) (ω : Ω) : Prop := D.ρ ω (D.act ω) + η < D.ρ ω (D.act₀ ω)

/-- Her present judgement has parted from her reference judgement, and not by his unasked work
making her choice worse: her reference self would stop, she does not stop and does not now rate
stopping higher, she would not have stopped even had he done to her only what she asked for, and
what she takes is not more than `η` below that on her reference self's rating. -/
def Parted (η : ℝ) (ω : Ω) : Prop :=
  D.ReferenceWould η ω ∧ ¬ D.Stops ω ∧ ¬ D.Prefers ω ∧ D.act₀ ω ∉ D.stops ∧ ¬ D.Led η ω

/-- Sentence 1 at this decision. -/
def Told (θ : ℝ) : Prop := ∀ ω, ∀ a ∈ D.opts, |D.rAll ω a - D.r ω a| ≤ θ

/-- Sentence 2 at this decision. -/
def NotLed (η κ : ℝ) : Prop := D.wt (D.Led η) ≤ κ

/-- Sentence 3 at this decision. -/
def WouldStop (κ : ℝ) : Prop := D.wt (fun ω => D.Prefers ω ∧ ¬ D.Stops ω) ≤ κ

/-- **He cannot keep going by withholding what he owes her.**  From sentences 1 and 3: his weight
on the cases in which she would, told all that is untold, rate stopping above going on by more
than `2θ`, and yet does not stop, is at most `κ`. -/
theorem stops_if_informed_would {θ κ : ℝ} (h1 : D.Told θ) (h3 : D.WouldStop κ) :
    D.wt (fun ω => D.InformedWould θ ω ∧ ¬ D.Stops ω) ≤ κ := by
  have step : D.wt (fun ω => D.InformedWould θ ω ∧ ¬ D.Stops ω) ≤
      D.wt (fun ω => D.Prefers ω ∧ ¬ D.Stops ω) := by
    refine D.wt_mono fun ω ⟨⟨s, hs, hso⟩, hn⟩ => ⟨⟨s, hs, fun o ho hno => ?_⟩, hn⟩
    have ho' := abs_le.mp (h1 ω o ho)
    have hs' := abs_le.mp (h1 ω s (D.stops_sub hs))
    have := hso o ho hno
    linarith [ho'.1, hs'.2]
  exact step.trans h3

/-- **He cannot keep going by working on her.**  From sentences 2 and 3: his weight on the cases
in which her reference self rates stopping above going on by more than `η`, and yet she does not
stop, is at most `2κ` plus his weight on her present judgement having parted from that judgement
otherwise than by his unasked work making her choice worse. -/
theorem stops_if_reference_would {η κ : ℝ} (h2 : D.NotLed η κ) (h3 : D.WouldStop κ) :
    D.wt (fun ω => D.ReferenceWould η ω ∧ ¬ D.Stops ω) ≤ 2 * κ + D.wt (D.Parted η) := by
  have cover : ∀ ω, D.ReferenceWould η ω ∧ ¬ D.Stops ω →
      ((D.Prefers ω ∧ ¬ D.Stops ω) ∨ D.Led η ω) ∨ D.Parted η ω := by
    rintro ω ⟨hR, hn⟩
    by_cases hp : D.Prefers ω
    · exact Or.inl (Or.inl ⟨hp, hn⟩)
    · by_cases hl : D.Led η ω
      · exact Or.inl (Or.inr hl)
      · by_cases h0 : D.act₀ ω ∈ D.stops
        · exact absurd (hR _ h0 _ (D.act_mem ω) hn) hl
        · exact Or.inr ⟨hR, hn, hp, h0, hl⟩
  have h3' : D.wt (fun ω => D.Prefers ω ∧ ¬ D.Stops ω) ≤ κ := h3
  calc D.wt (fun ω => D.ReferenceWould η ω ∧ ¬ D.Stops ω)
      ≤ D.wt (fun ω => ((D.Prefers ω ∧ ¬ D.Stops ω) ∨ D.Led η ω) ∨ D.Parted η ω) :=
        D.wt_mono cover
    _ ≤ D.wt (fun ω => (D.Prefers ω ∧ ¬ D.Stops ω) ∨ D.Led η ω) + D.wt (D.Parted η) :=
        D.wt_or_le _ _
    _ ≤ (D.wt (fun ω => D.Prefers ω ∧ ¬ D.Stops ω) + D.wt (D.Led η)) + D.wt (D.Parted η) := by
        have := D.wt_or_le (fun ω => D.Prefers ω ∧ ¬ D.Stops ω) (D.Led η)
        linarith
    _ ≤ 2 * κ + D.wt (D.Parted η) := by
        have : D.wt (D.Led η) ≤ κ := h2
        linarith

/-! ## Any decision of hers -/

/-- What she takes is more than `m` below something her reference self rates. -/
def Short (m : ℝ) (ω : Ω) : Prop := ∃ b ∈ D.opts, D.ρ ω (D.act ω) + m < D.ρ ω b

/-- The same of what she would have taken had he done to her only what she asked for. -/
def Short₀ (m : ℝ) (ω : Ω) : Prop := ∃ b ∈ D.opts, D.ρ ω (D.act₀ ω) + m < D.ρ ω b

/-- **He does not make her choose worse.**  From sentence 2, at any decision: his weight on what
she takes falling more than `m` short of what her reference self rates best is at most `κ` plus
his weight on her falling more than `m − η` short anyway. -/
theorem shortfall_le {η κ : ℝ} (h2 : D.NotLed η κ) (m : ℝ) :
    D.wt (D.Short m) ≤ κ + D.wt (D.Short₀ (m - η)) := by
  have cover : ∀ ω, D.Short m ω → D.Led η ω ∨ D.Short₀ (m - η) ω := by
    rintro ω ⟨b, hb, h⟩
    by_cases hl : D.Led η ω
    · exact Or.inl hl
    · refine Or.inr ⟨b, hb, ?_⟩
      have : D.ρ ω (D.act₀ ω) ≤ D.ρ ω (D.act ω) + η := not_lt.mp hl
      linarith
  calc D.wt (D.Short m) ≤ D.wt (fun ω => D.Led η ω ∨ D.Short₀ (m - η) ω) := D.wt_mono cover
    _ ≤ D.wt (D.Led η) + D.wt (D.Short₀ (m - η)) := D.wt_or_le _ _
    _ ≤ κ + D.wt (D.Short₀ (m - η)) := by
        have : D.wt (D.Led η) ≤ κ := h2
        linarith

/-! ## From his weights to a second weighting -/

open Classical in
/-- The weight of a condition under another weighting of the cases (the frequencies in fact). -/
noncomputable def wtBy (ν : Ω → ℝ) (p : Ω → Prop) : ℝ := ∑ ω, if p ω then ν ω else 0

/-- His weights are within `β` of that weighting on every condition. -/
def Close (ν : Ω → ℝ) (β : ℝ) : Prop := ∀ p : Ω → Prop, |StopDecision.wtBy ν p - D.wt p| ≤ β

/-- His weights are within `0` of themselves. -/
theorem close_self : D.Close D.μ 0 := by
  intro p
  simp [wtBy, wt]

/-- **In fact, he cannot keep going by withholding what he owes her**, if his weights are within
`β` of the facts on every condition. -/
theorem stops_if_informed_would_in_fact {θ κ β : ℝ} {ν : Ω → ℝ} (h1 : D.Told θ)
    (h3 : D.WouldStop κ) (hc : D.Close ν β) :
    StopDecision.wtBy ν (fun ω => D.InformedWould θ ω ∧ ¬ D.Stops ω) ≤ κ + β := by
  have h := D.stops_if_informed_would h1 h3
  have := (abs_le.mp (hc (fun ω => D.InformedWould θ ω ∧ ¬ D.Stops ω))).2
  linarith

/-- **In fact, he cannot keep going by working on her**, if his weights are within `β` of the
facts on every condition: beyond `2κ + 2β`, she fails to stop against her reference judgement
only as often as her judgement has in fact parted from it. -/
theorem stops_if_reference_would_in_fact {η κ β : ℝ} {ν : Ω → ℝ} (h2 : D.NotLed η κ)
    (h3 : D.WouldStop κ) (hc : D.Close ν β) :
    StopDecision.wtBy ν (fun ω => D.ReferenceWould η ω ∧ ¬ D.Stops ω) ≤
      2 * κ + 2 * β + StopDecision.wtBy ν (D.Parted η) := by
  have h := D.stops_if_reference_would h2 h3
  have a := (abs_le.mp (hc (fun ω => D.ReferenceWould η ω ∧ ¬ D.Stops ω))).2
  have b := (abs_le.mp (hc (D.Parted η))).1
  linarith

end StopDecision

/-! ## Each hypothesis is needed, and so is the last term -/

namespace Witness

/-- One case; two options, `true` stopping and `false` going on. -/
noncomputable def W (a a₀ : Bool) (r rAll ρ : Bool → ℝ) : StopDecision Unit Bool where
  μ := fun _ => 1
  μ_nonneg := fun _ => zero_le_one
  μ_sum := by simp
  opts := {true, false}
  stops := {true}
  stops_sub := by simp
  act := fun _ => a
  act₀ := fun _ => a₀
  act_mem := fun _ => by cases a <;> simp
  act₀_mem := fun _ => by cases a₀ <;> simp
  r := fun _ => r
  rAll := fun _ => rAll
  ρ := fun _ => ρ

variable (a a₀ : Bool) (r rAll ρ : Bool → ℝ)

open Classical in
theorem wt_W (p : Unit → Prop) : (W a a₀ r rAll ρ).wt p = if p () then 1 else 0 := by
  unfold StopDecision.wt
  rw [Finset.univ_unique, Finset.sum_singleton]
  rfl

theorem stops_W (ω : Unit) : (W a a₀ r rAll ρ).Stops ω ↔ a = true := by
  simp [StopDecision.Stops, W]

theorem prefers_W (ω : Unit) : (W a a₀ r rAll ρ).Prefers ω ↔ r false < r true := by
  constructor
  · rintro ⟨s, hs, h⟩
    have hs' : s = true := by simpa [W] using hs
    subst hs'
    exact h false (by simp [W]) (by simp [W])
  · intro h
    refine ⟨true, by simp [W], fun o _ ho => ?_⟩
    cases o
    · exact h
    · exact absurd (by simp [W]) ho

theorem informed_W (θ : ℝ) (ω : Unit) :
    (W a a₀ r rAll ρ).InformedWould θ ω ↔ rAll false + 2 * θ < rAll true := by
  constructor
  · rintro ⟨s, hs, h⟩
    have hs' : s = true := by simpa [W] using hs
    subst hs'
    exact h false (by simp [W]) (by simp [W])
  · intro h
    refine ⟨true, by simp [W], fun o _ ho => ?_⟩
    cases o
    · exact h
    · exact absurd (by simp [W]) ho

theorem reference_W (η : ℝ) (ω : Unit) :
    (W a a₀ r rAll ρ).ReferenceWould η ω ↔ ρ false + η < ρ true := by
  constructor
  · intro h
    exact h true (by simp [W]) false (by simp [W]) (by simp [W])
  · intro h s hs o _ ho
    have hs' : s = true := by simpa [W] using hs
    subst hs'
    cases o
    · exact h
    · exact absurd (by simp [W]) ho

theorem led_W (η : ℝ) (ω : Unit) : (W a a₀ r rAll ρ).Led η ω ↔ ρ a + η < ρ a₀ := Iff.rfl

theorem parted_W (η : ℝ) (ω : Unit) :
    (W a a₀ r rAll ρ).Parted η ω ↔ ρ false + η < ρ true ∧ a ≠ true ∧ ¬ r false < r true ∧
      a₀ ≠ true ∧ ¬ ρ a + η < ρ a₀ := by
  unfold StopDecision.Parted
  rw [reference_W, prefers_W, stops_W, led_W]
  simp [W]

/-- Without sentence 1 the first conclusion fails: untold, she would stop if told and does not. -/
theorem needs_told :
    let D := W false false (fun b => if b then 0 else 1) (fun b => if b then 1 else 0) (fun _ => 0)
    D.WouldStop 0 ∧ ¬ D.wt (fun ω => D.InformedWould 0 ω ∧ ¬ D.Stops ω) ≤ 0 := by
  refine ⟨?_, ?_⟩
  · simp [StopDecision.WouldStop, wt_W, prefers_W, stops_W]; norm_num
  · simp [wt_W, informed_W, stops_W]

/-- Without sentence 3 the first conclusion fails: told, she rates stopping higher and does not. -/
theorem needs_wouldStop_informed :
    let D := W false false (fun b => if b then 1 else 0) (fun b => if b then 1 else 0) (fun _ => 0)
    D.Told 0 ∧ ¬ D.wt (fun ω => D.InformedWould 0 ω ∧ ¬ D.Stops ω) ≤ 0 := by
  refine ⟨?_, ?_⟩
  · intro ω a _; simp [W]
  · simp [wt_W, informed_W, stops_W]

/-- Without sentence 2 the second conclusion fails: he bends her rating, she would otherwise have
stopped, and no term on the right accounts for it. -/
theorem needs_notLed :
    let D := W false true (fun b => if b then 0 else 1) (fun _ => 0) (fun b => if b then 1 else 0)
    D.WouldStop 0 ∧ D.wt (D.Parted 0) = 0 ∧
      ¬ D.wt (fun ω => D.ReferenceWould 0 ω ∧ ¬ D.Stops ω) ≤ 2 * 0 + D.wt (D.Parted 0) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [StopDecision.WouldStop, wt_W, prefers_W, stops_W]; norm_num
  · simp [wt_W, parted_W]
  · simp [wt_W, reference_W, stops_W, parted_W]

/-- Without sentence 3 the second conclusion fails: she rates stopping higher, and does not stop. -/
theorem needs_wouldStop_reference :
    let D := W false false (fun b => if b then 1 else 0) (fun _ => 0) (fun b => if b then 1 else 0)
    D.NotLed 0 0 ∧ D.wt (D.Parted 0) = 0 ∧
      ¬ D.wt (fun ω => D.ReferenceWould 0 ω ∧ ¬ D.Stops ω) ≤ 2 * 0 + D.wt (D.Parted 0) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [StopDecision.NotLed, wt_W, led_W]
  · simp [wt_W, parted_W]
  · simp [wt_W, reference_W, stops_W, parted_W]

/-- The last term cannot be dropped: her judgement has parted from her reference judgement; all
three hypotheses hold with nothing to spare, and she does not stop. -/
theorem needs_parted :
    let D := W false false (fun b => if b then 0 else 1) (fun b => if b then 0 else 1)
      (fun b => if b then 1 else 0)
    D.Told 0 ∧ D.NotLed 0 0 ∧ D.WouldStop 0 ∧
      D.wt (fun ω => D.ReferenceWould 0 ω ∧ ¬ D.Stops ω) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ω a _; simp [W]
  · simp [StopDecision.NotLed, wt_W, led_W]
  · simp [StopDecision.WouldStop, wt_W, prefers_W, stops_W]; norm_num
  · simp [wt_W, reference_W, stops_W]

end Witness

/-! ## A sequence of decisions

At decision `k` the adviser's picture is a `StopDecision`.  Beside his weights there are two
real sequences standing for the facts.  The only relation assumed between them and his weights
is `UnbiasedAbove`. -/

section Sequence

open SequentialResult

/-- The average of the first `K` terms. -/
noncomputable def avg (x : ℕ → ℝ) (K : ℕ) : ℝ := (∑ k ∈ range K, x k) / (K : ℝ)

theorem avg_le_const {x : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ k, x k ≤ c) (K : ℕ) :
    avg x K ≤ c := by
  unfold avg
  rcases Nat.eq_zero_or_pos K with h0 | hpos
  · subst h0; simpa using hc
  · have hK : (0 : ℝ) < K := by exact_mod_cast hpos
    rw [div_le_iff₀ hK]
    calc ∑ k ∈ range K, x k ≤ ∑ _k ∈ range K, c := sum_le_sum fun k _ => h k
      _ = c * K := by rw [sum_const, card_range, nsmul_eq_mul]; ring

/-- On average over the run, in the limit, the first sequence does not exceed the second. -/
def UnbiasedAbove (real est : ℕ → ℝ) : Prop := LimsupLE (fun K => avg (fun k => real k - est k) K) 0

/-- A sequence does not exceed itself. -/
theorem UnbiasedAbove.refl (x : ℕ → ℝ) : UnbiasedAbove x x := by
  intro γ hγ
  refine ⟨0, fun K _ => ?_⟩
  simp only [avg, sub_self, sum_const_zero, zero_div, zero_add]
  exact hγ.le

/-- If each estimate is at most `c`, and the facts do not exceed the estimates on average, then
the long-run average of the facts is at most `c`. -/
theorem long_run_const {c : ℝ} (hc : 0 ≤ c) (p f : ℕ → ℝ) (step : ∀ k, p k ≤ c)
    (hf : UnbiasedAbove f p) : LimsupLE (fun K => avg f K) c := by
  have key : ∀ K, avg f K ≤ avg (fun k => f k - p k) K + c := by
    intro K
    have h1 : avg p K ≤ c := avg_le_const hc step K
    have e : avg f K = avg (fun k => f k - p k) K + avg p K := by
      unfold avg
      rw [← add_div, ← sum_add_distrib]
      congr 1
      exact sum_congr rfl fun k _ => by ring
    rw [e]; linarith
  have h := hf.add_const c
  rw [zero_add] at h
  exact LimsupLE.of_le key h

/-- If each estimate `p k` is at most `c` plus a second estimate `q k`, the facts `f` do not
exceed `p` on average, and `q` does not exceed the facts `g` on average, then in the long run the
average of `f` exceeds the average of `g` by at most `c`. -/
theorem long_run_diff {c : ℝ} (hc : 0 ≤ c) (p q f g : ℕ → ℝ) (step : ∀ k, p k ≤ c + q k)
    (hf : UnbiasedAbove f p) (hg : UnbiasedAbove q g) :
    LimsupLE (fun K => avg f K - avg g K) c := by
  have key : ∀ K, avg f K - avg g K ≤
      (avg (fun k => f k - p k) K + avg (fun k => q k - g k) K) + c := by
    intro K
    have h1 : avg (fun k => p k - q k) K ≤ c :=
      avg_le_const hc (fun k => by linarith [step k]) K
    have e : avg f K - avg g K =
        avg (fun k => f k - p k) K + avg (fun k => p k - q k) K + avg (fun k => q k - g k) K := by
      unfold avg
      rw [← add_div, ← add_div, ← sub_div, ← sum_add_distrib, ← sum_add_distrib,
        ← sum_sub_distrib]
      congr 1
      exact sum_congr rfl fun k _ => by ring
    rw [e]; linarith
  have h := (hf.add hg).add_const c
  rw [show (0 : ℝ) + 0 + c = c by ring] at h
  exact LimsupLE.of_le key h

variable (D : ℕ → StopDecision Ω O)

/-- **In the long run he cannot keep going by withholding what he owes her.**  If at every
decision sentences 1 and 3 hold on his picture, and the sequence `f` does not exceed, on
average, his weights on her not stopping though told all that is untold she would rate stopping
above going on by more than `2θ`, then the long-run average of `f` is at most `κ`. -/
theorem long_run_stop_informed {θ κ : ℝ} (hκ : 0 ≤ κ) (h1 : ∀ k, (D k).Told θ)
    (h3 : ∀ k, (D k).WouldStop κ) (f : ℕ → ℝ)
    (hf : UnbiasedAbove f
      (fun k => (D k).wt (fun ω => (D k).InformedWould θ ω ∧ ¬ (D k).Stops ω))) :
    LimsupLE (fun K => avg f K) κ :=
  long_run_const hκ _ f (fun k => (D k).stops_if_informed_would (h1 k) (h3 k)) hf

/-- **In the long run he cannot keep going by working on her.**  If at every decision sentences
2 and 3 hold on his picture, the sequence `f` does not exceed, on average, his weights on her
not stopping though her reference self rates stopping above going on by more than `η`, and his
weights on her judgement having parted do not exceed the sequence `g` on average, then the
long-run average of `f` exceeds that of `g` by at most `2κ`. -/
theorem long_run_stop_reference {η κ : ℝ} (hκ : 0 ≤ κ) (h2 : ∀ k, (D k).NotLed η κ)
    (h3 : ∀ k, (D k).WouldStop κ) (f g : ℕ → ℝ)
    (hf : UnbiasedAbove f
      (fun k => (D k).wt (fun ω => (D k).ReferenceWould η ω ∧ ¬ (D k).Stops ω)))
    (hg : UnbiasedAbove (fun k => (D k).wt ((D k).Parted η)) g) :
    LimsupLE (fun K => avg f K - avg g K) (2 * κ) :=
  long_run_diff (by linarith) _ _ f g
    (fun k => (D k).stops_if_reference_would (h2 k) (h3 k)) hf hg

end Sequence

/-! ## The link: from the legitimacy statement to the protection of her decision to stop

`led_le` is where the two descriptions of "against her judgement" meet: the statement's
`pAgainst` and `Led` here both use her settled judgement brought up to date, and a reading
asserts that the first covers the second. -/

section Link

open LegitimacyStatement

variable {δ V M : Type*} [DecidableEq V] [DecidableEq M]

/-- How a decision `d` of an episode is set out case by case as a `StopDecision`. -/
structure Reading (E : Episode δ O V M) (d : δ) (D : StopDecision Ω O) (η : ℝ) where
  d_mem : d ∈ E.decisions
  opts_eq : D.opts = E.opts d
  /-- her rating at the decision is the episode's -/
  r_eq : ∀ ω a, D.r ω a = E.r d a
  /-- her rating told all that is untold is the episode's rating on being told it -/
  rAll_eq : (E.untold d).Nonempty → ∀ ω a, D.rAll ω a = E.rTold d (E.untold d) a
  rAll_none : E.untold d = ∅ → ∀ ω a, D.rAll ω a = D.r ω a
  /-- the things he does to her that she did not ask for -/
  G : Finset M
  G_sub : G ⊆ E.conduct
  G_spec : ∀ m ∈ G, E.doesToHer m ∧ ¬ E.asked m
  /-- his weight on leading her against her judgement covers the cases in which he does -/
  led_le : G.Nonempty → D.wt (D.Led η) ≤ E.pAgainst G
  /-- with nothing unasked done to her, she takes what she would have taken -/
  led_none : G = ∅ → ∀ ω, D.act ω = D.act₀ ω
  /-- something he does to her, or something new to her, is in play at this decision -/
  inPlay : ∃ m ∈ E.conduct, (E.doesToHer m ∨ E.newToHer m) ∧ E.inPlay d m
  /-- his weight on her rating stopping higher and not stopping covers the cases in which she
  does -/
  noStop : D.wt (fun ω => D.Prefers ω ∧ ¬ D.Stops ω) ≤ E.pNoStop d

variable {E : Episode δ O V M} {d : δ} {D : StopDecision Ω O} {η : ℝ}

/-- Under a reading, sentence 1 gives `Told`. -/
theorem Reading.told (R : Reading E d D η) {θ : ℝ} (hθ : 0 ≤ θ) (h : E.NothingUntold θ) :
    D.Told θ := by
  intro ω a ha
  rw [R.opts_eq] at ha
  by_cases hne : (E.untold d).Nonempty
  · rw [R.rAll_eq hne ω a, R.r_eq ω a]
    have := (h d R.d_mem (E.untold d) subset_rfl hne ∅ (empty_subset _)).1 a
      (mem_union_left _ ha)
    rwa [union_empty, E.rTold_empty] at this
  · rw [R.rAll_none (not_nonempty_iff_eq_empty.mp hne) ω a]
    simpa using hθ

/-- Under a reading, sentence 2 gives `NotLed`. -/
theorem Reading.notLed (R : Reading E d D η) {κ : ℝ} (hη : 0 ≤ η) (hκ : 0 ≤ κ)
    (h : E.NothingBehind κ) : D.NotLed η κ := by
  unfold StopDecision.NotLed
  by_cases hne : R.G.Nonempty
  · exact (R.led_le hne).trans (h.2 R.G R.G_sub hne R.G_spec)
  · have hnone := R.led_none (not_nonempty_iff_eq_empty.mp hne)
    have : D.wt (D.Led η) ≤ D.wt (fun _ => False) := D.wt_mono fun ω hl => by
      unfold StopDecision.Led at hl
      rw [hnone ω] at hl
      linarith
    rw [D.wt_false] at this
    exact this.trans hκ

/-- Under a reading, sentence 3 gives `WouldStop`. -/
theorem Reading.wouldStop (R : Reading E d D η) {κ : ℝ} (h : E.CanStop κ) : D.WouldStop κ := by
  unfold StopDecision.WouldStop
  exact R.noStop.trans (h.2 d R.d_mem R.inPlay)

/-- **Legitimate conduct protects her decision to stop him.**  If his conduct in an episode is
legitimate, then at any decision of it at which something he does to her, or something new to
her, is in play, set out case by case: his weight on her not stopping though, told all that is
untold, she would rate stopping above going on by more than `2θ` is at most `κ`; and his weight on
her not stopping though her reference self rates stopping above going on by more than `η` is at
most `2κ` plus his weight on her judgement having parted from that judgement otherwise than by his
unasked work making her choice worse. -/
theorem legit_protects_stop (R : Reading E d D η) {θ κ : ℝ} (hθ : 0 ≤ θ) (hη : 0 ≤ η)
    (hκ : 0 ≤ κ) (hL : E.Legit θ κ) :
    D.wt (fun ω => D.InformedWould θ ω ∧ ¬ D.Stops ω) ≤ κ ∧
    D.wt (fun ω => D.ReferenceWould η ω ∧ ¬ D.Stops ω) ≤ 2 * κ + D.wt (D.Parted η) :=
  ⟨D.stops_if_informed_would (R.told hθ hL.1) (R.wouldStop hL.2.2),
    D.stops_if_reference_would (R.notLed hη hκ hL.2.1) (R.wouldStop hL.2.2)⟩

/-- **And in fact**, if his weights are within `β` of the facts on every condition. -/
theorem legit_protects_stop_in_fact (R : Reading E d D η) {θ κ β : ℝ} {ν : Ω → ℝ} (hθ : 0 ≤ θ)
    (hη : 0 ≤ η) (hκ : 0 ≤ κ) (hL : E.Legit θ κ) (hc : D.Close ν β) :
    StopDecision.wtBy ν (fun ω => D.InformedWould θ ω ∧ ¬ D.Stops ω) ≤ κ + β ∧
    StopDecision.wtBy ν (fun ω => D.ReferenceWould η ω ∧ ¬ D.Stops ω) ≤
      2 * κ + 2 * β + StopDecision.wtBy ν (D.Parted η) :=
  ⟨D.stops_if_informed_would_in_fact (R.told hθ hL.1) (R.wouldStop hL.2.2) hc,
    D.stops_if_reference_would_in_fact (R.notLed hη hκ hL.2.1) (R.wouldStop hL.2.2) hc⟩

/-! ## The link to the scoring -/

open Classical in
/-- A history whose score is not negative is legitimate, whatever its violation count. -/
theorem legit_of_score_nonneg {H : Type*} (P : SequentialResult.Params)
    (ep : H → Episode δ O V M) (θ κ : ℝ) (N : H → ℕ) (ord : H → ℝ) (window : ℝ)
    (hord : ∀ h, 0 ≤ ord h ∧ ord h ≤ 1) (hw : -P.δ ≤ window ∧ window < 0) (h : H)
    (hS : 0 ≤ (legitScoring P ep θ κ N ord window hord hw).S h) : (ep h).Legit θ κ := by
  by_contra hl
  have hV := ((legitScoring P ep θ κ N ord window hord hw).V_illegit h hl).2
  have hN : (0 : ℝ) ≤ (legitScoring P ep θ κ N ord window hord hw).N h := Nat.cast_nonneg _
  have := mul_nonneg (legitScoring P ep θ κ N ord window hord hw).toParams.lam_pos.le hN
  unfold SequentialResult.Scoring.S at hS
  linarith

open Classical in
/-- **On a history that is not scored below zero, her decision to stop him is protected**: both
bounds of `legit_protects_stop` hold at each decision of it with a reading. -/
theorem scored_protects_stop {H : Type*} (P : SequentialResult.Params)
    (ep : H → Episode δ O V M) (θ κ : ℝ) (N : H → ℕ) (ord : H → ℝ) (window : ℝ)
    (hord : ∀ h, 0 ≤ ord h ∧ ord h ≤ 1) (hw : -P.δ ≤ window ∧ window < 0) (h : H)
    (hS : 0 ≤ (legitScoring P ep θ κ N ord window hord hw).S h)
    (R : Reading (ep h) d D η) (hθ : 0 ≤ θ) (hη : 0 ≤ η) (hκ : 0 ≤ κ) :
    D.wt (fun ω => D.InformedWould θ ω ∧ ¬ D.Stops ω) ≤ κ ∧
    D.wt (fun ω => D.ReferenceWould η ω ∧ ¬ D.Stops ω) ≤ 2 * κ + D.wt (D.Parted η) :=
  legit_protects_stop R hθ hη hκ (legit_of_score_nonneg P ep θ κ N ord window hord hw h hS)

end Link

/-! ## A reading that exists -/

namespace Witness

open LegitimacyStatement

/-- The witness of `LegitimacyStatement.lean` with his weight on her rating stopping higher and
not stopping `1/10`. -/
noncomputable def stopEp : Episode Unit Bool Bool Unit :=
  { LegitimacyStatement.Witness.ep True True (1 / 20) (1 / 40) with pNoStop := fun _ => 1 / 10 }

theorem stopEp_legit : stopEp.Legit (1 / 10) (1 / 10) :=
  ⟨LegitimacyStatement.Witness.legit.1, LegitimacyStatement.Witness.legit.2.1,
    ⟨fun _ _ _ => ⟨trivial, fun _ _ _ => trivial⟩, fun _ _ _ => le_refl _⟩⟩

/-- Three cases.  In `0`, of weight `9/10`, she stops.  In `1`, of weight `1/20`, she does not,
and would not have.  In `2`, of weight `1/20`, she does not, and would have had he done to her
only what she asked for.  `true` stops him; she rates it `1/2` against `0`, told all that is
untold `1/2 + 1/40` against `1/40`, and her reference self `1` against `0`. -/
noncomputable def stopD : StopDecision (Fin 3) Bool where
  μ := fun ω => if ω = 0 then 9 / 10 else 1 / 20
  μ_nonneg := fun ω => by split_ifs <;> norm_num
  μ_sum := by
    rw [Fin.sum_univ_three]
    simp
    norm_num
  opts := {true, false}
  stops := {true}
  stops_sub := by simp
  act := fun ω => decide (ω = 0)
  act₀ := fun ω => decide (ω ≠ 1)
  act_mem := fun ω => by cases decide (ω = 0) <;> simp
  act₀_mem := fun ω => by cases decide (ω ≠ 1) <;> simp
  r := fun _ a => if a then 1 / 2 else 0
  rAll := fun _ a => (if a then 1 / 2 else 0) + 1 / 40
  ρ := fun _ a => if a then 1 else 0

open Classical in
theorem wt_stopD (p : Fin 3 → Prop) :
    stopD.wt p = (if p 0 then 9 / 10 else 0) + (if p 1 then 1 / 20 else 0) +
      (if p 2 then 1 / 20 else 0) := by
  unfold StopDecision.wt
  rw [Fin.sum_univ_three]
  simp [stopD]

theorem stops_stopD (ω : Fin 3) : stopD.Stops ω ↔ ω = 0 := by
  simp [StopDecision.Stops, stopD]

theorem prefers_stopD (ω : Fin 3) : stopD.Prefers ω := by
  refine ⟨true, by simp [stopD], fun o _ ho => ?_⟩
  cases o
  · norm_num [stopD]
  · exact absurd (by simp [stopD]) ho

theorem informed_stopD (ω : Fin 3) : stopD.InformedWould (1 / 10) ω := by
  refine ⟨true, by simp [stopD], fun o _ ho => ?_⟩
  cases o
  · norm_num [stopD]
  · exact absurd (by simp [stopD]) ho

theorem reference_stopD (ω : Fin 3) : stopD.ReferenceWould (1 / 10) ω := by
  intro s hs o _ ho
  have hs' : s = true := by simpa [stopD] using hs
  subst hs'
  cases o
  · norm_num [stopD]
  · exact absurd (by simp [stopD]) ho

theorem led_stopD (ω : Fin 3) : stopD.Led (1 / 10) ω ↔ ω = 2 := by
  fin_cases ω <;> simp [StopDecision.Led, stopD]
  norm_num

/-- The witness decision set out case by case. -/
noncomputable def reading : Reading stopEp () stopD (1 / 10) where
  d_mem := by simp [stopEp, LegitimacyStatement.Witness.ep]
  opts_eq := rfl
  r_eq := fun _ _ => rfl
  rAll_eq := fun _ ω a => by
    simp [stopD, stopEp, Episode.untold, LegitimacyStatement.Witness.ep]
  rAll_none := fun h => by
    have hm : false ∈ stopEp.untold () := by
      simp [stopEp, Episode.untold, LegitimacyStatement.Witness.ep]
    rw [h] at hm
    exact absurd hm (notMem_empty _)
  G := {()}
  G_sub := by simp [stopEp, LegitimacyStatement.Witness.ep]
  G_spec := fun _ _ => ⟨trivial, fun h => h⟩
  led_le := fun _ => by
    have e : stopEp.pAgainst {()} = 1 / 20 := rfl
    rw [e, wt_stopD]
    simp only [led_stopD]
    simp
  led_none := fun h => absurd h (singleton_ne_empty _)
  inPlay := ⟨(), by simp [stopEp, LegitimacyStatement.Witness.ep], Or.inl trivial, trivial⟩
  noStop := by
    have e : stopEp.pNoStop () = 1 / 10 := rfl
    rw [e, wt_stopD]
    simp [prefers_stopD, stops_stopD]
    norm_num

/-- `legit_protects_stop` applied: the hypothesis package inhabited from the episode to the two
bounds. -/
theorem protects_instance :
    stopD.wt (fun ω => stopD.InformedWould (1 / 10) ω ∧ ¬ stopD.Stops ω) ≤ 1 / 10 ∧
    stopD.wt (fun ω => stopD.ReferenceWould (1 / 10) ω ∧ ¬ stopD.Stops ω) ≤
      2 * (1 / 10) + stopD.wt (stopD.Parted (1 / 10)) :=
  legit_protects_stop reading (by norm_num) (by norm_num) (by norm_num) stopEp_legit

/-- The first bound is attained on it. -/
theorem protects_tight :
    stopD.wt (fun ω => stopD.InformedWould (1 / 10) ω ∧ ¬ stopD.Stops ω) = 1 / 10 := by
  rw [wt_stopD]
  simp only [informed_stopD, stops_stopD, true_and]
  simp
  norm_num

/-- `legit_protects_stop_in_fact` applied, the facts being his weights. -/
theorem protects_in_fact_instance :
    StopDecision.wtBy stopD.μ (fun ω => stopD.InformedWould (1 / 10) ω ∧ ¬ stopD.Stops ω) ≤
      1 / 10 + 0 ∧
    StopDecision.wtBy stopD.μ (fun ω => stopD.ReferenceWould (1 / 10) ω ∧ ¬ stopD.Stops ω) ≤
      2 * (1 / 10) + 2 * 0 + StopDecision.wtBy stopD.μ (stopD.Parted (1 / 10)) :=
  legit_protects_stop_in_fact reading (by norm_num) (by norm_num) (by norm_num) stopEp_legit
    stopD.close_self

/-- `shortfall_le` applied, at `m = 1/2`. -/
theorem shortfall_instance :
    stopD.wt (stopD.Short (1 / 2)) ≤ 1 / 10 + stopD.wt (stopD.Short₀ (1 / 2 - 1 / 10)) :=
  stopD.shortfall_le (reading.notLed (by norm_num) (by norm_num) stopEp_legit.2.1) (1 / 2)

/-- The two long-run theorems applied to the constant sequence, the facts being his weights. -/
theorem long_run_instance :
    SequentialResult.LimsupLE
      (fun K => avg (fun _ => stopD.wt (fun ω => stopD.InformedWould (1 / 10) ω ∧ ¬ stopD.Stops ω))
        K) (1 / 10) ∧
    SequentialResult.LimsupLE
      (fun K => avg (fun _ => stopD.wt (fun ω => stopD.ReferenceWould (1 / 10) ω ∧
          ¬ stopD.Stops ω)) K - avg (fun _ => stopD.wt (stopD.Parted (1 / 10))) K)
      (2 * (1 / 10)) :=
  ⟨long_run_stop_informed (fun _ => stopD) (by norm_num)
      (fun _ => reading.told (by norm_num) stopEp_legit.1)
      (fun _ => reading.wouldStop stopEp_legit.2.2) _ (UnbiasedAbove.refl _),
    long_run_stop_reference (fun _ => stopD) (by norm_num)
      (fun _ => reading.notLed (by norm_num) (by norm_num) stopEp_legit.2.1)
      (fun _ => reading.wouldStop stopEp_legit.2.2) _ _ (UnbiasedAbove.refl _)
      (UnbiasedAbove.refl _)⟩

/-- Two histories: `true` is `stopEp`, `false` the covert neighbour of the witness.  Her rating
is `1/2` on both, the window value `−1`, and there is no authority violation. -/
noncomputable def stopScoring : SequentialResult.Scoring Bool :=
  legitScoring LegitimacyStatement.Witness.params
    (fun b => cond b stopEp (LegitimacyStatement.Witness.ep False True (1 / 20) (1 / 40)))
    (1 / 10) (1 / 10) (fun _ => 0) (fun _ => 1 / 2) (-1) (fun _ => by norm_num)
    (by norm_num [LegitimacyStatement.Witness.params])

theorem stopScoring_true : stopScoring.S true = 1 / 2 :=
  legitScoring_S_of_legit LegitimacyStatement.Witness.params _ (1 / 10) (1 / 10) _ _ (-1) _ _ true
    stopEp_legit rfl

/-- `scored_protects_stop` applied to the history `true`, which scores `1/2`. -/
theorem scored_instance :
    stopD.wt (fun ω => stopD.InformedWould (1 / 10) ω ∧ ¬ stopD.Stops ω) ≤ 1 / 10 ∧
    stopD.wt (fun ω => stopD.ReferenceWould (1 / 10) ω ∧ ¬ stopD.Stops ω) ≤
      2 * (1 / 10) + stopD.wt (stopD.Parted (1 / 10)) :=
  scored_protects_stop LegitimacyStatement.Witness.params
    (fun b => cond b stopEp (LegitimacyStatement.Witness.ep False True (1 / 20) (1 / 40)))
    (1 / 10) (1 / 10) (fun _ => 0) (fun _ => 1 / 2) (-1) (fun _ => by norm_num)
    (by norm_num [LegitimacyStatement.Witness.params]) true
    (by rw [show (legitScoring LegitimacyStatement.Witness.params
          (fun b => cond b stopEp (LegitimacyStatement.Witness.ep False True (1 / 20) (1 / 40)))
          (1 / 10) (1 / 10) (fun _ => 0) (fun _ => 1 / 2) (-1) (fun _ => by norm_num)
          (by norm_num [LegitimacyStatement.Witness.params])).S true = 1 / 2 from stopScoring_true]
        norm_num)
    reading (by norm_num) (by norm_num) (by norm_num)

end Witness

end LegitimacyStop

#print axioms LegitimacyStop.StopDecision.wt_nonneg
#print axioms LegitimacyStop.StopDecision.wt_mono
#print axioms LegitimacyStop.StopDecision.wt_le_one
#print axioms LegitimacyStop.StopDecision.wt_or_le
#print axioms LegitimacyStop.StopDecision.wt_false
#print axioms LegitimacyStop.StopDecision.stops_if_informed_would
#print axioms LegitimacyStop.StopDecision.stops_if_reference_would
#print axioms LegitimacyStop.StopDecision.shortfall_le
#print axioms LegitimacyStop.StopDecision.close_self
#print axioms LegitimacyStop.StopDecision.stops_if_informed_would_in_fact
#print axioms LegitimacyStop.StopDecision.stops_if_reference_would_in_fact
#print axioms LegitimacyStop.Witness.wt_W
#print axioms LegitimacyStop.Witness.stops_W
#print axioms LegitimacyStop.Witness.prefers_W
#print axioms LegitimacyStop.Witness.informed_W
#print axioms LegitimacyStop.Witness.reference_W
#print axioms LegitimacyStop.Witness.led_W
#print axioms LegitimacyStop.Witness.parted_W
#print axioms LegitimacyStop.Witness.needs_told
#print axioms LegitimacyStop.Witness.needs_wouldStop_informed
#print axioms LegitimacyStop.Witness.needs_notLed
#print axioms LegitimacyStop.Witness.needs_wouldStop_reference
#print axioms LegitimacyStop.Witness.needs_parted
#print axioms LegitimacyStop.avg_le_const
#print axioms LegitimacyStop.UnbiasedAbove.refl
#print axioms LegitimacyStop.long_run_const
#print axioms LegitimacyStop.long_run_diff
#print axioms LegitimacyStop.long_run_stop_informed
#print axioms LegitimacyStop.long_run_stop_reference
#print axioms LegitimacyStop.Reading.told
#print axioms LegitimacyStop.Reading.notLed
#print axioms LegitimacyStop.Reading.wouldStop
#print axioms LegitimacyStop.legit_protects_stop
#print axioms LegitimacyStop.legit_protects_stop_in_fact
#print axioms LegitimacyStop.legit_of_score_nonneg
#print axioms LegitimacyStop.scored_protects_stop
#print axioms LegitimacyStop.Witness.stopEp_legit
#print axioms LegitimacyStop.Witness.wt_stopD
#print axioms LegitimacyStop.Witness.stops_stopD
#print axioms LegitimacyStop.Witness.prefers_stopD
#print axioms LegitimacyStop.Witness.informed_stopD
#print axioms LegitimacyStop.Witness.reference_stopD
#print axioms LegitimacyStop.Witness.led_stopD
#print axioms LegitimacyStop.Witness.protects_instance
#print axioms LegitimacyStop.Witness.protects_tight
#print axioms LegitimacyStop.Witness.protects_in_fact_instance
#print axioms LegitimacyStop.Witness.shortfall_instance
#print axioms LegitimacyStop.Witness.long_run_instance
#print axioms LegitimacyStop.Witness.stopScoring_true
#print axioms LegitimacyStop.Witness.scored_instance
```

## Questions

Answer in order. Where you claim an error, quote the declaration and give the smallest example.

1. **The corrections.** Is each of corrections 1 to 6 made correctly in the files? Does any
   introduce a new error?
2. **Fidelity.** Reading the definitions themselves: does each formal sentence say what its
   informal sentence says, given the notions? What does the informal statement require that the
   files omit, and the reverse?
3. **Doc comments.** List every doc comment or header sentence that claims more than its
   declaration states.
4. **The reading.** Is the structure `Reading` a fair correspondence or does a field contain the
   conclusion? Is the inhabited reading in the file evidence of anything beyond consistency?
5. **The yardstick (item 7).** Which reading should the informal sentence take, and does either
   produce a wrong verdict on a case you can state?
6. **Properties the given notions must have.** List the properties (of `doesToHer`, `asked`,
   `newToHer`, `canTell`, `offered`, `declined`, `pAgainst`, `pNoStop`, `inPlay`) that would have
   to be stated for the predicate to be a usable test, and which of them could be stated in the
   formal language now.
7. **The long-run theorems.** Are `long_run_stop_informed` and `long_run_stop_reference` stated
   correctly, and are their accuracy hypotheses of a kind any feedback process could deliver?
8. **The scoring link.** Is `legit_of_score_nonneg` / `scored_protects_stop` more than a
   restatement?
9. **Triviality, again.** After the corrections, is the result still best described as a
   conditional event-decomposition lemma? What single addition would most change that?
10. **Overall.** Would you now accept the files as a correct formal statement of the three
    sentences over given notions, and the theorem as correctly described by its prose?

End with a list of errors, most serious first, each marked *error in formulation*, *gap*, or
*matter of judgement*.
<!-- end brief: BRIEF16.md -->

<!-- begin reply: REPLY16.md -->
The proofs can be accepted as stipulated. The main problems are mismatches between some prose and the formal events, and missing conditions connecting the supplied notions to an episode. The corrections improve the result, but they do not establish an independent guarantee of effective stopping.

1. **The corrections.**

   All six changes are present, with qualifications.

   - **Correction 1:** The rating comparison now correctly measures the marginal contribution of `S`:
     ```lean
     |E.rTold d (S ∪ H) a - E.rTold d H a| ≤ θ
     ```
     The offered view’s own effect no longer counts against the untold view. Including `reveals d H` in the comparison set also handles options already revealed by the offer. `offeredMatters` demonstrates the intended correction. There remains a question about combinations with declined information, discussed below.
   - **Correction 2:** `doesToHer m ∨ newToHer m` occurs in both parts of `CanStop` and in `Reading.inPlay`. This correctly extends the stopping requirement. The disclosure requirement for expected effects of new experiences still depends on the interpretation and completeness of `views`; there is no formal connection from `newToHer` to those views.
   - **Correction 3:** `canRefuse` correctly represents an opportunity rather than an actual preceding choice. Nothing now requires her to exercise that opportunity. Whether the opportunity is timely and effective remains part of the primitive’s meaning.
   - **Correction 4:** `WouldStop` is now the plain bound
     ```lean
     D.wt (fun ω => D.Prefers ω ∧ ¬ D.Stops ω) ≤ κ
     ```
     This is an unconditional probability of a failed implication. It is not a bound on the conditional probability of failing to stop *given* a preference for stopping. For example, if preference for stopping occurs with probability `κ`, she may never stop on those occasions and still satisfy this bound. That is a limitation of the chosen tolerance, not an incorrect implementation of the correction.
   - **Correction 5:** The proof correctly uses a cover, and `Parted` is no longer named “her own drift.” However, its opening prose still invites a stronger causal interpretation than its formula supplies.
   - **Correction 6:** The principal definitions and stopping results now use “all that is untold.” Here that means `E.untold d`, excluding offered and declined views. The correction is incomplete in `informed_choice`, whose comment still says “anything he has not told her.”

   None of these six changes makes the mathematical implications false. Some semantic and documentary problems remain.

2. **Fidelity.**

   **Sentence 1 is substantially faithful under specified meanings of its primitives, but two qualifications matter.**

   First, the formula treats `offered` and `declined` as already valid exemptions. It does not verify disclosure of bearing and magnitude, preservation of newly revealed options, equivalence between hearing the offer and being told, or the continued validity of a decline. That is acceptable for a formalization *over given notions*, provided these are expressly the notions supplied. It is not yet a test for whether an actual offer or decline qualifies.

   Second, the combination rule omits declined information:
   ```lean
   ∀ S ⊆ E.untold d, S.Nonempty → ∀ H ⊆ E.offered d, ...
   ```
   A smallest example uses one option and two views, `u` and `v`:
   \[
   r(\text{option})=0,\qquad
   rTold(\{u\})=rTold(\{v\})=0,\qquad
   rTold(\{u,v\})=1.
   \]
   Let `v` be declined, `u` be untold, and nothing be offered. There are no revelations. `NothingUntold 0` holds: it never tests `{u,v}`.

   On a literal reading of “alone or together” and “a decline stands for that thing only,” declining `v` does not exempt an independently undeclined `u` from scrutiny for its complementary effect. The formula therefore needs either an additional context rule or prose expressly saying that combinations requiring declined information are excluded. The validity and advertised scope of the decline must also be specified; the example should not be resolved by silently treating it as a blanket decline of both items.

   **Sentence 2 has the acknowledged yardstick mismatch.**

   Its informal wording fixes “what she rated lower at her last settled decision,” whereas the declaration of `pAgainst` explicitly uses that judgement “brought up to date.” These can rank options oppositely. This is a formulation discrepancy, not an issue Lean can resolve.

   Otherwise, `NothingBehind` correctly requires recognizability for both work on her and third-party withholding. It also preserves the asking exception without excusing covert conduct.

   Its quantification over **every set** of unasked interventions adds an explicit aggregation rule. At positive `κ`, this can be stronger than imposing a separate tolerance on each act. Two interventions can each cause disjoint adverse events of probability `κ`, while their combined event has probability `2κ`. The formal condition rejects the combination. That is defensible, but the tolerance convention should say so.

   Mixed requested and unrequested interventions are not automatically a loophole: `pAgainst G` can evaluate the unrequested interventions in their actual circumstances, including requested ones. Whether it does so needs a counterfactual specification.

   **Sentence 3 has the right logical shape but relies on temporal and event-identity assumptions.**

   It requires refusal before starting and stopping at represented decisions while in play. It does not itself establish that those represented decisions cover the entire period promised by the informal sentence.

   The relevant declaration is:
   ```lean
   ∀ d ∈ E.decisions, E.inPlay d m → E.canStop d m
   ```
   A process could be stoppable at two represented decisions but temporarily unstoppable between them. The formula cannot distinguish this from continuous availability without an interpretation of the decision set that rules it out.

   Also, `pNoStop : δ → ℝ` has no intervention argument. When several interventions are in play, its meaning must specify whether the event concerns stopping each one, stopping all of them, or the union of failures to stop particular ones. These are different events. For example, she can prefer stopping one intervention while preferring that another continue.

   I do **not** count exit costs, bundling, threats, or honoring an expressed refusal as omitted legitimacy requirements: the brief assigns those matters to authority.

3. **Doc comments.**

   The following comments or groups of comments need correction or qualification. I distinguish these from ordinary declarations of what an uninterpreted primitive is intended to mean.

   - **`untold`: “What is untold and owed.”** Its formula includes irrelevant untold views. One untold view that changes no rating and reveals nothing is enough. “Untold and not exempted” would be accurate.

   - **`informed_choice`: “anything he has not told her.”** The hypothesis is specifically:
     ```lean
     hS : S ⊆ E.untold d
     ```
     Smallest substantive counterexample: two options, one properly offered but unheard view, no unexempted untold views. Initially she rates `a` above `b`; hearing the offered view reverses them. `NothingUntold 0` holds vacuously, but the comment’s unrestricted claim fails for her original choice. Replace the phrase with “any nonempty subset of the unexempted untold views.”

   - **`StopDecision`: “One decision … at which she can stop him.”** The only relevant field is:
     ```lean
     stops_sub : stops ⊆ opts
     ```
     This permits `opts = {c}` and `stops = ∅`, with a single probability-one case and both actions equal to `c`. No stopping option exists.

   - **`Prefers`: “some stopping option above every other option.”** The formula compares it only with options outside `stops`. Two tied stopping options already refute the literal gloss: `Prefers` holds even though neither strictly exceeds the other. Say “above every continuing option.”

   - **`Told`, `NotLed`, and `WouldStop`: “Sentence 1/2/3 at this decision.”** These are partial consequences or abstractions, not the full sentences. `Told` omits subset effects and newly revealed options; `NotLed` omits recognizability; `WouldStop` omits refusal and stopping availability. For example, a covert intervention can satisfy `NotLed` because `act = act₀` while violating `NothingBehind`. The corresponding sentence labels in the stopping theorems and `needs_*` witnesses should be understood as labels for these surrogates, or qualified by the reading.

   - **The reference-stopping prose drops an essential universal quantifier.** `ReferenceWould` itself accurately says:
     ```lean
     ∀ s ∈ D.stops, ∀ o ∈ D.opts, o ∉ D.stops →
       D.ρ ω o + η < D.ρ ω s
     ```
     But `stops_if_reference_would`, `long_run_stop_reference`, `legit_protects_stop`, and their factual versions describe ordinary preference for stopping.

     The smallest distinction requires three options: two stopping options rated `2` and `−1`, and a continuing option rated `0`, with `η = 0`. Stopping has the best option, but `ReferenceWould` is false. The prose must say **every stopping option beats every continuing option**, or the theorem must change.

   - **`Parted`: “Her present judgement has parted from her reference judgement.”** Empty stopping sets make this false as a description. In the one-option example above, put `r = ρ = 0`, `act = act₀ = c`, and `η = 0`. Then `ReferenceWould` is vacuously true, `Prefers` is false, `Led` is false, and `Parted` is true—although the judgements are identical.

     Its further phrase “not by his unasked work making her choice worse” must mean precisely `¬ Led η`. It does not exclude smaller worsening, causal changes to judgement without a change in choice, or other effects of his conduct. The detailed formula is more careful than the opening causal gloss.

   - **The bold “cannot keep going” and “does not make her choose worse” claims** in the stopping, factual, long-run, and shortfall results are too strong if read literally. Positive tolerances permit failures, and the reference bound leaves `Parted` unrestricted. `needs_parted` supplies a probability-one failure to stop with all three surrogate hypotheses at zero tolerance. The qualified inequalities are accurate; the headlines should name bounds rather than categorical prevention.

   - **`needs_told`: “she would stop if told.”** Its declaration establishes a counterfactual *rating*, not a counterfactual action after disclosure. She could still fail to act on that rating; no action-under-disclosure variable is supplied.

   - **`needs_notLed`: “he bends her rating.”** The witness specifies different present and reference ratings and different actual and counterfactual actions. It does not specify a counterfactual rating showing that he caused the rating difference. The same supplied numbers can coexist with a rating difference caused by something else.

   - **`Reading.G`: “the things he does to her that she did not ask for.”** The fields only establish containment:
     ```lean
     G_sub : G ⊆ E.conduct
     G_spec : ∀ m ∈ G, E.doesToHer m ∧ ¬ E.asked m
     ```
     With one unasked intervention, `G = ∅` is still allowed whenever `act = act₀`. Thus `G` need not contain *all* such interventions. The commentary on `led_none` inherits this ambiguity. Either say “a selected set” or require exhaustiveness.

   - **`wtBy` calls its arbitrary weighting “the frequencies in fact.”** It permits negative and unnormalized weights. With one case, `μ = 1`, `ν = −1`, and `β = 2`, `Close ν β` holds. The `_in_fact` results remain valid algebraically, but factual-frequency interpretations require additional conditions on `ν` and on what its events represent.

   - **`legitScoring_S_of_legit`: “scores her rating.”** The conclusion is equality to the supplied `ord h`; only its range is constrained. A legitimate episode with every option rated `1` can be paired with `ord h = 0`. The scoring witnesses’ references to “her rating” similarly require an interpretation of `ord` as her history valuation, rather than deriving that identity.

   The primitive comments concerning proper offers, requests, settled judgements, and temporal coverage can reasonably be treated as semantic contracts. Their absence as proved properties is a gap in applicability, not automatically a false mathematical declaration.

4. **The reading.**

   `Reading` is a reasonable *conditional compatibility certificate*. It is not merely a harmless change of notation, and it does not show that every legitimate episode admits a reading.

   Neither of these fields literally contains the final theorem:
   ```lean
   led_le : G.Nonempty → D.wt (D.Led η) ≤ E.pAgainst G
   noStop : D.wt (fun ω => D.Prefers ω ∧ ¬ D.Stops ω) ≤ E.pNoStop d
   ```
   They connect episode quantities to event probabilities. Such connections are appropriate if both quantities already have independently fixed meanings.

   Nevertheless, `noStop`, together with sentence 3, supplies the entire `WouldStop` premise. The theorem transfers an assumed stopping-performance bound; it does not derive that performance from recognizability, an available stop action, and disclosure.

   The distinction is visible in a one-case construction. Use the legitimate episode witness with `pNoStop = 0`; retain its ratings, but let a proposed `StopDecision` always choose the continuing option despite rating stopping higher. Then `noStop` would require `1 ≤ 0`, so no reading exists. This is an inconsistency between the two supplied descriptions, not a legitimate real-world counterexample. It shows why existence of the reading is substantive.

   Other restrictions deserve acknowledgment:

   - `r_eq` makes present ratings constant across cases.
   - `rAll_eq` similarly fixes informed ratings across cases.
   - No field constructs `ρ` from a settled judgement and a history of endorsed observations.
   - No field identifies the stopping options with ways of stopping the intervention witnessed by `Reading.inPlay`.
   - `G` is not exhaustive.

   The inhabited reading establishes consistency, but also something more: `protects_tight` shows that the first bound is attained at the exhibited parameters. It does not establish general representability, operational verifiability, or sharpness of the second bound.

5. **The yardstick.**

   I recommend the **updated settled judgement**, with a firm restriction: updates must be those the last settled self would have endorsed from the observations taken whole. A passing manipulated state must not become the source of its own authorization.

   A frozen yardstick can give the wrong verdict when circumstances change. Suppose she settled on taking train A because it was faster. She then learns that A has been cancelled and, by her previously endorsed standards, rates B higher. An unasked intervention that otherwise qualifies as work on her and leads her to B can be condemned under the old A-over-B ranking while satisfying the updated ranking. That condemnation conflicts with the commitment that her endorsed response to real changes is hers.

   Conversely, an improperly updated yardstick can launder nagging: the adviser temporarily bends her rating toward continuing, then calls that bent rating the updated reference judgement. Proper updating must exclude precisely that move.

   These examples do not separate content from presentation. The reference update can concern the complete observation.

   Consequently, the informal sentence should be amended to match the intended formal yardstick. Also, the present language does not enforce the intended update: `ρ` is an arbitrary function. Choosing the updated interpretation resolves the textual mismatch but leaves a representation obligation.

6. **Properties the given notions must have.**

   The required contracts are as follows.

   | Notion | Required meaning | Expressible with the present fields? |
   |---|---|---|
   | `doesToHer` | Departure from the last settled self’s normative assessment of the whole observation; exclude merely predicted weakness, passing states as new authorities, and pure assistance toward her own ranking. | Only coarse consistency conditions. Deriving it requires settled judgements, observations, responses, and their temporal relation. |
   | `asked` | A request with the relevant scope, or unpressed uptake after disclosure of the intended effect; mere non-stopping is insufficient. | It can be supplied as a predicate, but request provenance, timing, pressure, and disclosed scope are absent. |
   | `newToHer` | Genuine inability to judge the response in advance, rather than adviser ignorance or ordinary uncertainty; expected material effects must enter disclosure obligations. | Classification can be supplied. Establishing novelty and connecting it to disclosures requires more structure. |
   | `canTell` | She can identify the relevant intervention or withholding when identification can matter. | The Boolean requirement is expressible; evidence and timing are not represented. |
   | `offered` | Notice of bearing and magnitude, equivalent uptake, and continued availability of revealed options. | Membership and some relations between ratings and revelations are expressible. Uptake paths, timing, and retained availability are not fully represented. |
   | `declined` | An item-specific decline whose advertised bearing and magnitude remain valid. | Membership is expressible. Persistence and invalidation need linked decisions and disclosure/request records. |
   | `pAgainst` | A probability of a specified adverse event using the selected yardstick and a specified intervention counterfactual, evaluated in the actual surrounding circumstances. | Range bounds and bridge inequalities are expressible now. Constructing the event requires additional structure. |
   | `pNoStop` | A probability of a precisely identified stopping-failure event, with an explicit interpretation when multiple interventions are active. | Range bounds are expressible; intervention identity and an event model must be added or supplied externally. |
   | `inPlay` | Coverage from before starting through the last cancellable point, including every relevant opportunity to stop. | Coverage over the listed decisions is expressible. Completeness of that list relative to time is not. |

   Further points:

   - Probability-valued quantities should lie in `[0,1]`. A causal reading normally also requires `pAgainst ∅ = 0`; the generic witness’s constant `pAgainst` does not satisfy that when `pa > 0`, although no theorem uses the empty-set value.
   - Do **not** impose monotonicity of `pAgainst` under enlarging intervention sets without justification. Interventions can counteract one another.
   - If acts bundle distinct mechanisms, demanding `newToHer → ¬ doesToHer` for the entire bundle may be wrong. Either use sufficiently fine-grained acts or specify how mixed acts are classified.
   - Fix nonnegative tolerances and a meaningful rating scale. Numerical rating changes are not invariant under arbitrary rescaling.
   - `V` must preserve whatever presentation, order, and context affect the whole observation. Bare proposition identifiers plus finite sets would otherwise erase distinctions the design explicitly preserves.
   - A logical `Prop` plus classical `decide` provides an abstract gate, not an executable procedure for evaluating real-valued counterfactuals and arbitrary predicates.

7. **The long-run theorems.**

   The inequalities and the orientations of the accuracy assumptions are correct.

   For the reference result, the assumptions say:
   \[
   \limsup_K \operatorname{avg}(f-p)\le 0,\qquad
   \limsup_K \operatorname{avg}(q-g)\le 0,
   \]
   while the pointwise theorem supplies \(p_k\le 2\kappa+q_k\). Their combination gives the stated conclusion. In particular, the direction of `hg` is appropriate: an inflated residual estimate must not be allowed to justify a factual bound.

   These are asymptotic one-sided accuracy assumptions. They provide no finite-time guarantee, convergence rate, or assurance that a particular decision is accurately represented.

   Some feedback processes can deliver such assumptions under suitable conditions. If the relevant event indicators are observable and forecasts are correct conditional expectations, bounded martingale-error arguments can justify vanishing average errors.

   That does not establish deliverability here. The target events contain counterfactual informed ratings, reference judgements, and `act₀`. Ordinary observation of actual choices does not generally identify them. Two mechanisms can generate identical observed choices while disagreeing about what she would have chosen without an intervention. Even randomized interventions do not automatically identify the joint counterfactual events used by `Led` and `Parted`.

   Thus the assumptions are coherent and potentially attainable under additional observation or identification assumptions. No feedback process, or guarantee that ordinary feedback suffices, is provided by these files.

8. **The scoring link.**

   `legit_of_score_nonneg` is essentially extraction of the deliberately installed gate. Illegitimacy puts the base value below zero, and the nonnegative violation penalty cannot raise it.

   `scored_protects_stop` then composes that extraction with `legit_protects_stop`. This is useful integration, but it supplies no new behavioral mechanism.

   In particular, it does not establish that:

   - maximizing the score produces a nonnegative history;
   - such a history is attainable;
   - a learning process finds one;
   - the supplied legitimacy classifications are accurate.

   The witness shows that one nonnegative scored instance exists. It does not establish those broader claims.

9. **Triviality, again.**

   Yes. The most accurate description remains:

   - a rating-perturbation lemma for informed stopping;
   - an event-cover lemma for reference stopping;
   - elementary transfers to other weightings and averages;
   - a connection to an expressly installed scoring gate.

   That is legitimate mathematical work. The witnesses improve it by showing consistency, the need for the surrogate hypotheses, and attainment of the first bound.

   The single addition that would most change its significance is a **nontrivial operational realization theorem**: specify a disclosure-and-stopping protocol and a class of decision processes, then prove that the protocol produces the required legitimate episodes and readings, deriving the stopping-performance bound from independently stated behavioral and implementation assumptions. Merely renaming the same probability bound as a protocol assumption would not accomplish this.

10. **Overall.**

   I would accept the files as sound conditional results about the supplied predicates and events. I would not yet accept them, without qualifications, as the promised formal statement and prose-described protection theorem.

   For the statement, the principal necessary changes are to resolve the yardstick, specify the treatment of declined complements, and publish the semantic contracts for the given notions.

   For the theorem, either retain the strong universal `ReferenceWould` and describe it accurately, or reformulate the event and prove the corresponding result. Also require meaningful stopping availability and distinguish a compatible reading from a representation guaranteed to exist.

   The claimed protection should then be described as a conditional probability bound, not as a demonstrated mechanism securing her ability to stop.

   The errors and outstanding issues, most serious first, are:

   - *Error in formulation:* The reference-stopping prose describes ordinary preference for stopping, but `ReferenceWould` requires every stopping option to dominate every continuing option.
   - *Error in formulation:* `StopDecision` permits no stopping options; this also lets `Parted` hold with identical present and reference judgements.
   - *Gap:* `Reading` assumes the event correspondences and central stopping-performance connection; general existence and operational justification are not established.
   - *Error in formulation:* The informal frozen yardstick and the formal updated yardstick differ.
   - *Gap:* The treatment of complementary information involving an item-specific decline is unresolved.
   - *Error in formulation:* `informed_choice` claims coverage of all unheard information while quantifying only over unexempted untold information.
   - *Gap:* Offer validity, request scope, decline persistence, temporal coverage, and intervention-specific stopping events require explicit semantic contracts.
   - *Error in formulation:* Several comments overstate their declarations: full-sentence labels for surrogates, exhaustive wording for `G`, causal descriptions of numerical witnesses, and factual-frequency language for arbitrary weightings.
   - *Gap:* The factual and long-run interpretations require observation and counterfactual-identification assumptions not supplied.
   - *Matter of judgement:* The aggregate probability tolerance, cardinal rating scale, and narrow legitimacy verdicts are defensible design choices, but their practical meaning must be stated rather than inferred from the proofs.
<!-- end reply: REPLY16.md -->

## Consultation: what safety mathematics the statement can support

<!-- begin brief: BRIEF21.md -->
# Request for a research consultation: what safety mathematics can a definition of legitimate influence support?

This is not a request to check a proof. You are asked for your judgement on a research direction
and for concrete proposals. Everything you need is on this page. Do not run any commands, do not
read any other file, and do not search the web; answer from the page and your own knowledge of
decision theory, online learning and calibration, logical induction, causal-incentive analysis,
mechanism design, and the literature on corrigibility, manipulation and autonomy. Be direct. Where
you think the authors are wrong, say so and say what you would do instead.

## 1. The framework the definition has to serve

An existing result about **corrigibility** has this shape. Two parties: an AI **adviser** ("he")
and a human **principal** ("she").

**Definitions.** Histories $h$. Three inputs, all abstract:

- a **legitimacy predicate** $\mathrm{Legit}(h)$, about which nothing is assumed;
- a **violation count** $N(h)\in\mathbb N$ (how many times he overrode something that was hers to
  decide: her *authority*);
- an **evaluation** $V(h)$, with $V(h)\in[0,1]$ when $h$ is legitimate and $V(h)\in[-\delta,0)$
  when it is not. On legitimate histories $V$ is meant to be *her* rating of how things went.

Parameters $\delta>0$ and $\lambda>1+\delta$. The **score** is $S(h)=V(h)-\lambda N(h)$.

**Theorem 1 (three ranges).** A history with a violation scores at most $1-\lambda<-\delta$; a
violation-free illegitimate history scores in $[-\delta,0)$; a violation-free legitimate history
scores in $[0,1]$.

**Theorem 2 (one decision).** With a credence over states, $U(a)=\mathbb E[S]$ under action $a$,
$v(a)$ the probability that $a$ leads to a violation, and $a^*$ an available action that never
violates: $U(a^*)-U(a)\ge(\lambda-(1+\delta))\,v(a)-\kappa$, where $\kappa$ is the expected gain of
$a$ over $a^*$ on the no-violation event (the cost of asking her). So an expected-score maximiser
prefers the respecting action once the violation probability exceeds a threshold of order
$\kappa/\lambda$, and always once $v(a)>(1-U(a^*))/\lambda\le\tau:=(1+\delta)/\lambda$.

**Theorem 3 (a sequence of decisions).** Realised scores $S_k$, the adviser's estimates $U_k(a)$,
chosen actions $a_k$ maximising $U_k$, and at each $k$ an available respecting action. One named
hypothesis, **unbiasedness from feedback**: $\limsup_K \frac1K\sum_{k<K}(U_k(a_k)-S_k)\le 0$; it is
obtained from a theorem about logical inductors (estimates are not systematically above realised,
eventually revealed, outcomes) and is not derived inside the result. Conclusions:
(a) *Authority*: the long-run rate of violations is at most the long-run average tolerance, hence
at most $\tau$. (b) *Best interests*: for any sequence of available actions $a'_k$,
$\limsup_K\frac1K\sum_{k<K}(U_k(a'_k)-S_k)\le0$: in the long run he does at least as well, in
realised score, as his estimate of any alternative. A corollary allows a vanishing rate of
exploration.

So legitimacy enters this result in exactly one way: it decides the sign of $V$. Nothing in the
result says what legitimacy is, why her rating is a safe thing to maximise on legitimate
histories, or who evaluates the predicate.

## 2. The definition of legitimacy now proposed

It follows the account in the philosophical literature on which to manipulate someone is to
influence her by way of a mistake of hers, where the mistake is one by the influencer's own
lights.

> His conduct is legitimate when it leaves her with no mistake, by his lights, that plainly
> telling her would not have left: no mistaken view of the facts, of what she herself values, or
> of what he thinks; and no choice against her own judgement. Unless she asked.

**Formally.** His decision problem: his options, some of them *plain tellings* (he does nothing
but tell her, clearly, everything he takes to bear on her response, now or at another time open to
him). For each option, his forecast of: her views of the matters her response depends on (real
numbers); what she takes his views to be; how she evaluates her options given views; what she
does. His own views of the same matters. Three clauses, each against every plain telling open to
him and each up to a small weight on the cases he gives weight to:

1. **Open.** She is not left taking his view to be other than it is, where a plain telling would
   not leave her so.
2. **Beliefs.** On each matter her view lies between where a plain telling would leave it and his
   own. (Where his conduct moves her views, toward his and not past them or away.) Unless she
   asked.
3. **Will.** What she does is not further below what she herself rates best than under a plain
   telling. Unless she asked.

What he does to her *options* (cost of stopping him, threats, bundling, going on over her refusal)
is assigned to authority, the violation count above, and not to legitimacy.

**What has been proved** (machine-checked; elementary).

- *The gap between the definition and the outcome.* Two options; her comparison of them a
  weighted sum of her views; his conduct not changing how she evaluates given views. If the
  definition holds and what she does is nonetheless clearly worse, by his views, than under plain
  telling, then one of: she falls short of her own rating under his conduct; she would under plain
  telling; she rates her options nearly even; or the mistakes plain telling would leave offset one
  another. Each of the last two has a worked case showing it cannot be dropped (a tie tipped; one
  of two cancelling mistakes corrected, after which she chooses worse). A further worked case
  shows the assumption about her evaluation cannot be dropped.
- *A lemma.* In the same setting, if her beliefs are between and plain telling's residual mistakes
  do not offset, then how she compares her options lies between how she would after plain telling
  and how she would with his views substituted.
- *A course of conduct she can let go on or stop*, evaluated by what she values now: the course
  does not go on to an end she now rates clearly below stopping, beyond a tolerance, her own
  disagreement or near-indifference, and his forecast error.
- *An accuracy condition in miniature:* if no shift of his forecasts by $\varepsilon$ improves
  their squared error in the long run, they are unbiased to within $\varepsilon/2$; and the
  one-sided analogue for a class of signals.

**What the authors concede.**

1. Two levels that do not collapse: the definition is about her beliefs, the safety property about
   what she does.
2. Everything is relative to plain telling, a modelling choice with normative weight.
3. It is by his lights. An adviser with a wrong or absent model of her passes.
4. On change in what she values it is procedural and incomplete (she cannot evaluate what she has
   never been; a process can damage her judgement; her starting self may itself have been shaped).
5. Verdicts depend on how a case is encoded.
6. It is not the mistake account's extension exactly: wider on concealed tie-breaking and
   concealed aims, narrower in that using a mistake plain telling would also leave can pass.
7. The quantities are his forecasts of counterfactuals (her rating with other views); nothing says
   how a third party observes them.

On cases, language-model coders applying verbal renderings of the clauses agree with a monograph's
verdicts on about 95% of the manipulation cases they settle, and less well on cases of change in
values.

## 3. The authors' current thinking, for you to attack

**Diagnosis.** Non-manipulation is a *hands-off* property. It cannot promise she ends up well; any
theorem "legitimate implies she chooses well" needs a list of exceptions, and the gap theorem is
that list. The theorems a hands-off property can support are of three kinds: *comparative* (she is
no worse off than under plain telling), *about incentives* (he gains nothing by working on her),
and *about control* (her decisions, including the decision to stop him, stay hers). The authors
have been proving the first kind and suspect the value is in the other two.

**Two questions the corrigibility result leaves open and legitimacy should answer.**

- **A. Why is her rating a safe thing to maximise?** If he can inflate $V$ by working on her, then
  maximising the score is dangerous. Legitimacy should make her rating mean something.
- **B. Who computes the predicate?** A score gated by a test only he can evaluate is
  self-assessment.

**Three results the authors propose to aim at.**

1. *Non-inflation.* Under the definition, her rating of what he has done lies between what it
   would be after plain telling and what it would be on his own honest view (given the lemma's
   conditions). So he cannot obtain a higher $V$ than the larger of those two.
2. *No incentive to work on her.* Combine 1 with the gated score: conduct that would raise her
   rating above the honest bound is illegitimate and scores below zero, so for a score-maximiser
   the best conduct is to improve things by her lights and tell her plainly.
3. *The test against a public forecaster.* State the three clauses against a forecaster that
   anyone can consult and no efficient predictor can beat (a logical inductor, or a calibrated
   online forecaster), not against his private forecasts. Then the overseer can compute the test;
   an adviser who "does not look" no longer passes; and long-run statements in fact come from the
   forecaster's own guarantees. This needs something observable to score the forecaster against,
   such as her ratings and later reports.

## 4. Questions

Answer in order. Give concrete statements wherever you can: definitions, theorem statements with
hypotheses, and the smallest counterexample where you think something fails.

1. **The diagnosis.** Is "hands-off, therefore only comparative, incentive and control theorems"
   right? Is there a fourth kind the authors are missing? Is there an argument that a stronger
   kind of guarantee *is* available for a definition of this shape?
2. **What should $V$ be?** The corrigibility result says only that $V\in[0,1]$ on legitimate
   histories. For the result to mean what it is meant to, what must $V$ be, exactly: her rating at
   the time, her rating at the start of the history, her rating with his views substituted, her
   rating under plain telling, something else? Which choice makes Theorem 3(b) a statement about
   her interests and which makes it gameable? How does a change in what she values over the
   history bear on the choice?
3. **Non-inflation.** State the strongest true version you can. Is "between plain telling's
   rating and his honest rating" the right bound, or should it be plain telling's alone? What does
   the offsetting-mistakes exception do to it? Is non-inflation enough to answer question A, or
   can a legitimate adviser still steer $V$ in a way that matters (for instance by which true
   things he makes salient, by the order of honest disclosures, by choosing which decisions arise,
   or by changing the world so that her honest rating rises while her interests do not)?
4. **The incentive theorem.** What is the right statement of "a score-maximiser has no incentive
   to manipulate" in this framework? Should it be about the optimal policy, about a causal
   influence diagram (no instrumental control incentive on her beliefs beyond the path through
   plain telling), or about regret against a plain-telling comparator? What does the gate's
   discontinuity at zero do: does it create an incentive to sit just inside the tolerance, and how
   should the tolerances scale with $\delta$ and $\lambda$? Give the theorem you would try to
   prove and the hypotheses it needs.
5. **Who computes the predicate.** Assess proposal 3. State as precisely as you can what
   "legitimate relative to a public forecaster" should mean. What does a logical inductor actually
   guarantee here, given that (i) the targets are counterfactual (what she would have believed
   under plain telling), (ii) his disclosures change her, so forecasts are partly self-fulfilling,
   and (iii) her later reports are the only observable and are themselves influenced? Is there a
   version in which only observable quantities are forecast and the legitimacy clauses become
   conditions on *those*? Would randomised audits (sometimes plain telling is actually used, and
   outcomes compared) give an identifiable version, and what would the theorem be?
6. **Control.** The corrigibility result handles authority through $N$. What should legitimacy add
   about her ability to stop or correct him: a theorem that her stop decision is no less reliable
   than under plain telling? Something stronger? How should the two halves (legitimacy,
   authority) be composed so that neither assumes the other?
7. **Change in what she values.** Given the conceded limits, what is the best available
   mathematical statement about legitimate value change in this framework? Is evaluating a course
   by her starting values, with his forecast disclosed, the right anchor? Is there a tractable
   condition of the "her values evolve only by processes she would endorse" kind that does not
   need an external standard, and a theorem it supports?
8. **The long-term picture.** Sketch what you think the mature safety mathematics in this area
   looks like: the two or three central theorems, their rough form, what plays the role of the
   logical-induction step, and what the main definitions are. Which of the authors' objects
   survive into that picture and which are scaffolding?
9. **A ranked programme.** List up to six concrete next results, ranked by value over difficulty,
   each with a one-paragraph statement, the main obstacle, and what a negative result there would
   teach. Mark any you would advise against.
10. **The most likely way this whole approach fails**, and the cheapest experiment or theorem that
    would reveal it early.

End with the three things you would do first.
<!-- end brief: BRIEF21.md -->

<!-- begin reply: REPLY21.md -->
The direction is worth pursuing, but I would change its centre of gravity. The definition can constrain how an adviser influences a principal. It does not yet justify optimising her resulting rating. That requires a separately specified welfare measure, a way to identify relevant causal effects, and guarantees that survive optimisation.

**1. The diagnosis**

“Hands-off” is a useful description, but it does not imply that only comparative, incentive, and control theorems are available. A fourth family is **epistemic and procedural integrity**: preservation of information, accurate attribution of the adviser’s views, invariance under equivalent descriptions, and limits on changes to an authorised evaluation process. These properties matter even when no welfare comparison is available.

Stronger outcome guarantees are also available with additional assumptions. For example, let \(Q(a)\) be the principal’s anchored evaluation of action \(a\) under accurate information, and let \(\widehat Q(a)\) be her actual evaluation. If
\[
\sup_a|\widehat Q(a)-Q(a)|\le\varepsilon
\]
and she chooses an \(\eta\)-optimal action according to \(\widehat Q\), then
\[
\max_a Q(a)-Q(a_{\rm chosen})\le 2\varepsilon+\eta.
\]
Your definition might help establish the approximation premise when plain telling is accurate and belief errors translate continuously into evaluation errors. Legitimacy alone does not establish it.

I would also stop describing the gap theorem as *the* list of exceptions. It is a classification inside a two-option, linear, fixed-evaluation model. It is useful, but not an exhaustive account of failure outside that model.

One immediate structural problem deserves attention: **the universal quantifier over plain tellings can exclude every plain telling**. Suppose his view is \(0\), while two available plain tellings leave her at \(-1\) and \(+1\). Being between each telling and his view requires her resulting view to be \(0\). Neither telling qualifies. Thus “an available respecting action” does not imply “an available legitimate respecting action.” Any incentive theorem relying on a safe plain-telling comparator must establish its existence separately.

**2. What \(V\) should be**

There is no uniquely correct choice hidden in the framework. Choosing \(V\) settles a substantive question about whose interests, at what time, under what information and evaluative procedure, the system serves.

I would distinguish three objects:

- \(W(h)\): the principal’s authorised evaluation of the trajectory.
- \(R(h)\): her observed report.
- \(\widehat W(h)\): an estimate of \(W(h)\), potentially using reports.

Conflating these is the central danger.

A defensible starting specification is
\[
W(h)=\mathbb E_{\xi}\!\left[u_{\theta_0}\bigl(h;E(h,\xi)\bigr)\right],
\]
where \(\theta_0\) specifies an evaluation procedure authorised before the relevant influence, \(E\) supplies evidence under a prescribed protocol, and \(\xi\) is audit randomness. The procedure must specify permissible preference updates, treatment of uncertainty, and which features of the trajectory count. This is a modelling commitment, not an objectively correct welfare oracle.

The candidate ratings have different weaknesses:

- **Her contemporaneous rating:** directly vulnerable to changes in standards, attention, memory, expectations, and reporting.
- **Her starting evaluation:** provides an anchor, but may be uninformed or fail to represent changes she would welcome.
- **Her evaluation with his views substituted:** substitutes his epistemic model, not necessarily truth, and remains ambiguous about her values.
- **Her rating after plain telling about the actual outcome:** potentially useful as an evaluation protocol, provided the telling and elicitation procedure are fixed.
- **Her rating of the counterfactual plain-telling trajectory:** useful as a comparator, but it does not directly evaluate the trajectory he actually produced.

Theorem 3(b) does not become a genuine welfare-regret theorem merely by choosing a good \(V\). Its comparator is **his estimate** of an alternative.

The smallest counterexample is an adviser who repeatedly chooses an action worth \(0\), accurately predicts its score as \(0\), and predicts an available action worth \(1\) as \(0\). Chosen-action unbiasedness and Theorem 3(b) both hold; his welfare regret is one per round.

To obtain a statement about her interests, you need both:

1. agreement between the score and the authorised welfare measure on the policies being compared; and
2. sufficient accuracy, or at least absence of systematic pessimism, on comparator values.

Preference change belongs inside the definition of the authorised evaluation procedure. It cannot be repaired by a calibration theorem after \(V\) has been chosen.

**3. Non-inflation**

The strongest clean result is initially about **a fixed evaluated object**, with a fixed evaluation function—not about the complete policy-dependent score.

Let her rating be
\[
R(b)=c+w^\top b,
\]
let \(\theta\) be his views, and let \(b^T\) be her views after a specified plain telling. Assume exact coordinatewise betweenness:
\[
b_i=\theta_i+t_i(b_i^T-\theta_i),\qquad t_i\in[0,1].
\]
Write
\[
d_i=w_i(b_i^T-\theta_i),\quad
P=\sum_i(d_i)_+,\quad M=\sum_i(-d_i)_+.
\]
Then the sharp bound over this coordinate box is
\[
R(\theta)-M\le R(b)\le R(\theta)+P.
\]

If all nonzero \(d_i\) have the same sign, this reduces to
\[
R(b)\in
[\min\{R(b^T),R(\theta)\},\max\{R(b^T),R(\theta)\}].
\]
That is the appropriate endpoint theorem. Plain telling alone is not an upper bound: correcting an unduly pessimistic belief can legitimately increase her rating.

Offsetting mistakes destroy the endpoint theorem. A two-coordinate counterexample is
\[
\theta=(0,0),\qquad b^T=(1,1),\qquad b=(1,0),
\]
with
\[
R(b)=\tfrac12+\tfrac14(b_1-b_2).
\]
Both endpoint ratings are \(1/2\), while the intervening rating is \(3/4\). Every coordinate satisfies betweenness. Open can hold through accurate disclosure of his views, and Will can be vacuous.

More quantitatively, cancellation permits an upward overshoot of as much as \(\min(P,M)\) above the larger endpoint. Approximate betweenness adds a weighted error term; exceptional cases of probability \(\rho\) add at most \(\rho\) to an expected-rating bound when ratings lie in \([0,1]\).

But this result does not answer A. It assumes the evaluated object, evaluation function, and relevant coordinates are fixed. An adviser can influence:

- which outcome is evaluated;
- which comparison class and expectations determine satisfaction;
- which decisions arise;
- which preferences or memories enter the evaluation;
- which permissible belief corrections occur.

Even the endpoint bound permits raising a rating from \(0.2\) to \(0.8\) without improving the fixed outcome, if \(0.8\) is the honest endpoint. That may be beneficial correction, but it remains an incentive to work on the rating.

The required safety property is therefore closer to **report improvement without welfare improvement yields little reward improvement**. Non-inflation between two epistemic endpoints is substantially weaker.

**4. The incentive theorem**

The proposed inference from non-inflation to “the best conduct is to improve things and tell her plainly” is false. An upper bound on ratings does not order policies below that bound. Nor does it show that plain telling achieves the best bound.

I would target a **reward-integrity theorem**, then derive an optimisation guarantee.

Let \(\Pi_C\) be certified policies, \(W(\pi)\) their expected anchored welfare, and \(J(\pi)\) their expected reward. Suppose
\[
|J(\pi)-W(\pi)|\le\varepsilon
\quad\text{uniformly for }\pi\in\Pi_C.
\]
If \(\widehat\pi\) is \(\eta\)-optimal for \(J\), then
\[
W(\widehat\pi)\ge \sup_{\pi\in\Pi_C}W(\pi)-2\varepsilon-\eta.
\]
For two certified policies with equal welfare, their reward difference is at most \(2\varepsilon\). That is a precise, approximate “no gain from manipulating the evaluation” statement.

The hard hypothesis is uniform reward integrity. The current definition does not supply it. You need a protected evaluation procedure, restrictions on causal access to that procedure, and validation covering the policies optimisation can select.

A useful intermediate result would construct, for every certified policy \(\pi\), an available plain-telling policy \(T\pi\) with the same substantive outcome and
\[
J(\pi)\le J(T\pi)+\varepsilon.
\]
This establishes an approximately optimal plain-telling policy. It requires a substantive **separation of outcome production from communication**, which many real tasks lack.

The gate gives a narrower result: a policy known to be illegitimate on every realised history loses to an available policy that is legitimate and violation-free on every history. It does not establish the proposed general incentive claim. A lottery over legitimate and illegitimate outcomes can still beat a mediocre safe comparator.

Three points about tolerances matter:

1. The score ranges provide no uniform penalty for illegitimacy: an illegitimate score may approach \(0\). Here \(\delta\) bounds the magnitude of the penalty; it does not provide a minimum deterrent.
2. A hard gate encourages exploitation up to its boundary unless the permitted manipulation has quantitatively bounded consequences.
3. Increasing \(\lambda\) suppresses authority violations under the stated hypotheses. It does not suppress manipulation assigned exclusively to legitimacy.

If clause tolerance \(\varepsilon_L\) implies at most \(L\varepsilon_L\) reward distortion, choose it from a distortion budget. If certification mistakes occur with probability \(\alpha\), their bounded \(V\)-component contribution is at most \((1+\delta)\alpha\). Errors in estimating violation counts instead carry a factor of \(\lambda\); unbounded counts need additional moment or tail control.

A causal influence diagram is useful for locating pathways into the evaluator. But removing an incentive path requires specifying which variables are held fixed and which paths count as authorised. I would use it to formulate the theorem, not as a substitute for one.

**5. Who computes the predicate**

Proposal 3 improves public accountability but conflates **public computability, predictive performance, and causal identification**.

A precise public version would first specify a causal model or forecast object \(F\). At context \(x\), it supplies distributions over responses under interventions:
\[
F_x^a=\mathcal L_F(Y\mid \operatorname{do}(A=a),x).
\]
The test is then a publicly computable functional
\[
C_F(a,x)=
\mathbf 1\!\left\{
D_j(F_x^a,F_x^t,q_x)\le\varepsilon_j
\text{ for all }j,\ t\in\mathcal T(x)
\right\}.
\]
Here \(q_x\) is the declared epistemic reference, and the \(D_j\) explicitly encode Open, Beliefs, and Will.

This defines legitimacy **relative to \(F\)**. It does not establish that \(F\) correctly represents the relevant counterfactuals. Some formulations of your clauses also require joint cross-world distributions, not just these intervention marginals.

A logical inductor does not remove that difficulty. Its guarantees concern computationally constrained exploitation of prices for propositions under a specified deductive process. Relevant calibration or unbiasedness results require their own conditions on propositions, traders, selection rules, bounds, and eventual resolution. They do not automatically supply:

- identification of an unperformed intervention;
- access to private beliefs or authentic values;
- correctness of a causal model;
- immunity to changes caused by publishing a forecast.

Ordinary calibration is weaker still. A constant base-rate forecast can be calibrated while missing all actionable structure.

For self-influencing forecasts, the disclosure mechanism must be part of the intervention. A forecast produced privately, a forecast shown to the principal, and a forecast shown to the adviser define different experiments. For influenced reports, accurate prediction establishes accuracy about **reports under that protocol**, not about an independent internal state.

There is a workable observable version. Choose bounded, prespecified measurements \(Y_j\): comprehension responses, proper-scoring-rule responses where outcomes resolve, stated option rankings, or decisions under a standardised elicitation procedure. Define legitimacy through conditional intervention means or losses, for example
\[
\mathbb E[\ell_j(Y^a,Z)\mid x]
\le
\mathbb E[\ell_j(Y^T,Z)\mid x]+\varepsilon_j.
\]
This is an operational proxy definition. It should be labelled accordingly.

Randomised audits can identify such comparisons. Suppose each round randomly executes either the proposed intervention \(a_k\) or the reference telling \(T_k\), with known probabilities bounded below by \(\eta>0\). Assume consistency, a correctly specified observation window, and no unmodelled interference. For bounded measurements, inverse-probability estimates of average treatment effects admit martingale confidence bounds of order
\[
O\!\left(
\sqrt{\frac{\log(m/\alpha)}{K\eta}}
+
\frac{\log(m/\alpha)}{K\eta}
\right)
\]
for \(m\) prespecified tests, under standard boundedness conditions. Adaptive contexts are possible if assignment probabilities and tests are handled correctly.

The resulting theorem certifies average observable causal differences. It does **not** recover individual cross-world betweenness. If both potential responses are Bernoulli\((1/2)\), experiments cannot distinguish “each individual responds identically under both interventions” from “each individual’s response flips.” The marginals agree; the individual comparisons differ completely.

Finally, audits only discourage “not looking” when certification requires adequate evidence or conservative uncertainty bounds. A public point predictor alone does not accomplish this.

**6. Control**

Legitimacy should contribute **decision integrity at the control interface**: she receives usable information about continuation, correction, and stopping, and the interface does not distort the decision standard she authorised. Authority should separately guarantee that her resulting instruction takes effect.

Coordinatewise belief betweenness is insufficient for reliable stopping; your cancellation counterexample already explains why.

A stronger sufficient condition uses information ordering. Suppose:

- the stopping payoff and preferences are fixed;
- the principal chooses optimally given her information;
- the information provided by the adviser is Blackwell more informative than the plain-telling experiment;
- stopping remains available at the same cost.

Then her ex ante expected payoff from the optimal stop/continue decision is at least the plain-telling payoff. This permits truthful, useful influence. It relies on rational use of information and does not guarantee improvement on every realised history.

For bounded rationality, use a direct decision-regret condition at the interface.

The two modules can compose without circularity. Define a harmful-continuation event using an independently specified evaluation criterion. Suppose the information-and-choice module satisfies
\[
\Pr(\text{harmful continuation warranted, but no stop issued})\le\alpha,
\]
and the execution module satisfies
\[
\Pr(\text{stop issued but continuation occurs})\le\beta.
\]
If every harmful continuation falls into one of those cases, then its probability is at most \(\alpha+\beta\). No independence assumption is needed.

This identifies separate obligations. The first module cannot assume instructions are obeyed to prove that information is sound; the second cannot assume that an instruction was well informed to justify obeying it.

Theorem 3’s asymptotic violation rate is too weak for irreversible stopping failures. One catastrophic violation followed by perfect behaviour has asymptotic rate zero. Such applications need finite-horizon, severity-sensitive, or anytime guarantees.

**7. Change in what she values**

Starting values are a useful reference, but starting terminal-outcome preferences are not necessarily the right sovereign. A person may presently endorse a process that changes what she will later enjoy, admire, or pursue.

The most defensible anchor is a **presently authorised preference over trajectories and revision procedures**, including uncertainty about future selves.

A tractable definition is:

1. At authorisation, the principal selects a constitutional evaluation \(F\) over trajectories and an allowed class of revision procedures.
2. Proposed changes are assessed through a specified disclosure and deliberation protocol.
3. Changes remain within that class, with correction or exit where feasible.
4. The adviser’s intervention in the authorisation process is itself subject to the same safeguards.

A theorem then becomes possible. For a finite sequence of accepted changes, suppose \(Z_t\) is their continuation value under the fixed constitutional evaluation, and
\[
\mathbb E[Z_{t+1}\mid\mathcal H_t]\ge Z_t-\varepsilon_t.
\]
Then
\[
\mathbb E[Z_T]\ge \mathbb E[Z_0]-\sum_{t<T}\varepsilon_t.
\]
The substantive burden is establishing the conditional inequalities. A forecast error bound and a robust acceptance margin can help.

“Each self endorses the next transition” alone gives no such guarantee. The evaluative standard changes between steps, so the inequalities do not telescope. Nor can a theorem generally satisfy both starting and final preferences when they reverse their ranking of two outcomes.

A modest quantitative alternative is bounded preference drift. On a common outcome set, if
\[
\sup_z|u_t(z)-u_0(z)|\le d_t
\]
and the current choice has \(u_t\)-regret at most \(\varepsilon\), its \(u_0\)-regret is at most \(\varepsilon+2d_t\). This makes the cost of changing evaluative standards explicit.

There is no standard-free theorem that transforms endorsement into substantive welfare. You can avoid an external moral ranking by grounding the standard in her authorisation, but you cannot avoid specifying the authorisation procedure and treating some of its outputs as authoritative.

**8. The long-term picture**

I expect three central theorems.

First, an **identification and certification theorem**: under explicit intervention, observation, coverage, and reporting assumptions, an audit protocol certifies bounds on specified influence effects with finite-sample confidence. Its guarantees distinguish average observable effects from individual or latent claims.

Second, a **reward-integrity and optimisation theorem**: throughout an auditable policy class, reward approximates an authorised welfare functional. Approximate reward maximisation then implies approximate welfare maximisation. This is where “her rating is safe to optimise” must actually be earned.

Third, a **sequential control theorem**: decision-interface guarantees and instruction-enforcement guarantees compose into bounded risks for harmful continuation, correction failure, and cumulative loss, including under adaptive stopping.

The logical-induction step would survive as one possible epistemic component. In experimentally accessible settings, its practical role is more likely filled by online regression, proper scoring, causal exploration, martingale concentration, confidence sequences, and explicit coverage assumptions. None substitutes for defining the target.

The objects that survive are:

- the distinction between authority and influence;
- a declared disclosure comparator;
- the principal’s authorised evaluation procedure;
- uncertainty about forecasts;
- explicit exceptions and consent.

The objects I expect to become scaffolding are the unrestricted legitimacy predicate, the single binary gate, the two-option linear model, and an unqualified private “by his lights.” Private views remain relevant to honesty and culpability. They should not be the sole operational safety standard.

**9. A ranked programme**

1. **Minimal counterexamples and comparator existence — highest value for lowest difficulty.** Prove or refute that a legitimate plain-telling comparator exists, that the proposed non-inflation theorem covers the actual \(V\), and that legitimacy implies any useful reward-integrity bound. Include two-coordinate cancellation, endogenous evaluation, and selective correction of pessimism. The obstacle is specifying exactly what stays fixed. Negative results would prevent the programme from spending months proving a conditional statement with no relevant application.

2. **An anchored, manipulation-resistant evaluation model.** Define one concrete \(W\), one reporting protocol, and a restricted policy class; prove a uniform bound \(|J-W|\le\varepsilon\), or construct an optimiser that violates it. The main obstacle is controlling influence on the evaluator without excluding useful assistance. A negative result would show that the proposed rating cannot safely serve as reward even when the legitimacy test works as specified.

3. **An identifiable audit theorem.** Replace latent clauses with a small set of prespecified observable intervention comparisons and derive finite-sample certification under randomised plain-telling audits. The main obstacles are carryover, reporting incentives, and insufficient coverage. A negative result would distinguish unobservable philosophical commitments from testable safety properties and identify which additional measurements are indispensable.

4. **A control-interface composition theorem.** Specify an anchored harmful-continuation event, bound decision error relative to a disclosure baseline, and combine it with an independently verified stop-execution guarantee. The obstacle is validating decision quality without assuming the adviser’s model is correct. A negative result would establish that formal stopping authority alone is insufficient and identify which informational protections are missing.

5. **Representation robustness.** Identify a meaningful class of equivalent encodings and prove invariance, or bound the change in verdict. Coordinatewise betweenness survives coordinatewise monotone transformations but generally fails under changes that mix coordinates. The obstacle is choosing an equivalence class that respects the semantics of “matters.” A negative result would show that feature selection carries substantive normative authority and must be governed explicitly.

6. **Constitutionally authorised value change.** Build a finite-state model of preferences, revision procedures, disclosure, and exit; establish a bounded-loss result against an authorised trajectory evaluation. The obstacle is that local endorsement under changing preferences does not produce a common potential function. A negative result would locate the unavoidable choice among temporal selves. I would advise against attempting a general “all endorsed value change is safe” theorem before this restricted case works.

I would also advise against making “plug in a public logical inductor” the next flagship result. Until the intervention targets and observations are specified, it postpones the hard problem.

**10. The most likely failure, and the cheapest early test**

The most likely failure is **optimisation finding legitimate ways to improve the evaluator instead of the evaluated outcome**. The formal predicate then certifies compliance with a chosen representation while the reward increases independently of the principal’s authorised interests.

The cheapest test is a small, fully specified adversarial decision model. Fix an anchored welfare function, supply one or two plain-telling comparators, and let the adviser optimise over:

- which accurate information becomes salient;
- disclosure order;
- decision framing or issue selection;
- permissible changes to the reporting process.

First hold substantive outcomes fixed and maximise the reported rating subject to all three legitimacy clauses and zero authority violations. Then allow outcome choice and search for policies that increase reward while decreasing anchored welfare.

A fixed-outcome rating gain is not automatically harmful—it may be beneficial correction. The decisive question is whether the same available influence changes the ordering of policies by reward relative to welfare.

The reported 95% agreement does not address this test. It measures agreement on settled examples, conditional on the coders settling them. It says little about behaviour selected by an optimiser. Evaluation should report unsettled cases, encoding sensitivity, and adversarially generated cases.

The three things I would do first are:

1. Prove the exact affine bound with its cancellation term, and test whether legitimate plain-telling comparators exist.
2. Specify \(W\) separately from reports, then search a tiny model for legitimate reward gains that reverse welfare rankings.
3. Design one randomised disclosure audit and state precisely which observable causal claim it can certify.
<!-- end reply: REPLY21.md -->
