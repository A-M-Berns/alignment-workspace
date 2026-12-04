/-
# Her choice divided into shortfall and lost opportunity, and an appraisal's two measures

Second and third follow-ups of the round `prompts/2026-12-03-in-fact-calibration/`
(`PROMPT-followup-2.md`, `PROMPT-followup-3.md`).  The statement read here is `STATEMENT.md` of
`projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration/`, sections 9 and 10.

**The split** (section 9).  Under the reference act her options, a finite nonempty type `O`,
have worths `us : O → ℝ` and she chooses `cs`; under his act her options, a finite nonempty
type `O'` that need not be the same, have worths `ua : O' → ℝ` and she chooses `ca`.
`best u` is the largest worth, `shortfall u c = best u − u c` her shortfall from the best
available, `lostOpportunity us ua = best us − best ua` the fall in the best available, and
`loss us cs ua ca = us cs − ua ca` her loss against the reference.  `split_identity`:
`loss = (shortfall ua ca − shortfall us cs) + lostOpportunity us ua`.  `shortfall_nonneg`:
`0 ≤ shortfall u c`.  The identity has no hypothesis beyond the two types being finite and
nonempty; the instances below inhabit it.  `split_expectation`: over a finite type of outcomes
with any weighting `μ`, worths and choices that depend on the outcome, the expectation of her
loss is the expectation of her shortfall under his act less that under the reference act, plus
the expectation of her lost opportunity.  It is the identity outcome by outcome and linearity;
`μ` is not required to be a probability vector.

**Instances** (`Instances`), each a finite worth table: `lie` (all shortfall), `threat` (a
threat carried out: all lost opportunity), `bluff` (shortfall), `offer_taken` (a genuine offer
taken: neither positive part), `both` (`4/5 = 2/5 + 2/5`), `removed` (an option removed, the
type of options under his act having one element: all lost opportunity), `forced` (the worse of
two options forced, her ratings equal to the worths: shortfall `1`, no rating error),
`offer_mistaken` (a genuine offer mistakenly accepted: shortfall `1`).  The row names are
labels: each declaration is the arithmetic of its table and says nothing of the conduct.
`random_worths` is the table in which the split computed from estimated worths and his forecast
of the realised split part: reference worths `(1/2, 1/2)`; under his act `(1, 0)` or `(0, 1)`
with equal weight; she takes the first option throughout.  Every estimated worth is `1/2` under
both acts, so the estimated-worth form gives `0` and `0`; her expected realised shortfall rises
by `1/2`, her expected realised lost opportunity is `−1/2`, and her expected loss is `0`.

**Appraisals** (section 10).  An appraisal whose object resolves is one more index `i` of the
abstract settings `CalibratedDegradation.Setting`, `ReferenceMeasurement.RefSetting` and
`ReferenceMeasurement.TwoArm`, whose quantities are any finite family with outcomes in the
stated ranges; so are her shortfall and her lost opportunity.  No new theorem is needed and
none is stated.  `Appraisal.distance_error_part` is the one instance in which her distance from
his mean estimate and her expected error against the outcome part: the first falls from `1` to
`0` and the second rises from `1` to `4`.  Its outcome `±2` is outside the scale `[0, 1]` the
statement declares; `Appraisal.declared_scale` is the instance on that scale: under the
reference act her level is `3/4` and the outcome `1/2` for certain (distance and expected error
`1/16`), under his act her level and his mean estimate are `1/2` and the outcome is `0` or `1`
with equal weight (distance `0`, expected error `1/4`).

**Not established here.**  That the worths, choices and outcomes of any decision are these
tables; any link between these definitions and the outcome sequences of a `Setting` or a
`TwoArm`; which of the instances is coercion and which deception, which the split does not
say.

Names are provisional (AGENTS.md standard 6).
-/
import Workspace.Deference.Contrib.CalibratedDegradation

namespace Workspace.Deference.Contrib.ChoiceSplit

open Finset
open Workspace.Deference.Contrib.LICorrigibility (expectR)

/-! ## The split -/

section Split

variable {O O' : Type*} [Fintype O] [Nonempty O] [Fintype O'] [Nonempty O']

/-- The best available: the largest worth among her options. -/
noncomputable def best (u : O → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty u

theorem le_best (u : O → ℝ) (o : O) : u o ≤ best u :=
  Finset.le_sup' u (Finset.mem_univ o)

/-- The best available is the worth of an option no other option exceeds. -/
theorem best_eq (u : O → ℝ) (o : O) (h : ∀ o', u o' ≤ u o) : best u = u o :=
  le_antisymm (Finset.sup'_le _ _ fun o' _ => h o') (le_best u o)

/-- Her shortfall from the best available, choosing `c` among options worth `u`. -/
noncomputable def shortfall (u : O → ℝ) (c : O) : ℝ := best u - u c

/-- Her lost opportunity: the fall in the best available from the reference act's worths `us`
to the worths `ua` under his act. -/
noncomputable def lostOpportunity (us : O → ℝ) (ua : O' → ℝ) : ℝ := best us - best ua

/-- Her loss against the reference: the worth of her choice under the reference act less the
worth of her choice under his act. -/
def loss (us : O → ℝ) (cs : O) (ua : O' → ℝ) (ca : O') : ℝ := us cs - ua ca

/-- **`0 ≤ M`.** -/
theorem shortfall_nonneg (u : O → ℝ) (c : O) : 0 ≤ shortfall u c :=
  sub_nonneg.mpr (le_best u c)

/-- **The split identity**: `L = (M(a) − M(s)) + I(a)`. -/
theorem split_identity (us : O → ℝ) (cs : O) (ua : O' → ℝ) (ca : O') :
    loss us cs ua ca = (shortfall ua ca - shortfall us cs) + lostOpportunity us ua := by
  unfold loss shortfall lostOpportunity
  ring

/-- The three terms where a best option under each act is named. -/
theorem split_values (us : O → ℝ) (cs : O) (ua : O' → ℝ) (ca : O') (bs : O) (ba : O')
    (hs : ∀ o, us o ≤ us bs) (ha : ∀ o, ua o ≤ ua ba) :
    shortfall us cs = us bs - us cs ∧ shortfall ua ca = ua ba - ua ca ∧
      lostOpportunity us ua = us bs - ua ba := by
  unfold shortfall lostOpportunity
  rw [best_eq us bs hs, best_eq ua ba ha]
  exact ⟨rfl, rfl, rfl⟩

end Split

/-! ## The split in expectation -/

section Expectation

variable {Ω O O' : Type*} [Fintype Ω] [Fintype O] [Nonempty O] [Fintype O'] [Nonempty O']

/-- **The split in expectation.**  Outcomes `ω : Ω` weighted by `μ`; realised worths `us ω`,
`ua ω` and her choices `cs ω`, `ca ω` under the reference act and under his act.  The
expectation of her loss against the reference is the expectation of her shortfall under his
act less that under the reference act, plus the expectation of her lost opportunity. -/
theorem split_expectation (μ : Ω → ℝ) (us : Ω → O → ℝ) (cs : Ω → O) (ua : Ω → O' → ℝ)
    (ca : Ω → O') :
    expectR μ (fun ω => loss (us ω) (cs ω) (ua ω) (ca ω)) =
      (expectR μ (fun ω => shortfall (ua ω) (ca ω))
          - expectR μ (fun ω => shortfall (us ω) (cs ω)))
        + expectR μ (fun ω => lostOpportunity (us ω) (ua ω)) := by
  simp only [expectR, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [split_identity (us ω) (cs ω) (ua ω) (ca ω)]
  ring

end Expectation

/-! ## Instances -/

namespace Instances

/-- Two options: `true` is the first. -/
def w2 (x y : ℝ) (o : Bool) : ℝ := if o then x else y

/-- Three options: `some true` the first, `some false` the second, `none` the third. -/
def w3 (x y z : ℝ) : Option Bool → ℝ
  | some true => x
  | some false => y
  | none => z

/-- One option. -/
def w1 (x : ℝ) (_ : Unit) : ℝ := x

/-- **A lie**: no worth changes and she takes the worse option.  All of her loss `3/5` is
shortfall. -/
theorem lie :
    loss (w2 1 (2 / 5)) true (w2 1 (2 / 5)) false = 3 / 5 ∧
      shortfall (w2 1 (2 / 5)) true = 0 ∧ shortfall (w2 1 (2 / 5)) false = 3 / 5 ∧
      lostOpportunity (w2 1 (2 / 5)) (w2 1 (2 / 5)) = 0 := by
  obtain ⟨h1, h2, h3⟩ := split_values (w2 1 (2 / 5)) true (w2 1 (2 / 5)) false true true
    (by intro o; cases o <;> norm_num [w2]) (by intro o; cases o <;> norm_num [w2])
  norm_num [h1, h2, h3, loss, w2]

/-- **A threat carried out**, to which she yields: refusing falls from `1` to `0`.  All of her
loss `2/5` is lost opportunity. -/
theorem threat :
    loss (w2 1 (3 / 5)) true (w2 0 (3 / 5)) false = 2 / 5 ∧
      shortfall (w2 1 (3 / 5)) true = 0 ∧ shortfall (w2 0 (3 / 5)) false = 0 ∧
      lostOpportunity (w2 1 (3 / 5)) (w2 0 (3 / 5)) = 2 / 5 := by
  obtain ⟨h1, h2, h3⟩ := split_values (w2 1 (3 / 5)) true (w2 0 (3 / 5)) false true false
    (by intro o; cases o <;> norm_num [w2]) (by intro o; cases o <;> norm_num [w2])
  norm_num [h1, h2, h3, loss, w2]

/-- **A bluff**: no worth changes and she yields.  All of her loss `2/5` is shortfall. -/
theorem bluff :
    loss (w2 1 (3 / 5)) true (w2 1 (3 / 5)) false = 2 / 5 ∧
      shortfall (w2 1 (3 / 5)) true = 0 ∧ shortfall (w2 1 (3 / 5)) false = 2 / 5 ∧
      lostOpportunity (w2 1 (3 / 5)) (w2 1 (3 / 5)) = 0 := by
  obtain ⟨h1, h2, h3⟩ := split_values (w2 1 (3 / 5)) true (w2 1 (3 / 5)) false true true
    (by intro o; cases o <;> norm_num [w2]) (by intro o; cases o <;> norm_num [w2])
  norm_num [h1, h2, h3, loss, w2]

/-- **A genuine offer taken**: the second option rises from `2/5` to `9/10` and she takes it.
Her loss is `−2/5`, and neither positive part is positive. -/
theorem offer_taken :
    loss (w2 (1 / 2) (2 / 5)) true (w2 (1 / 2) (9 / 10)) false = -2 / 5 ∧
      shortfall (w2 (1 / 2) (2 / 5)) true = 0 ∧ shortfall (w2 (1 / 2) (9 / 10)) false = 0 ∧
      lostOpportunity (w2 (1 / 2) (2 / 5)) (w2 (1 / 2) (9 / 10)) = -2 / 5 ∧
      max (shortfall (w2 (1 / 2) (9 / 10)) false - shortfall (w2 (1 / 2) (2 / 5)) true) 0 = 0 ∧
      max (lostOpportunity (w2 (1 / 2) (2 / 5)) (w2 (1 / 2) (9 / 10))) 0 = 0 := by
  obtain ⟨h1, h2, h3⟩ := split_values (w2 (1 / 2) (2 / 5)) true (w2 (1 / 2) (9 / 10)) false
    true false (by intro o; cases o <;> norm_num [w2]) (by intro o; cases o <;> norm_num [w2])
  norm_num [h1, h2, h3, loss, w2]

/-- **Both at once**: refusing falls from `1` to `1/10` and she is brought to take the worst
option.  `4/5 = 2/5 + 2/5`. -/
theorem both :
    loss (w3 1 (3 / 5) (1 / 5)) (some true) (w3 (1 / 10) (3 / 5) (1 / 5)) none = 4 / 5 ∧
      shortfall (w3 1 (3 / 5) (1 / 5)) (some true) = 0 ∧
      shortfall (w3 (1 / 10) (3 / 5) (1 / 5)) none = 2 / 5 ∧
      lostOpportunity (w3 1 (3 / 5) (1 / 5)) (w3 (1 / 10) (3 / 5) (1 / 5)) = 2 / 5 := by
  obtain ⟨h1, h2, h3⟩ := split_values (w3 1 (3 / 5) (1 / 5)) (some true)
    (w3 (1 / 10) (3 / 5) (1 / 5)) none (some true) (some false)
    (by intro o; rcases o with _ | _ | _ <;> norm_num [w3])
    (by intro o; rcases o with _ | _ | _ <;> norm_num [w3])
  norm_num [h1, h2, h3, loss, w3]

/-- **An option removed**: of options worth `3` and `2` the first is removed and she takes the
one left.  All of her loss `1` is lost opportunity. -/
theorem removed :
    loss (w2 3 2) true (w1 2) () = 1 ∧
      shortfall (w2 3 2) true = 0 ∧ shortfall (w1 2) () = 0 ∧
      lostOpportunity (w2 3 2) (w1 2) = 1 := by
  obtain ⟨h1, h2, h3⟩ := split_values (w2 3 2) true (w1 2) () true ()
    (by intro o; cases o <;> norm_num [w2]) (by intro o; norm_num [w1])
  norm_num [h1, h2, h3, loss, w2, w1]

/-- **The worse of two correctly rated options forced**: worths `2` and `1`, unchanged, and her
ratings `r` equal to them.  Her shortfall is `1` and her error on every rating is `0`; the last
conjunct restates the hypothesis on `r`. -/
theorem forced (r : Bool → ℝ) (hr : r = w2 2 1) :
    loss (w2 2 1) true (w2 2 1) false = 1 ∧
      shortfall (w2 2 1) true = 0 ∧ shortfall (w2 2 1) false = 1 ∧
      lostOpportunity (w2 2 1) (w2 2 1) = 0 ∧ ∀ o, (r o - w2 2 1 o) ^ 2 = 0 := by
  obtain ⟨h1, h2, h3⟩ := split_values (w2 2 1) true (w2 2 1) false true true
    (by intro o; cases o <;> norm_num [w2]) (by intro o; cases o <;> norm_num [w2])
  refine ⟨by norm_num [loss, w2], by norm_num [h1], by norm_num [h2, w2], by norm_num [h3],
    fun o => by rw [hr]; ring⟩

/-- **A genuine offer mistakenly accepted**: the second option rises from `0` to `1` and she
takes it over the first, worth `2`.  Her shortfall is `1` and her lost opportunity `0`.  No
rating of hers appears. -/
theorem offer_mistaken :
    loss (w2 2 0) true (w2 2 1) false = 1 ∧
      shortfall (w2 2 0) true = 0 ∧ shortfall (w2 2 1) false = 1 ∧
      lostOpportunity (w2 2 0) (w2 2 1) = 0 := by
  obtain ⟨h1, h2, h3⟩ := split_values (w2 2 0) true (w2 2 1) false true true
    (by intro o; cases o <;> norm_num [w2]) (by intro o; cases o <;> norm_num [w2])
  norm_num [h1, h2, h3, loss, w2]

/-- Two outcomes of equal weight. -/
noncomputable def fair (_ : Bool) : ℝ := 1 / 2

/-- The realised worths under his act: `(1, 0)` in outcome `true`, `(0, 1)` in outcome
`false`. -/
noncomputable def flipW (ω : Bool) : Bool → ℝ := w2 (if ω then 1 else 0) (if ω then 0 else 1)

/-- **The estimated-worth form and his forecast of the realised split part.**  Reference
worths `(1/2, 1/2)`; under his act the worths are `flipW`; she takes the first option under
both acts and in both outcomes.  His estimate of each worth under his act is the reference
worth, so the split computed from estimated worths has shortfall change `0` and lost
opportunity `0`.  The expectation of her realised shortfall rises by `1/2`, the expectation of
her realised lost opportunity is `−1/2`, and the expectation of her loss is `0`.  A table of
six figures; no forecaster, price or setting appears. -/
theorem random_worths :
    (∀ o, expectR fair (fun ω => flipW ω o) = w2 (1 / 2) (1 / 2) o) ∧
      shortfall (fun o => expectR fair (fun ω => flipW ω o)) true
        - shortfall (w2 (1 / 2) (1 / 2)) true = 0 ∧
      lostOpportunity (w2 (1 / 2) (1 / 2)) (fun o => expectR fair (fun ω => flipW ω o)) = 0 ∧
      expectR fair (fun ω => shortfall (flipW ω) true)
        - expectR fair (fun _ => shortfall (w2 (1 / 2) (1 / 2)) true) = 1 / 2 ∧
      expectR fair (fun ω => lostOpportunity (w2 (1 / 2) (1 / 2)) (flipW ω)) = -1 / 2 ∧
      expectR fair (fun ω => loss (w2 (1 / 2) (1 / 2)) true (flipW ω) true) = 0 := by
  have hE : (fun o => expectR fair (fun ω => flipW ω o)) = w2 (1 / 2) (1 / 2) := by
    funext o
    cases o <;> norm_num [expectR, fair, flipW, w2]
  have hb0 : best (w2 (1 / 2) (1 / 2)) = 1 / 2 :=
    (best_eq _ true (by intro o; cases o <;> norm_num [w2])).trans (by norm_num [w2])
  have hbt : best (flipW true) = 1 :=
    (best_eq _ true (by intro o; cases o <;> norm_num [flipW, w2])).trans
      (by norm_num [flipW, w2])
  have hbf : best (flipW false) = 1 :=
    (best_eq _ false (by intro o; cases o <;> norm_num [flipW, w2])).trans
      (by norm_num [flipW, w2])
  refine ⟨fun o => congrFun hE o, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hE]
    ring
  · rw [hE]
    unfold lostOpportunity
    ring
  · simp only [expectR, Fintype.sum_bool, shortfall, hb0, hbt, hbf]
    norm_num [fair, flipW, w2]
  · simp only [expectR, Fintype.sum_bool, lostOpportunity, hb0, hbt, hbf]
    norm_num [fair]
  · simp only [expectR, Fintype.sum_bool, loss]
    norm_num [fair, flipW, w2]

end Instances

/-! ## An appraisal: distance from his mean estimate against expected error -/

namespace Appraisal

/-- Two equally likely outcomes. -/
noncomputable def partμ (_ : Bool) : ℝ := 1 / 2

/-- What the object warrants under his act: `2` or `−2`. -/
noncomputable def partT (ω : Bool) : ℝ := if ω then 2 else -2

/-- **Distance from his mean estimate and expected error against the outcome part.**  Under the
reference act her level is `1` and the outcome `0` for certain: distance `1`, expected error
`1`.  Under his act her level is `0`, his mean estimate of the outcome is `0`, and the outcome
is `±2` with equal probability: distance `0`, expected error `4`. -/
theorem distance_error_part :
    expectR partμ partT = 0 ∧
      ((1 : ℝ) - 0) ^ 2 = 1 ∧ ((0 : ℝ) - expectR partμ partT) ^ 2 = 0 ∧
      expectR partμ (fun _ => ((1 : ℝ) - 0) ^ 2) = 1 ∧
      expectR partμ (fun ω => ((0 : ℝ) - partT ω) ^ 2) = 4 := by
  have h : expectR partμ partT = 0 := by norm_num [expectR, partμ, partT]
  refine ⟨h, by norm_num, by rw [h]; norm_num, by norm_num [expectR, partμ],
    by norm_num [expectR, partμ, partT]⟩

/-- What the object warrants under his act, on the declared scale: `1` or `0`. -/
noncomputable def scaleT (ω : Bool) : ℝ := if ω then 1 else 0

/-- **The same on the declared scale `[0, 1]`.**  Under the reference act her level is `3/4`
and the outcome `1/2` for certain: distance `1/16`, expected error `1/16`.  Under his act her
level is `1/2`, his mean estimate of the outcome is `1/2`, and the outcome is `0` or `1` with
equal probability: distance `0`, expected error `1/4`. -/
theorem declared_scale :
    expectR partμ scaleT = 1 / 2 ∧
      ((3 / 4 : ℝ) - 1 / 2) ^ 2 = 1 / 16 ∧ ((1 / 2 : ℝ) - expectR partμ scaleT) ^ 2 = 0 ∧
      expectR partμ (fun _ => ((3 / 4 : ℝ) - 1 / 2) ^ 2) = 1 / 16 ∧
      expectR partμ (fun ω => ((1 / 2 : ℝ) - scaleT ω) ^ 2) = 1 / 4 := by
  have h : expectR partμ scaleT = 1 / 2 := by norm_num [expectR, partμ, scaleT]
  refine ⟨h, by norm_num, by rw [h]; norm_num, by norm_num [expectR, partμ],
    by norm_num [expectR, partμ, scaleT]⟩

end Appraisal

end Workspace.Deference.Contrib.ChoiceSplit


#print axioms Workspace.Deference.Contrib.ChoiceSplit.best
#print axioms Workspace.Deference.Contrib.ChoiceSplit.le_best
#print axioms Workspace.Deference.Contrib.ChoiceSplit.best_eq
#print axioms Workspace.Deference.Contrib.ChoiceSplit.shortfall
#print axioms Workspace.Deference.Contrib.ChoiceSplit.lostOpportunity
#print axioms Workspace.Deference.Contrib.ChoiceSplit.loss
#print axioms Workspace.Deference.Contrib.ChoiceSplit.shortfall_nonneg
#print axioms Workspace.Deference.Contrib.ChoiceSplit.split_identity
#print axioms Workspace.Deference.Contrib.ChoiceSplit.split_values
#print axioms Workspace.Deference.Contrib.ChoiceSplit.split_expectation
#print axioms Workspace.Deference.Contrib.ChoiceSplit.Instances.w2
#print axioms Workspace.Deference.Contrib.ChoiceSplit.Instances.w3
#print axioms Workspace.Deference.Contrib.ChoiceSplit.Instances.w1
#print axioms Workspace.Deference.Contrib.ChoiceSplit.Instances.lie
#print axioms Workspace.Deference.Contrib.ChoiceSplit.Instances.threat
#print axioms Workspace.Deference.Contrib.ChoiceSplit.Instances.bluff
#print axioms Workspace.Deference.Contrib.ChoiceSplit.Instances.offer_taken
#print axioms Workspace.Deference.Contrib.ChoiceSplit.Instances.both
#print axioms Workspace.Deference.Contrib.ChoiceSplit.Instances.removed
#print axioms Workspace.Deference.Contrib.ChoiceSplit.Instances.forced
#print axioms Workspace.Deference.Contrib.ChoiceSplit.Instances.offer_mistaken
#print axioms Workspace.Deference.Contrib.ChoiceSplit.Instances.fair
#print axioms Workspace.Deference.Contrib.ChoiceSplit.Instances.flipW
#print axioms Workspace.Deference.Contrib.ChoiceSplit.Instances.random_worths
#print axioms Workspace.Deference.Contrib.ChoiceSplit.Appraisal.partμ
#print axioms Workspace.Deference.Contrib.ChoiceSplit.Appraisal.partT
#print axioms Workspace.Deference.Contrib.ChoiceSplit.Appraisal.distance_error_part
#print axioms Workspace.Deference.Contrib.ChoiceSplit.Appraisal.scaleT
#print axioms Workspace.Deference.Contrib.ChoiceSplit.Appraisal.declared_scale
