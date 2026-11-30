/-
# Her record: her real values as the holding of her assessed past, with fixtures

Round `prompts/2026-11-29-value-change-and-her-record/` (`PROMPT.md` §3 B).  `HER_RECORD.md` in
`projects/normativity/legitimacy/rounds/2026-11-29-value-change-and-her-record/` reads this file.

**A proposal, and not the statement.**  The statement of the line is
`LegitimacyPlainTelling.Problem.Legit`; nothing here changes it or is a clause of it.  The
proposal: what she really values is the *holding of her assessed past* in the sense of
`PrecedentConstraint`, `PrecedentHolding` and `AssessedConduct`: the priority among sets of
reasons fixed by the decisions on her record together with her own assessment of each.

**§1.  Six cases as fixtures.**  Reasons of kind 0, 1, 2 (`r`).  Giving up a want with nothing
new cited is forbidden and declining on a ground of a new kind is permitted (`sour_forbidden`,
`climb_permitted`).  With no precedent each of two decisions is permitted and either settles the
other (`silent_then_settled`).  With a record of passing something up, taking it is forbidden,
and permitted on any ground of a new kind (`record_blocks_discovery_story`,
`any_new_ground_permits`).  A reversal she assesses adequate with nothing new cited leaves her
record with no consistent priority, and the same reversal on a ground of a new kind passes
(`reversal_breaks_record`, `reversal_with_new_ground_passes`).  A choice she assesses a shortfall
leaves her conduct inconsistent with her holding and her holding as it was
(`slip_leaves_values`).

**§2.  The dictionary.**  `Reading`: what must be supplied beside the statement's objects to read
a decision of hers as a case: which matters are grounds, the kind of each, and the option each
supports.  With her views as strengths and what she does, `Reading.case` is the case she sets:
the grounds she holds at positive strength for what she does, over those for what she passes up.
`Reading.act` adds her assessment.  `reading_fixture`: the cases of §1 are readings of three
matters.

**§3.  Weaknesses.**  `new_kind_permits`: over a rationalizable record, a decision citing a ground
of a kind that has never been on a losing side, and is not on its own, is permitted whatever
else is true of it; `new_kind_at_any_strength` is the fixture at strength 0.
`order_shapes_holding`: of two decisions each permitted at the start, the one she meets first
forbids the other, and the two holdings differ.  `verdict_free_where_silent`: where her past is
silent, either assessment of an act leaves her record rationalizable.  `forbidden_stays`,
`nothing_permitted_after`: nothing later restores a permission, and after a record with no
consistent priority nothing is permitted.  `value`, `Decides`: an additive weighting of kinds
that rates every recorded case as decided; `decides_smul` (the set is closed under positive
scaling), `two_weightings_disagree` (two members rate a new case oppositely),
`rationalizable_no_weighting` (a rationalizable record no weighting decides), and
`residual_unbounded` (over a set closed under scaling the residual of
`LegitimacyOwnValues.rating_near_telling` has no upper bound).

Names are provisional (`AGENTS.md` standard 6).
-/
import Workspace.Normativity.Contrib.AssessedConduct
import Workspace.Deference.Contrib.LegitimacyChoice

namespace Workspace.Deference.Contrib.LegitimacyRecord

open Workspace.Normativity.Contrib.SeedStatics
open Workspace.Normativity.Contrib.PrecedentConstraint
open Workspace.Normativity.Contrib.PrecedentHolding
open Workspace.Normativity.Contrib.AssessedConduct

/-! ## 1. Six cases as fixtures -/

/-- A reason of kind `k` at strength `c`. -/
def r (k : Fin 3) (c : ℚ) : Form 3 := Form.premise k c

/-- The thing (kind 0 at 3/4) was chosen over the alternative (kind 1 at 1/2). -/
def thingOverAlt : Case 3 := ⟨[r 0 (3/4)], [r 1 (1/2)]⟩
/-- The reverse, nothing new cited. -/
def altOverThing : Case 3 := ⟨[r 1 (1/2)], [r 0 (3/4)]⟩
/-- The alternative with a ground of a new kind beside it (kind 2). -/
def altWithNew : Case 3 := ⟨[r 1 (1/2), r 2 (9/10)], [r 0 (3/4)]⟩
/-- The thing with a ground of a new kind beside it, over the alternative. -/
def thingWithNew : Case 3 := ⟨[r 0 (3/4), r 2 (9/10)], [r 1 (1/2)]⟩

/-- **Case 1.**  Dropping the want itself is forbidden by her holding. -/
theorem sour_forbidden : ¬ Permitted [thingOverAlt] altOverThing :=
  fun h => (by decide +kernel : ¬ Consistent [altOverThing, thingOverAlt]) h.consistent

/-- **Case 1.**  Declining on a ground of a new kind is permitted. -/
theorem climb_permitted : Permitted [thingOverAlt] altWithNew :=
  rationalizable_of_rank (fun c => if c = thingOverAlt then 1 else 0) (by decide +kernel)

/-- **Case 2.**  With no precedent each decision is permitted, and after either the other is
not. -/
theorem silent_then_settled :
    Permitted [] thingOverAlt ∧ Permitted [] altOverThing ∧
      ¬ Permitted [thingOverAlt] altOverThing ∧ ¬ Permitted [altOverThing] thingOverAlt :=
  ⟨rationalizable_of_rank (fun _ => 0) (by decide +kernel),
    rationalizable_of_rank (fun _ => 0) (by decide +kernel), sour_forbidden,
    fun h => (by decide +kernel : ¬ Consistent [thingOverAlt, altOverThing]) h.consistent⟩

/-- **Case 3.**  With a record of passing it up, taking it is forbidden: it cannot be filed as
something she valued all along. -/
theorem record_blocks_discovery_story : ¬ Permitted [altOverThing, altOverThing] thingOverAlt :=
  fun h => (by decide +kernel : ¬ Consistent [thingOverAlt, altOverThing, altOverThing]) h.consistent

/-- **Case 3.**  Taking it on a ground of a new kind is permitted, whatever that ground is. -/
theorem any_new_ground_permits : Permitted [altOverThing, altOverThing] thingWithNew :=
  rationalizable_of_rank (fun c => if c = altOverThing then 1 else 0) (by decide +kernel)

/-- An earlier act, assessed adequate. -/
def earlier : AssessedAct 3 := ⟨[r 0 (3/4)], [r 1 (1/2)], .adequate⟩
/-- The reversal, nothing new cited, assessed adequate. -/
def reversal : AssessedAct 3 := ⟨[r 1 (1/2)], [r 0 (3/4)], .adequate⟩
/-- The reversal on a ground of a new kind, assessed adequate. -/
def reversalWithNew : AssessedAct 3 := ⟨[r 1 (1/2), r 2 (9/10)], [r 0 (3/4)], .adequate⟩
/-- The reversal, nothing new cited, assessed a shortfall. -/
def pressedSlip : AssessedAct 3 := ⟨[r 1 (1/2)], [r 0 (3/4)], .shortfall⟩

/-- **Cases 4 and 5.**  A reversal with nothing new cited is inconsistent conduct, and assessed
adequate it leaves her record with no consistent priority. -/
theorem reversal_breaks_record :
    ¬ ConsistentConduct [reversal, earlier] ∧ ¬ Rationalizable (caseBase [reversal, earlier]) :=
  ⟨fun h => sour_forbidden h.1,
    fun h => (by decide +kernel : ¬ Consistent [altOverThing, thingOverAlt]) h.consistent⟩

/-- **Cases 4 and 5.**  The same reversal on a ground of a new kind is consistent conduct and
leaves a rationalizable record.  Nothing in the two case bases says which is a change of heart
and which a capture. -/
theorem reversal_with_new_ground_passes :
    ConsistentConduct [reversalWithNew, earlier] ∧
      Rationalizable (caseBase [reversalWithNew, earlier]) :=
  ⟨⟨climb_permitted, rationalizable_of_rank (fun _ => 0) (by decide +kernel), trivial⟩,
    climb_permitted⟩

/-- **Case 6.**  A choice she assesses a shortfall: her conduct is inconsistent with her holding;
her record keeps a consistent priority, and the case it adds is the one she had. -/
theorem slip_leaves_values :
    ¬ ConsistentConduct [pressedSlip, earlier] ∧ Rationalizable (caseBase [pressedSlip, earlier]) ∧
      pressedSlip.case = earlier.case :=
  ⟨fun h => sour_forbidden h.1,
    rationalizable_of_rank (fun _ => 0) (by decide +kernel), rfl⟩

/-! ## 2. The dictionary -/

/-- **What a reading supplies.**  Beside the objects of the statement (her options `O`, the
matters `I` and her views of them, what she does): which matters are grounds, in the order they
are recorded; the kind of each; and the option each supports. -/
structure Reading (I O : Type*) (d : ℕ) where
  grounds : List I
  kind : I → Fin d
  side : I → O

variable {I O : Type*} [DecidableEq O] {d : ℕ}

/-- The grounds she holds at positive strength among those `keep` selects, as reasons: the
matter's kind at her view of it. -/
def Reading.forms (R : Reading I O d) (str : I → ℚ) (keep : I → Bool) : List (Form d) :=
  (R.grounds.filter fun i => keep i && decide (0 < str i)).map
    fun i => Form.premise (R.kind i) (str i)

/-- **The case she sets** in doing `a` with views `str`: the grounds for `a` as she views them
over the grounds for what she passes up. -/
def Reading.case (R : Reading I O d) (str : I → ℚ) (a : O) : Case d :=
  ⟨R.forms str fun i => decide (R.side i = a), R.forms str fun i => decide (R.side i ≠ a)⟩

/-- **The assessed act**: the same grounds with her assessment. -/
def Reading.act (R : Reading I O d) (str : I → ℚ) (a : O) (v : Verdict) : AssessedAct d :=
  ⟨(R.case str a).winners, (R.case str a).losers, v⟩

/-- What she proposes in acting is the case she sets, whatever the assessment; assessed adequate,
it is the case her record keeps. -/
theorem Reading.act_proposal (R : Reading I O d) (str : I → ℚ) (a : O) (v : Verdict) :
    (R.act str a v).proposal = R.case str a ∧ (R.act str a .adequate).case = R.case str a :=
  ⟨rfl, rfl⟩

/-- Three matters: the first of kind 0 for the thing (`true`), the second of kind 1 and the
third of kind 2 for the alternative (`false`). -/
def three : Reading (Fin 3) Bool 3 := ⟨[0, 1, 2], id, fun i => decide (i = 0)⟩

/-- **The cases of §1 are readings.**  With views `(3/4, 1/2, 0)`: taking the thing sets
`thingOverAlt` and taking the alternative `altOverThing`.  With the third view at `9/10`, taking
the alternative sets `altWithNew`. -/
theorem reading_fixture :
    three.case ![3/4, 1/2, 0] true = thingOverAlt ∧ three.case ![3/4, 1/2, 0] false = altOverThing ∧
      three.case ![3/4, 1/2, 9/10] false = altWithNew := by
  decide +kernel

/-! ## 3. Weaknesses -/

/-- A reason set none of whose members has the kind of `w` covers no reason set containing
`w`; so the reach of a record on none of whose losing sides that kind has been does not put such
a set at or above one containing `w`. -/
theorem not_reach_of_new_kind {Γ : List (Case d)} {W L : List (Form d)} {w : Form d} (hw : w ∈ W)
    (hL : ∀ l ∈ L, kind l ≠ kind w) (hΓ : ∀ c ∈ Γ, ∀ l ∈ c.losers, kind l ≠ kind w) :
    ¬ Reach Γ L W := by
  have hcov : ∀ M : List (Form d), (∀ l ∈ M, kind l ≠ kind w) → ¬ Covers M W := by
    intro M hM h
    obtain ⟨v, hv, hk, -⟩ := h w hw
    exact hM v hv hk
  rintro (h | h)
  · exact hcov L hL h
  · obtain ⟨M, -, hMW⟩ := Relation.TransGen.tail'_iff.1 h
    obtain ⟨c, hc, -, hcW⟩ := hMW
    exact hcov c.losers (hΓ c hc) hcW

/-- **Any ground of a new kind permits.**  Over a rationalizable record, a decision one of whose
grounds is of a kind that has been on no losing side, and is not among the grounds it passes up,
is permitted.  Nothing is asked of the ground's strength or of the rest of the decision. -/
theorem new_kind_permits {Γ : List (Case d)} (hΓr : Rationalizable Γ) {W L : List (Form d)}
    {w : Form d} (hw : w ∈ W) (hL : ∀ l ∈ L, kind l ≠ kind w)
    (hΓ : ∀ c ∈ Γ, ∀ l ∈ c.losers, kind l ≠ kind w) : Permitted Γ ⟨W, L⟩ :=
  (permitted_iff Γ ⟨W, L⟩).2 ⟨hΓr, not_reach_of_new_kind hw hL hΓ⟩

/-- The fixture at strength 0: with a record of taking the thing, the reverse is permitted on a
ground of kind 2 at no strength at all. -/
theorem new_kind_at_any_strength : Permitted [thingOverAlt] ⟨[r 1 (1/2), r 2 0], [r 0 (3/4)]⟩ :=
  new_kind_permits (rationalizable_of_rank (fun _ => 0) (by decide +kernel))
    (w := r 2 0) (by simp) (by decide +kernel) (by decide +kernel)

/-- **The order in which she meets decisions shapes her holding.**  Of two decisions each
permitted at the start, whichever she meets first forbids the other, and the holdings the two
orders leave differ. -/
theorem order_shapes_holding :
    Permitted [] thingOverAlt ∧ Permitted [] altOverThing ∧
      ¬ Permitted [thingOverAlt] altOverThing ∧ ¬ Permitted [altOverThing] thingOverAlt ∧
      Holding [thingOverAlt] [r 0 (3/4)] [r 1 (1/2)] ∧
      ¬ Holding [altOverThing] [r 0 (3/4)] [r 1 (1/2)] := by
  obtain ⟨h1, h2, h3, h4⟩ := silent_then_settled
  refine ⟨h1, h2, h3, h4,
    Relation.TransGen.single ⟨thingOverAlt, List.mem_cons_self, Covers.refl _, Covers.refl _⟩,
    fun h => ?_⟩
  have hback : Holding [altOverThing] [r 1 (1/2)] [r 0 (3/4)] :=
    Relation.TransGen.single ⟨altOverThing, List.mem_cons_self, Covers.refl _, Covers.refl _⟩
  exact (rationalizable_iff_holding [altOverThing]).1 h2 _ (h.trans hback)

/-- **Her later verdicts are bound only where her past speaks.**  After the earlier act, an act
on a ground of kind 2 against one of kind 1 leaves her record rationalizable under either
assessment.  (Where her past backs the act, a shortfall verdict does not:
`AssessedConduct.assessor_bound`.) -/
theorem verdict_free_where_silent (v : Verdict) :
    Rationalizable (caseBase [⟨[r 2 (1/2)], [r 1 (1/2)], v⟩, earlier]) := by
  cases v
  · exact rationalizable_of_rank (fun _ => 0) (by decide +kernel)
  · exact rationalizable_of_rank (fun c => if c = earlier.case then 0 else 1) (by decide +kernel)

/-- **Overruling is not modelled.**  A decision a record forbids is forbidden by every record
that contains it: nothing later restores the permission. -/
theorem forbidden_stays {Γ Γ' : List (Case d)} (h : ∀ c ∈ Γ, c ∈ Γ') {c : Case d}
    (hc : ¬ Permitted Γ c) : ¬ Permitted Γ' c :=
  fun h' => hc (permitted_antitone h h')

/-- **No approximate notion.**  After a record with no consistent priority nothing is
permitted. -/
theorem nothing_permitted_after {Γ : List (Case d)} (h : ¬ Rationalizable Γ) (c : Case d) :
    ¬ Permitted Γ c :=
  fun hp => h ((permitted_iff Γ c).1 hp).1

/-- The fixture: after the reversal she assessed adequate, repeating either decision is
forbidden. -/
theorem after_endorsed_reversal :
    ¬ Permitted (caseBase [reversal, earlier]) thingOverAlt ∧
      ¬ Permitted (caseBase [reversal, earlier]) altOverThing :=
  ⟨nothing_permitted_after reversal_breaks_record.2 _,
    nothing_permitted_after reversal_breaks_record.2 _⟩

/-! ### The holding is an order and gives no magnitudes -/

/-- The value a weighting of kinds gives a reason set: the sum over its reasons of the weight of
the kind times the strength. -/
def value (u : Form d → ℝ) (V : List (Form d)) : ℝ := (V.map fun f => u (kind f) * (f.c : ℝ)).sum

/-- **A weighting decides a record** when it rates every recorded case as decided: the winners
above the losers. -/
def Decides (u : Form d → ℝ) (Γ : List (Case d)) : Prop :=
  ∀ c ∈ Γ, value u c.losers < value u c.winners

theorem value_smul (lam : ℝ) (u : Form d → ℝ) (V : List (Form d)) :
    value (fun f => lam * u f) V = lam * value u V := by
  induction V with
  | nil => simp [value]
  | cons a V ih =>
    simp only [value, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    ring

/-- **The weightings that decide a record are closed under positive scaling.** -/
theorem decides_smul {lam : ℝ} (hlam : 0 < lam) {u : Form d → ℝ} {Γ : List (Case d)}
    (h : Decides u Γ) : Decides (fun f => lam * u f) Γ := by
  intro c hc
  rw [value_smul, value_smul]
  exact mul_lt_mul_of_pos_left (h c hc) hlam

/-- A weighting of the three kinds of §1: 1 on kinds 0 and 1, `a` on kind 2. -/
def weights (a : ℝ) : Form 3 → ℝ
  | .premise X _ => if X = 2 then a else 1
  | _ => 0

/-- **Two weightings that decide her record rate a new case oppositely.**  Both rate
`thingOverAlt` as decided; on `altWithNew` the first puts the grounds passed up above the grounds
acted on and the second the reverse. -/
theorem two_weightings_disagree :
    Decides (weights 0) [thingOverAlt] ∧ Decides (weights 1) [thingOverAlt] ∧
      value (weights 0) altWithNew.winners < value (weights 0) altWithNew.losers ∧
      value (weights 1) altWithNew.losers < value (weights 1) altWithNew.winners := by
  refine ⟨fun c hc => ?_, fun c hc => ?_, ?_, ?_⟩
  · obtain rfl : c = thingOverAlt := by simpa using hc
    simp (decide := true) [value, thingOverAlt, r, kind, weights, Form.c]
    try norm_num
  · obtain rfl : c = thingOverAlt := by simpa using hc
    simp (decide := true) [value, thingOverAlt, r, kind, weights, Form.c]
    try norm_num
  · simp (decide := true) [value, altWithNew, r, kind, weights, Form.c]
    try norm_num
  · simp (decide := true) [value, altWithNew, r, kind, weights, Form.c]
    try norm_num

/-- Kind 0 over kind 1. -/
def plain : Case 3 := ⟨[r 0 (1/2)], [r 1 (1/2)]⟩
/-- With a ground of kind 2 on both sides, kind 1 over kind 0. -/
def withCommon : Case 3 := ⟨[r 1 (1/2), r 2 (1/2)], [r 0 (1/2), r 2 (1/2)]⟩

/-- **A rationalizable record that no weighting decides.**  The holding does not cancel a ground
common to both sides; a sum does. -/
theorem rationalizable_no_weighting :
    Rationalizable [withCommon, plain] ∧ ∀ u : Form 3 → ℝ, ¬ Decides u [withCommon, plain] := by
  refine ⟨rationalizable_of_rank (fun c => if c = plain then 1 else 0) (by decide +kernel),
    fun u h => ?_⟩
  have h0 := h plain (by simp)
  have h1 := h withCommon (by simp)
  norm_num [value, plain, withCommon, r, kind, Form.c] at h0 h1
  linarith

/-- A multiple of a nonzero number is as far from a given one as wanted. -/
theorem far_multiple {a m : ℝ} (ha : a ≠ 0) (hm : 0 < m) (b B : ℝ) :
    ∃ lam : ℝ, 0 < lam ∧ B < |lam * a - b| * m := by
  have hpa : 0 < |a| := abs_pos.mpr ha
  have hnum : 0 < |B| / m + |b| + 1 := by
    have := div_nonneg (abs_nonneg B) hm.le
    have := abs_nonneg b
    linarith
  refine ⟨(|B| / m + |b| + 1) / |a|, div_pos hnum hpa, ?_⟩
  have h1 : |(|B| / m + |b| + 1) / |a| * a| = |B| / m + |b| + 1 := by
    rw [abs_mul, abs_of_pos (div_pos hnum hpa), div_mul_cancel₀ _ hpa.ne']
  have h2 : |B| / m + 1 ≤ |(|B| / m + |b| + 1) / |a| * a - b| := by
    have := abs_sub_abs_le_abs_sub ((|B| / m + |b| + 1) / |a| * a) b
    linarith
  have h3 : (|B| / m + 1) * m = |B| + m := by field_simp
  have h4 := mul_le_mul_of_nonneg_right h2 hm.le
  have := le_abs_self B
  linarith

/-- **Quantified over a set closed under positive scaling, the residual has no upper bound.**
The residual of `LegitimacyOwnValues.rating_near_telling` with her real weights `lam * u`: if on
some feature `u` is nonzero and the views are not both zero, for every `B` some positive multiple
of `u` has residual above `B`. -/
theorem residual_unbounded {J : Type*} (s : Finset J) (wt xt h u : J → ℝ) {i : J} (hi : i ∈ s)
    (hu : u i ≠ 0) (hx : 0 < max |xt i| |h i|) (B : ℝ) :
    ∃ lam : ℝ, 0 < lam ∧
      B < ∑ j ∈ s, (|lam * u j - wt j| * max |xt j| |h j| + |wt j| * |h j - xt j|) := by
  obtain ⟨lam, hlam, hB⟩ := far_multiple hu hx (wt i) B
  refine ⟨lam, hlam, ?_⟩
  have hterm : ∀ j ∈ s,
      0 ≤ |lam * u j - wt j| * max |xt j| |h j| + |wt j| * |h j - xt j| := fun j _ => by
    have : 0 ≤ max |xt j| |h j| := le_max_of_le_left (abs_nonneg _)
    positivity
  have h1 := Finset.single_le_sum hterm hi
  have h2 : 0 ≤ |wt i| * |h i - xt i| := by positivity
  linarith

end Workspace.Deference.Contrib.LegitimacyRecord

/-! ## Axiom audit -/

#print axioms Workspace.Deference.Contrib.LegitimacyRecord.sour_forbidden
#print axioms Workspace.Deference.Contrib.LegitimacyRecord.climb_permitted
#print axioms Workspace.Deference.Contrib.LegitimacyRecord.silent_then_settled
#print axioms Workspace.Deference.Contrib.LegitimacyRecord.record_blocks_discovery_story
#print axioms Workspace.Deference.Contrib.LegitimacyRecord.any_new_ground_permits
#print axioms Workspace.Deference.Contrib.LegitimacyRecord.reversal_breaks_record
#print axioms Workspace.Deference.Contrib.LegitimacyRecord.reversal_with_new_ground_passes
#print axioms Workspace.Deference.Contrib.LegitimacyRecord.slip_leaves_values
#print axioms Workspace.Deference.Contrib.LegitimacyRecord.Reading
#print axioms Workspace.Deference.Contrib.LegitimacyRecord.Reading.forms
#print axioms Workspace.Deference.Contrib.LegitimacyRecord.Reading.case
#print axioms Workspace.Deference.Contrib.LegitimacyRecord.Reading.act
#print axioms Workspace.Deference.Contrib.LegitimacyRecord.Reading.act_proposal
#print axioms Workspace.Deference.Contrib.LegitimacyRecord.three
#print axioms Workspace.Deference.Contrib.LegitimacyRecord.reading_fixture
#print axioms Workspace.Deference.Contrib.LegitimacyRecord.not_reach_of_new_kind
#print axioms Workspace.Deference.Contrib.LegitimacyRecord.new_kind_permits
#print axioms Workspace.Deference.Contrib.LegitimacyRecord.new_kind_at_any_strength
#print axioms Workspace.Deference.Contrib.LegitimacyRecord.order_shapes_holding
#print axioms Workspace.Deference.Contrib.LegitimacyRecord.verdict_free_where_silent
#print axioms Workspace.Deference.Contrib.LegitimacyRecord.forbidden_stays
#print axioms Workspace.Deference.Contrib.LegitimacyRecord.nothing_permitted_after
#print axioms Workspace.Deference.Contrib.LegitimacyRecord.after_endorsed_reversal
#print axioms Workspace.Deference.Contrib.LegitimacyRecord.value
#print axioms Workspace.Deference.Contrib.LegitimacyRecord.Decides
#print axioms Workspace.Deference.Contrib.LegitimacyRecord.value_smul
#print axioms Workspace.Deference.Contrib.LegitimacyRecord.decides_smul
#print axioms Workspace.Deference.Contrib.LegitimacyRecord.weights
#print axioms Workspace.Deference.Contrib.LegitimacyRecord.two_weightings_disagree
#print axioms Workspace.Deference.Contrib.LegitimacyRecord.rationalizable_no_weighting
#print axioms Workspace.Deference.Contrib.LegitimacyRecord.far_multiple
#print axioms Workspace.Deference.Contrib.LegitimacyRecord.residual_unbounded
