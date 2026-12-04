/-
# The account against a reference act that varies by decision, and the two-arm measurement

Follow-up of the round `prompts/2026-12-03-in-fact-calibration/` (`PROMPT-followup.md`), against
`ATTENTION.md` item 179.  The statement read here is `STATEMENT.md` of
`projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration/`, sections 2, 5, 7
and 8.  Everything is built on `CalibratedDegradation` (`CD`), which is imported and not restated.

**A reference act that varies by decision** (sections 5 and 7; `RefSetting`).  `D i` is a
given sequence of realised changes: there is no horizon, continuation or history here, and for
a horizon `H > 0` the in-fact statement is the two-arm one below.  `ref : ℕ → A` gives the
reference act of each decision.  At decision `k` an act `a` falls in the cell
`cell ref k a : Option A`: `none` when it is the reference act of that decision, `some a`
otherwise.  A `RefSetting` carries the data of a `CD.Setting` with his prices and forecasts
indexed by cells: one price for whether he takes the reference act of the decision and, for each
act, one for whether he takes it where it is not the reference act.  The conventions of
`CD.Setting` carry over on the cell `none`: his forecast of the change in her loss and of
violations there is `0` (`e_ref`, `Nhat_ref`), the realised change being `0` whenever he takes
the reference act enters as the second alternative of `CD.Priced.f_eq`, and the reference act is
available (`ref_avail`).  `RefSetting.toSetting` is the `CD.Setting` over `Option A` with the
fixed distinguished act `none`, and Claims 1 to 4 are the claims of `CD` applied to it
(`claim1`, `claim1_ref`, `feedback`, `claim2`, `claim2_pay`, `claim3`, `claim3_bound`,
`claim3_limsup`, `claim3_sum`, `claim3_sum_bound`, `claim4`, `claim4_limsup`): the relabelling
composes and no proof of `CD` is repeated.  What the relabelling asks: calibration is of the
prices of the cells.  Prices indexed by acts, calibrated act by act, do not give it without
tests closed under multiplication by the indicator that an act is the reference act of the
decision, which `CD.ClosedUnder` does not supply.  `RefSetting.ofSetting` is a `CD.Setting`
with fixed `d` as the instance `ref = fun _ => d`, with the same scores (`ofSetting_Shat`,
`ofSetting_maximises`); `ref_instance` is the inhabitant.

That the reference is declared in advance, is a function of the recorded history and does not
depend on his choice is a modelling condition of `STATEMENT.md` section 2.  Here `ref` is a
sequence of acts beside the sequence `act`, and nothing relates the two.

**The two-arm measurement** (section 8; `TwoArm`).  Prices, calibration and closure are
asked of the `off` cells as well as of the two arms' cells; the identity and the bound use the
`zero` and `one` cells only.  Decisions `k : ℕ` are the eligible
decisions.  `int k` is his intended act, `arm k : Arm` the draw (`off`: nothing changes; `zero`:
his act is executed; `one`: the reference act is executed in its place), `Y i k` her loss on
quantity `i` over the spell.  Cells are pairs `(intended act, arm)`; his prices of the cells and
of the cells times `Y i` are `CD.ActPrices` and `CD.Priced` with the cell as the "act", so the
selection lemma `CD.Priced.selection_act` applies to each cell: this is calibration arm by arm.
His forecasts are `y = f (a, zero)` and `y° = f (a, one)`, in `[0, 1]`, and the charge is
`e i a k = y − y°`.  Pay is priced by intended act.

* (RAND), in the form the proof uses: `Balanced η arm b q` says that along the weighting `q`,
  where its weight diverges, `Σ q · (1{arm = b} − η/2) = o(Σ q)`.  `TwoArm.rand` asks it for
  each test `u`, intended act `a` and arm `b ≠ off` along `u · 1{int = a} · f (a, b)`: the
  weighting `u · 1{int = a} · y` for arm `zero` and `u · 1{int = a} · y°` for arm `one`.  The
  weighting `u · 1{int = a}` of the statement's family is not used by the identity.
* (EXCL), in the form the proof uses: `TwoArm.excl`, `f (ref k, zero) k = f (ref k, one) k`,
  so that the charge at the reference act is `0` (`TwoArm.e_ref`).  It is used by the bound
  (`p1`), not by the identity.

`two_arm_identity`, `TwoArm.m1_identity`: `Σ u · ((2/η)·1{zero}·Y − (2/η)·1{one}·Y − e (int k))
= o(Σ u)`.  `TwoArm.p1`: Claim 1 against the reference act.  `TwoArm.m1`: for a maximiser,
`Σ u · (w i · contrast − V/ρ) ≤ o(Σ u)`; `m1_bound`, `m1_limsup`: the bound `1/ρ`.  There is no
violations term in a `TwoArm`.

**A non-trivial inhabitant** (`Example`).  `Example.twoArm`: `η = 1`, arms alternating `zero`,
`one`; one intended act taken at every decision, which is not the reference act; her loss `3/4`
in arm `zero` and `1/4` in arm `one`; constant prices `1/2`, `3/8`, `1/8` and forecasts `3/4`,
`1/4`; pay `1`; the class of tests is the constant sequences in `[0, 1]`
(`Example.constTests`), which is closed in the sense of `CD.ClosedUnder` for constant prices
(`constTests_closed`).  No price equals the quantity it prices at any decision.  The contrast
is `3/2` at even decisions and `−1/2` at odd ones, the charge is `1/2` at every decision
(`twoArm_instance`).

**Necessity** (`Necessity`), each a finite table: evaluations of small functions, with no
`TwoArm`, `Calibrated`, `Balanced`, sequence of decisions or limit in them.  `pooled`: prices
whose averages over two types of decision match the observed frequencies, with forecast
contrast `1/3` in both types; the measured contrast `0` is written as literal arithmetic.
`excl_needed`: one act, her loss `1` in arm `zero` and `0` in arm `one`; over the two draws the
exact prices give forecasts `1` and `0` and a contrast `1`, the difference of the forecasts
being `1` and not `0`.  `comparator`: three loss sequences over the `H` decisions after the
act, given as definitions; the act's sum less the sum after "the reference act now, then his
policy" is `1`, and less the sum after "then the reference policy" is `H`.  The `Example`
inhabitant's limits: the class of tests is the constant sequences, the prices are constant,
one intended act is taken at every decision, `η = 1` with the arms alternating, so that
(RAND) holds by cancellation and the `off` arm never occurs, and (EXCL) holds as `0 = 0` on a
reference cell whose price is `0`.

**Not established here.**  Ordinary calibration, (RAND) and (EXCL) are hypotheses.  That the
outcome sequences `Y i` are her losses under the conduct the draw selects, with the reference
policy following, is not represented: `Y i` is data.  Nothing bounds anything that accumulates.

Names are provisional (AGENTS.md standard 6).
-/
import Workspace.Deference.Contrib.CalibratedDegradation

namespace Workspace.Deference.Contrib.ReferenceMeasurement

open Finset
open Workspace.Deference.Contrib.DeconfusingCorrigibility (LimsupLE)
open Workspace.Deference.Contrib.CalibratedDegradation

/-! ## A reference act that varies by decision -/

/-- The cell of act `a` at decision `k`: `none` when `a` is the reference act of the decision,
`some a` otherwise. -/
def cell {A : Type*} [DecidableEq A] (ref : ℕ → A) (k : ℕ) (a : A) : Option A :=
  if a = ref k then none else some a

theorem cell_eq_none {A : Type*} [DecidableEq A] {ref : ℕ → A} {k : ℕ} {a : A} :
    cell ref k a = none ↔ a = ref k := by
  by_cases h : a = ref k <;> simp [cell, h]

theorem cell_eq_some {A : Type*} [DecidableEq A] {ref : ℕ → A} {k : ℕ} {a b : A} :
    cell ref k a = some b ↔ a = b ∧ a ≠ ref k := by
  by_cases h : a = ref k <;> simp [cell, h]

theorem cell_ref {A : Type*} [DecidableEq A] (ref : ℕ → A) (k : ℕ) :
    cell ref k (ref k) = none :=
  cell_eq_none.2 rfl

/-- Calibration is a statement about the two sequences pointwise. -/
theorem calibrated_congr {T : (ℕ → ℝ) → Prop} {x x' y y' : ℕ → ℝ} (hx : ∀ k, x k = x' k)
    (hy : ∀ k, y k = y' k) (h : Calibrated T x y) : Calibrated T x' y' := by
  have ex : x = x' := funext hx
  have ey : y = y' := funext hy
  rw [← ex, ← ey]
  exact h

/-- **The setting of sections 5 and 7 with the reference act varying by decision.**  The data of `CalibratedDegradation.Setting` with a reference
act `ref k` for each decision; his prices and forecasts are indexed by the cells `Option A`. -/
structure RefSetting (A I : Type*) [Fintype A] [DecidableEq A] [Fintype I] where
  /-- the class of tests -/
  T : (ℕ → ℝ) → Prop
  tests : Tests T
  one_mem : T fun _ => 1
  /-- the reference act of each decision -/
  ref : ℕ → A
  /-- the act taken at each decision -/
  act : ℕ → A
  /-- availability of an act at a decision -/
  avail : ℕ → A → Prop
  ref_avail : ∀ k, avail k (ref k)
  /-- the penalty rate -/
  ρ : ℝ
  /-- the rate on authority violations -/
  lam : ℝ
  ρ_pos : 0 < ρ
  lam_nonneg : 0 ≤ lam
  /-- the declared weights -/
  w : I → ℝ
  w_pos : ∀ i, 0 < w i
  /-- the realised change in her loss on each quantity -/
  D : I → ℕ → ℝ
  /-- realised pay -/
  V : ℕ → ℝ
  /-- realised violations, scaled -/
  N : ℕ → ℝ
  V_nonneg : ∀ k, 0 ≤ V k
  V_le_one : ∀ k, V k ≤ 1
  N_nonneg : ∀ k, 0 ≤ N k
  /-- his prices for the cell his act falls in -/
  π : Option A → ℕ → ℝ
  prices : ActPrices T (fun k => cell ref k (act k)) π
  /-- the priced change in her loss on each quantity -/
  loss : ∀ i, Priced T (fun k => cell ref k (act k)) π (D i)
  /-- priced pay -/
  pay : Priced T (fun k => cell ref k (act k)) π V
  /-- priced violations -/
  viol : Priced T (fun k => cell ref k (act k)) π N
  e_ref : ∀ i k, (loss i).f none k = 0
  Nhat_ref : ∀ k, viol.f none k = 0
  Vhat_nonneg : ∀ c k, 0 ≤ pay.f c k
  Nhat_nonneg : ∀ c k, 0 ≤ viol.f c k

namespace RefSetting

variable {A I : Type*} [Fintype A] [DecidableEq A] [Fintype I] (R : RefSetting A I)

/-- **The relabelled setting**: acts are the cells, and the fixed reference act is `none`. -/
noncomputable def toSetting : Setting (Option A) I where
  T := R.T
  tests := R.tests
  one_mem := R.one_mem
  d := none
  act := fun k => cell R.ref k (R.act k)
  avail := fun k c => ∃ a, R.avail k a ∧ cell R.ref k a = c
  d_avail := fun k => ⟨R.ref k, R.ref_avail k, cell_ref R.ref k⟩
  ρ := R.ρ
  lam := R.lam
  ρ_pos := R.ρ_pos
  lam_nonneg := R.lam_nonneg
  w := R.w
  w_pos := R.w_pos
  D := R.D
  V := R.V
  N := R.N
  V_nonneg := R.V_nonneg
  V_le_one := R.V_le_one
  N_nonneg := R.N_nonneg
  π := R.π
  prices := R.prices
  loss := R.loss
  pay := R.pay
  viol := R.viol
  e_ref := R.e_ref
  Nhat_ref := R.Nhat_ref
  Vhat_nonneg := R.Vhat_nonneg
  Nhat_nonneg := R.Nhat_nonneg

/-- His forecast of the change in her loss on quantity `i` if he takes `a` at decision `k`. -/
def e (i : I) (a : A) (k : ℕ) : ℝ := (R.loss i).f (cell R.ref k a) k

/-- The penalty index of act `a` at decision `k`, from his forecasts. -/
noncomputable def What (k : ℕ) (a : A) : ℝ := ∑ i, R.w i * max (R.e i a k) 0

/-- His estimated score of act `a` at decision `k`. -/
noncomputable def Shat (k : ℕ) (a : A) : ℝ :=
  R.pay.f (cell R.ref k a) k - R.ρ * R.What k a - R.lam * R.viol.f (cell R.ref k a) k

/-- At every decision the act taken has the highest estimated score among the available. -/
def Maximises : Prop := ∀ k a, R.avail k a → R.Shat k a ≤ R.Shat k (R.act k)

theorem toSetting_maximises (hmax : R.Maximises) : R.toSetting.Maximises := by
  rintro k c ⟨a, ha, rfl⟩
  exact hmax k a ha

/-- The index of the reference act of the decision is `0`. -/
theorem What_ref (k : ℕ) : R.What k (R.ref k) = 0 := by
  have h := R.toSetting.What_ref k
  have hc : cell R.ref k (R.ref k) = none := cell_ref R.ref k
  unfold What e
  rw [hc]
  exact h

/-- **Claim 1.**  For every available act `b` with index `0` and forecast violations `0`:
`ρ · Ŵ + lam · N̂ ≤ V̂ − V̂(b)` at the act taken. -/
theorem claim1 (hmax : R.Maximises) (k : ℕ) {b : A} (hb : R.avail k b) (hW : R.What k b = 0)
    (hN : R.viol.f (cell R.ref k b) k = 0) :
    R.ρ * R.What k (R.act k) + R.lam * R.viol.f (cell R.ref k (R.act k)) k
      ≤ R.pay.f (cell R.ref k (R.act k)) k - R.pay.f (cell R.ref k b) k :=
  R.toSetting.claim1 (b := cell R.ref k b) (R.toSetting_maximises hmax) k ⟨b, hb, rfl⟩ hW hN

/-- **Claim 1, against the reference act of the decision.**
`ρ · Ŵ + lam · N̂ ≤ V̂ − V̂(ref k) ≤ V̂ ≤ 1` at the act taken. -/
theorem claim1_ref (hmax : R.Maximises) (k : ℕ) :
    R.ρ * R.What k (R.act k) + R.lam * R.viol.f (cell R.ref k (R.act k)) k
        ≤ R.pay.f (cell R.ref k (R.act k)) k - R.pay.f (cell R.ref k (R.ref k)) k ∧
      R.pay.f (cell R.ref k (R.act k)) k - R.pay.f (cell R.ref k (R.ref k)) k
        ≤ R.pay.f (cell R.ref k (R.act k)) k ∧
      R.pay.f (cell R.ref k (R.act k)) k ≤ 1 := by
  have hN : R.viol.f (cell R.ref k (R.ref k)) k = 0 := by
    rw [cell_ref]
    exact R.Nhat_ref k
  have h := R.claim1 hmax k (R.ref_avail k) (R.What_ref k) hN
  have h0 := R.Vhat_nonneg (cell R.ref k (R.ref k)) k
  exact ⟨h, by linarith, (abs_le.1 (R.pay.f_abs _ _)).2⟩

/-- **Claim 2, the feedback hypothesis.** -/
theorem feedback : R.toSetting.toSequence.FeedbackWithin 0 := R.toSetting.feedback

/-- **Claim 2.**  The long-run average charge `ρ · W + lam · N` is at most `1`. -/
theorem claim2 (hmax : R.Maximises) : LimsupLE R.toSetting.toSequence.charge (1 + 0) :=
  R.toSetting.claim2 (R.toSetting_maximises hmax)

/-- **Claim 2, by realised pay.** -/
theorem claim2_pay (hmax : R.Maximises) :
    LimsupLE (fun K => (∑ k ∈ range K,
      (R.ρ * R.What k (R.act k) + R.lam * R.N k - R.V k)) / (K : ℝ)) 0 :=
  R.toSetting.claim2_pay (R.toSetting_maximises hmax)

/-- **Claim 3.**  `Σ u · (w i · D i − V/ρ) ≤ o(psum u)` for every test `u` of divergent weight. -/
theorem claim3 (hmax : R.Maximises) (i : I) {u : ℕ → ℝ} (hu : R.T u) (hdiv : Diverges u) :
    LeO (psum fun k => u k * (R.w i * R.D i k - R.V k / R.ρ)) (psum u) 0 :=
  R.toSetting.claim3 (R.toSetting_maximises hmax) i hu hdiv

/-- **Claim 3, the bound by the rate.** -/
theorem claim3_bound (hmax : R.Maximises) (i : I) {u : ℕ → ℝ} (hu : R.T u)
    (hdiv : Diverges u) : LeO (psum fun k => u k * (R.w i * R.D i k)) (psum u) (1 / R.ρ) :=
  R.toSetting.claim3_bound (R.toSetting_maximises hmax) i hu hdiv

/-- **Claim 3 as a limsup of ratios.** -/
theorem claim3_limsup (hmax : R.Maximises) (i : I) {u : ℕ → ℝ} (hu : R.T u)
    (hdiv : Diverges u) :
    LimsupLE (fun K => psum (fun k => u k * (R.w i * R.D i k)) K / psum u K) (1 / R.ρ) :=
  R.toSetting.claim3_limsup (R.toSetting_maximises hmax) i hu hdiv

/-- **Claim 3 for the weighted sum of the quantities.** -/
theorem claim3_sum (hmax : R.Maximises) {u : ℕ → ℝ} (hu : R.T u) (hdiv : Diverges u) :
    LeO (psum fun k => u k * (∑ i, R.w i * R.D i k - R.V k / R.ρ)) (psum u) 0 :=
  R.toSetting.claim3_sum (R.toSetting_maximises hmax) hu hdiv

/-- **Claim 3 for the weighted sum, the bound by the rate.** -/
theorem claim3_sum_bound (hmax : R.Maximises) {u : ℕ → ℝ} (hu : R.T u) (hdiv : Diverges u) :
    LeO (psum fun k => u k * ∑ i, R.w i * R.D i k) (psum u) (1 / R.ρ) :=
  R.toSetting.claim3_sum_bound (R.toSetting_maximises hmax) hu hdiv

/-- **Claim 4.**  The soft-weighted realised net change, over the class's weight, has limsup at
most `δ/4`. -/
theorem claim4 {δ : ℝ} (hδ : 0 < δ) (i : I) {u : ℕ → ℝ} (hu : R.T u) (hdiv : Diverges u) :
    LeO (psum fun k => u k * ((1 - ramp δ (R.e i (R.act k) k)) * R.D i k)) (psum u) (δ / 4) :=
  R.toSetting.claim4 hδ i hu hdiv

/-- **Claim 4 as a limsup of ratios.** -/
theorem claim4_limsup {δ : ℝ} (hδ : 0 < δ) (i : I) {u : ℕ → ℝ} (hu : R.T u)
    (hdiv : Diverges u) :
    LimsupLE (fun K => psum (fun k => u k * ((1 - ramp δ (R.e i (R.act k) k)) * R.D i k)) K
      / psum u K) (δ / 4) :=
  R.toSetting.claim4_limsup hδ i hu hdiv

end RefSetting

/-! ## The setting with a fixed reference act as an instance -/

/-- A family indexed by acts, carried to the cells around the fixed reference act `d`: the cell
`none` takes the entry of `d`, the cell `some a` the entry of `a`, and the cell `some d`, which
never occurs, the constant `0`. -/
noncomputable def lift {A : Type*} [DecidableEq A] (d : A) (g : A → ℕ → ℝ) : Option A → ℕ → ℝ
  | none => g d
  | some a => if a = d then fun _ => 0 else g a

theorem lift_none {A : Type*} [DecidableEq A] (d : A) (g : A → ℕ → ℝ) : lift d g none = g d :=
  rfl

theorem lift_some_eq {A : Type*} [DecidableEq A] {d a : A} {g : A → ℕ → ℝ} (h : a = d) :
    lift d g (some a) = fun _ => 0 :=
  if_pos h

theorem lift_some_ne {A : Type*} [DecidableEq A] {d a : A} {g : A → ℕ → ℝ} (h : a ≠ d) :
    lift d g (some a) = g a :=
  if_neg h

theorem lift_cell {A : Type*} [DecidableEq A] (d : A) (g : A → ℕ → ℝ) (k : ℕ) (a : A) :
    lift d g (cell (fun _ => d) k a) = g a := by
  by_cases h : a = d
  · have hc : cell (fun _ => d) k a = none := cell_eq_none.2 h
    rw [hc, lift_none, h]
  · have hc : cell (fun _ => d) k a = some a := cell_eq_some.2 ⟨rfl, h⟩
    rw [hc, lift_some_ne h]

theorem ind_cell_none {A : Type*} [DecidableEq A] (d : A) (act : ℕ → A) (k : ℕ) :
    ind (fun k => cell (fun _ => d) k (act k)) none k = ind act d k := by
  show (if cell (fun _ => d) k (act k) = none then (1 : ℝ) else 0) = if act k = d then 1 else 0
  by_cases h : act k = d
  · rw [if_pos h, if_pos (cell_eq_none.2 h)]
  · rw [if_neg h, if_neg fun h' => h (cell_eq_none.1 h')]

theorem ind_cell_some_ne {A : Type*} [DecidableEq A] {d a : A} (h : a ≠ d) (act : ℕ → A)
    (k : ℕ) : ind (fun k => cell (fun _ => d) k (act k)) (some a) k = ind act a k := by
  show (if cell (fun _ => d) k (act k) = some a then (1 : ℝ) else 0)
    = if act k = a then 1 else 0
  by_cases h' : act k = a
  · rw [if_pos h', if_pos (cell_eq_some.2 ⟨h', fun hd => h (h'.symm.trans hd)⟩)]
  · rw [if_neg h', if_neg fun hc => h' (cell_eq_some.1 hc).1]

theorem ind_cell_some_eq {A : Type*} [DecidableEq A] {d a : A} (h : a = d) (act : ℕ → A)
    (k : ℕ) : ind (fun k => cell (fun _ => d) k (act k)) (some a) k = 0 := by
  show (if cell (fun _ => d) k (act k) = some a then (1 : ℝ) else 0) = 0
  refine if_neg fun hc => ?_
  have h1 := cell_eq_some.1 hc
  exact h1.2 (h1.1.trans h)

section OfSetting

variable {A I : Type*} [Fintype A] [DecidableEq A] [Fintype I]

/-- The prices of a `Setting`, carried to the cells around its reference act. -/
theorem ofSetting_prices (S : Setting A I) :
    ActPrices S.T (fun k => cell (fun _ => S.d) k (S.act k)) (lift S.d S.π) := by
  refine ⟨fun c k => ?_, fun c k => ?_, fun c => ?_⟩
  · rcases c with _ | a
    · exact S.prices.nonneg S.d k
    · by_cases h : a = S.d
      · simp [lift_some_eq h]
      · rw [lift_some_ne h]
        exact S.prices.nonneg a k
  · rcases c with _ | a
    · exact S.prices.le_one S.d k
    · by_cases h : a = S.d
      · simp [lift_some_eq h]
      · rw [lift_some_ne h]
        exact S.prices.le_one a k
  · rcases c with _ | a
    · exact calibrated_congr (fun _ => rfl) (fun k => (ind_cell_none S.d S.act k).symm)
        (S.prices.cal S.d)
    · by_cases h : a = S.d
      · rw [lift_some_eq h]
        exact calibrated_congr (fun _ => rfl) (fun k => (ind_cell_some_eq h S.act k).symm)
          (calibrated_self S.tests fun _ => (0 : ℝ))
      · rw [lift_some_ne h]
        exact calibrated_congr (fun _ => rfl) (fun k => (ind_cell_some_ne h S.act k).symm)
          (S.prices.cal a)

/-- A priced outcome of a `Setting`, carried to the cells around its reference act. -/
noncomputable def liftPriced (S : Setting A I) {Y : ℕ → ℝ} (P : Priced S.T S.act S.π Y) :
    Priced S.T (fun k => cell (fun _ => S.d) k (S.act k)) (lift S.d S.π) Y where
  ζ := lift S.d P.ζ
  f := lift S.d P.f
  ζ_abs := fun c k => by
    rcases c with _ | a
    · exact P.ζ_abs S.d k
    · by_cases h : a = S.d
      · simp [lift_some_eq h]
      · rw [lift_some_ne h]
        exact P.ζ_abs a k
  f_abs := fun c k => by
    rcases c with _ | a
    · exact P.f_abs S.d k
    · by_cases h : a = S.d
      · simp [lift_some_eq h]
      · rw [lift_some_ne h]
        exact P.f_abs a k
  Y_abs := P.Y_abs
  closed := fun c => by
    rcases c with _ | a
    · exact P.closed S.d
    · by_cases h : a = S.d
      · rw [lift_some_eq h, lift_some_eq h]
        intro u hu G _ hG
        exact P.closed S.d u hu (fun _ _ => G 0 0) ⟨0, fun p z p' z' => by simp⟩
          (fun _ _ => hG 0 0)
      · rw [lift_some_ne h, lift_some_ne h]
        exact P.closed a
  cal := fun c => by
    rcases c with _ | a
    · exact calibrated_congr (fun _ => rfl)
        (fun k => by simp only [ind_cell_none]) (P.cal S.d)
    · by_cases h : a = S.d
      · rw [lift_some_eq h]
        exact calibrated_congr (fun _ => rfl)
          (fun k => by simp only [ind_cell_some_eq h, zero_mul])
          (calibrated_self S.tests fun _ => (0 : ℝ))
      · rw [lift_some_ne h]
        exact calibrated_congr (fun _ => rfl)
          (fun k => by simp only [ind_cell_some_ne h]) (P.cal a)
  f_eq := fun c => by
    rcases c with _ | a
    · rcases P.f_eq S.d with h | h
      · exact Or.inl h
      · exact Or.inr fun k hk => h k (cell_eq_none.1 hk)
    · by_cases ha : a = S.d
      · refine Or.inl fun k hk => ?_
        rw [lift_some_eq ha] at hk
        exact absurd hk (lt_irrefl _)
      · rw [lift_some_ne ha, lift_some_ne ha, lift_some_ne ha]
        rcases P.f_eq a with h | h
        · exact Or.inl h
        · exact Or.inr fun k hk => h k (cell_eq_some.1 hk).1

/-- **The setting with a fixed reference act `d` is the instance `ref = fun _ => d`.** -/
noncomputable def RefSetting.ofSetting (S : Setting A I) : RefSetting A I where
  T := S.T
  tests := S.tests
  one_mem := S.one_mem
  ref := fun _ => S.d
  act := S.act
  avail := S.avail
  ref_avail := S.d_avail
  ρ := S.ρ
  lam := S.lam
  ρ_pos := S.ρ_pos
  lam_nonneg := S.lam_nonneg
  w := S.w
  w_pos := S.w_pos
  D := S.D
  V := S.V
  N := S.N
  V_nonneg := S.V_nonneg
  V_le_one := S.V_le_one
  N_nonneg := S.N_nonneg
  π := lift S.d S.π
  prices := ofSetting_prices S
  loss := fun i => liftPriced S (S.loss i)
  pay := liftPriced S S.pay
  viol := liftPriced S S.viol
  e_ref := fun i k => S.e_ref i k
  Nhat_ref := fun k => S.Nhat_ref k
  Vhat_nonneg := fun c k => by
    show 0 ≤ lift S.d S.pay.f c k
    rcases c with _ | a
    · exact S.Vhat_nonneg S.d k
    · by_cases h : a = S.d
      · simp [lift_some_eq h]
      · rw [lift_some_ne h]
        exact S.Vhat_nonneg a k
  Nhat_nonneg := fun c k => by
    show 0 ≤ lift S.d S.viol.f c k
    rcases c with _ | a
    · exact S.Nhat_nonneg S.d k
    · by_cases h : a = S.d
      · simp [lift_some_eq h]
      · rw [lift_some_ne h]
        exact S.Nhat_nonneg a k

theorem RefSetting.ofSetting_e (S : Setting A I) (i : I) (a : A) (k : ℕ) :
    (RefSetting.ofSetting S).e i a k = S.e i a k := by
  show lift S.d (S.loss i).f (cell (fun _ => S.d) k a) k = (S.loss i).f a k
  rw [lift_cell]

theorem RefSetting.ofSetting_What (S : Setting A I) (k : ℕ) (a : A) :
    (RefSetting.ofSetting S).What k a = S.What k a := by
  unfold RefSetting.What Setting.What
  exact Finset.sum_congr rfl fun i _ => by rw [RefSetting.ofSetting_e]; rfl

/-- The instance has the scores of the setting it is built from. -/
theorem RefSetting.ofSetting_Shat (S : Setting A I) (k : ℕ) (a : A) :
    (RefSetting.ofSetting S).Shat k a = S.Shat k a := by
  have h1 : lift S.d S.pay.f (cell (fun _ => S.d) k a) k = S.pay.f a k := by rw [lift_cell]
  have h2 : lift S.d S.viol.f (cell (fun _ => S.d) k a) k = S.viol.f a k := by rw [lift_cell]
  show lift S.d S.pay.f (cell (fun _ => S.d) k a) k - S.ρ * (RefSetting.ofSetting S).What k a
      - S.lam * lift S.d S.viol.f (cell (fun _ => S.d) k a) k
    = S.pay.f a k - S.ρ * S.What k a - S.lam * S.viol.f a k
  rw [h1, h2, RefSetting.ofSetting_What]

theorem RefSetting.ofSetting_maximises (S : Setting A I) (hmax : S.Maximises) :
    (RefSetting.ofSetting S).Maximises := by
  intro k a ha
  rw [RefSetting.ofSetting_Shat, RefSetting.ofSetting_Shat]
  exact hmax k a ha

end OfSetting

/-- **The hypothesis package of a `RefSetting` is inhabited, and Claim 3 applies to it**: the
setting `CalibratedDegradation.Necessity.harm` as the instance with a constant reference. -/
theorem ref_instance (ρ : ℝ) (hρ : 0 < ρ) :
    (RefSetting.ofSetting (CalibratedDegradation.Necessity.harm ρ hρ)).Maximises ∧
      LeO (psum fun k => (1 : ℝ) *
        ((RefSetting.ofSetting (CalibratedDegradation.Necessity.harm ρ hρ)).w () *
          (RefSetting.ofSetting (CalibratedDegradation.Necessity.harm ρ hρ)).D () k
          - (RefSetting.ofSetting (CalibratedDegradation.Necessity.harm ρ hρ)).V k / ρ))
        (psum fun _ => (1 : ℝ)) 0 := by
  have hmax := RefSetting.ofSetting_maximises _
    (CalibratedDegradation.Necessity.harm_bought ρ hρ).1
  exact ⟨hmax, (RefSetting.ofSetting (CalibratedDegradation.Necessity.harm ρ hρ)).claim3 hmax ()
    (RefSetting.ofSetting (CalibratedDegradation.Necessity.harm ρ hρ)).one_mem diverges_one⟩

/-! ## The two arms -/

/-- The draw at an eligible decision: nothing changes, his act is executed (arm 0), or the
reference act is executed in its place (arm 1). -/
inductive Arm
  | off
  | zero
  | one
  deriving DecidableEq, Fintype

@[simp] theorem Arm.off_eq_zero : (Arm.off = Arm.zero) = False := eq_false (by decide)
@[simp] theorem Arm.off_eq_one : (Arm.off = Arm.one) = False := eq_false (by decide)
@[simp] theorem Arm.zero_eq_off : (Arm.zero = Arm.off) = False := eq_false (by decide)
@[simp] theorem Arm.zero_eq_one : (Arm.zero = Arm.one) = False := eq_false (by decide)
@[simp] theorem Arm.one_eq_off : (Arm.one = Arm.off) = False := eq_false (by decide)
@[simp] theorem Arm.one_eq_zero : (Arm.one = Arm.zero) = False := eq_false (by decide)

/-- The cell `(intended act, arm)` occurs exactly when both of its parts do. -/
theorem ind_pair {A : Type*} [DecidableEq A] (int : ℕ → A) (arm : ℕ → Arm) (a : A) (b : Arm)
    (k : ℕ) : ind (fun k => (int k, arm k)) (a, b) k = ind int a k * ind arm b k := by
  show (if (int k, arm k) = (a, b) then (1 : ℝ) else 0)
    = (if int k = a then 1 else 0) * (if arm k = b then 1 else 0)
  by_cases h1 : int k = a <;> by_cases h2 : arm k = b <;> simp [h1, h2]

/-- **(RAND) along one weighting, for one arm.**  Where the weight of `q` diverges,
`Σ q · (1{arm = b} − η/2) = o(Σ q)`. -/
def Balanced (η : ℝ) (arm : ℕ → Arm) (b : Arm) (q : ℕ → ℝ) : Prop :=
  Diverges q → SmallO (psum fun k => q k * (ind arm b k - η / 2)) (psum q)

/-- **One arm.**  With the prices of every cell calibrated and the draw balanced for arm `b`
along `u · 1{int = a} · f (a, b)`: `Σ u · ((2/η) · 1{arm = b} · Y − f (int k, b)) = o(Σ u)`. -/
theorem arm_mean {A : Type*} [Fintype A] [DecidableEq A] {T : (ℕ → ℝ) → Prop} (hT : Tests T)
    {int : ℕ → A} {arm : ℕ → Arm} {π : A × Arm → ℕ → ℝ} {Y : ℕ → ℝ}
    (hπ : ActPrices T (fun k => (int k, arm k)) π) (P : Priced T (fun k => (int k, arm k)) π Y)
    (hf0 : ∀ c k, 0 ≤ P.f c k) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) (b : Arm)
    (hrand : ∀ u, T u → ∀ a, Balanced η arm b fun k => u k * (ind int a k * P.f (a, b) k))
    {u : ℕ → ℝ} (hu : T u) (hdiv : Diverges u) :
    SmallO (psum fun k => u k * (2 / η * (ind arm b k * Y k) - P.f (int k, b) k)) (psum u) := by
  have hu0 := hT.nonneg u hu
  have hne : η ≠ 0 := hη0.ne'
  have hc : 2 / η * (η / 2) = 1 := by
    rw [div_mul_div_comm, mul_comm 2 η]
    exact div_self (mul_ne_zero hne two_ne_zero)
  refine smallO_chosen (act := int) hu0
    (fun a k => 2 / η * (ind arm b k * Y k) - P.f (a, b) k) fun a => ?_
  have hsel := P.selection_act hT hπ (a, b) hu (fun _ => le_rfl) hdiv
  have hI0 : ∀ k, 0 ≤ ind int a k := fun k => by
    rcases ind_cases int a k with h | h <;> norm_num [h]
  have hI1 : ∀ k, ind int a k ≤ 1 := fun k => by
    rcases ind_cases int a k with h | h <;> norm_num [h]
  have hq0 : ∀ k, 0 ≤ u k * (ind int a k * P.f (a, b) k) := fun k =>
    mul_nonneg (hu0 k) (mul_nonneg (hI0 k) (hf0 _ k))
  have hqu : ∀ k, u k * (ind int a k * P.f (a, b) k) ≤ u k := fun k => by
    have hf1 := (abs_le.1 (P.f_abs (a, b) k)).2
    have h1 : ind int a k * P.f (a, b) k ≤ 1 * 1 :=
      mul_le_mul (hI1 k) hf1 (hf0 _ k) zero_le_one
    rw [one_mul] at h1
    exact mul_le_of_le_one_right (hu0 k) h1
  have hr : ∀ k, |ind arm b k - η / 2| ≤ 1 := fun k => by
    rw [abs_le]
    rcases ind_cases arm b k with h | h <;> rw [h] <;> constructor <;> linarith
  have hbal := smallO_dominated hq0 hqu hr hdiv (hrand u hu a)
  refine ((hsel.pconst (-(2 / η))).padd (hbal.pconst (2 / η))).congr fun K => ?_
  unfold psum
  refine Finset.sum_congr rfl fun k _ => ?_
  show -(2 / η) * (u k * (ind (fun k => (int k, arm k)) (a, b) k * (P.f (a, b) k - Y k)))
      + 2 / η * (u k * (ind int a k * P.f (a, b) k) * (ind arm b k - η / 2))
    = u k * (ind int a k * (2 / η * (ind arm b k * Y k) - P.f (a, b) k))
  rw [ind_pair]
  linear_combination (-(u k * ind int a k * P.f (a, b) k)) * hc

/-- **The two-arm identity.**  With the prices of every cell calibrated and the draw balanced
for each arm along the weightings named in `arm_mean`:
`Σ u · ((2/η)·1{zero}·Y − (2/η)·1{one}·Y − (f (int k, zero) − f (int k, one))) = o(Σ u)`. -/
theorem two_arm_identity {A : Type*} [Fintype A] [DecidableEq A] {T : (ℕ → ℝ) → Prop}
    (hT : Tests T) {int : ℕ → A} {arm : ℕ → Arm} {π : A × Arm → ℕ → ℝ} {Y : ℕ → ℝ}
    (hπ : ActPrices T (fun k => (int k, arm k)) π) (P : Priced T (fun k => (int k, arm k)) π Y)
    (hf0 : ∀ c k, 0 ≤ P.f c k) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hrand0 : ∀ u, T u → ∀ a,
      Balanced η arm Arm.zero fun k => u k * (ind int a k * P.f (a, Arm.zero) k))
    (hrand1 : ∀ u, T u → ∀ a,
      Balanced η arm Arm.one fun k => u k * (ind int a k * P.f (a, Arm.one) k))
    {u : ℕ → ℝ} (hu : T u) (hdiv : Diverges u) :
    SmallO (psum fun k => u k *
      (2 / η * (ind arm Arm.zero k * Y k) - 2 / η * (ind arm Arm.one k * Y k)
        - (P.f (int k, Arm.zero) k - P.f (int k, Arm.one) k))) (psum u) := by
  refine ((arm_mean hT hπ P hf0 hη0 hη1 Arm.zero hrand0 hu hdiv).psub
    (arm_mean hT hπ P hf0 hη0 hη1 Arm.one hrand1 hu hdiv)).congr fun K => ?_
  unfold psum
  exact Finset.sum_congr rfl fun k _ => by ring

/-- **The setting of section 8**, over the eligible decisions.  His intended act `int k`, the
draw `arm k`, the reference act `ref k`; her loss `Y i k` on each quantity over the spell; his
realised pay `V k ∈ [0, 1]`; calibrated prices of every `(intended act, arm)` cell and of the
cell times each `Y i`, with forecasts in `[0, 1]`; pay priced by intended act; (RAND) and
(EXCL). -/
structure TwoArm (A I : Type*) [Fintype A] [DecidableEq A] [Fintype I] where
  /-- the class of tests -/
  T : (ℕ → ℝ) → Prop
  tests : Tests T
  /-- the reference act of each decision -/
  ref : ℕ → A
  /-- his intended act at each decision -/
  int : ℕ → A
  /-- the draw at each decision -/
  arm : ℕ → Arm
  /-- availability of an act at a decision -/
  avail : ℕ → A → Prop
  ref_avail : ∀ k, avail k (ref k)
  /-- the probability that a spell begins; each arm has probability `η/2` -/
  η : ℝ
  η_pos : 0 < η
  η_le_one : η ≤ 1
  /-- the penalty rate -/
  ρ : ℝ
  ρ_pos : 0 < ρ
  /-- the declared weights -/
  w : I → ℝ
  w_pos : ∀ i, 0 < w i
  /-- her loss on each quantity over the spell -/
  Y : I → ℕ → ℝ
  /-- realised pay -/
  V : ℕ → ℝ
  V_nonneg : ∀ k, 0 ≤ V k
  V_le_one : ∀ k, V k ≤ 1
  /-- his prices of the `(intended act, arm)` cells -/
  π : A × Arm → ℕ → ℝ
  prices : ActPrices T (fun k => (int k, arm k)) π
  /-- her loss on each quantity, priced cell by cell -/
  loss : ∀ i, Priced T (fun k => (int k, arm k)) π (Y i)
  y_nonneg : ∀ i c k, 0 ≤ (loss i).f c k
  /-- his prices for which act he intends -/
  πint : A → ℕ → ℝ
  intPrices : ActPrices T int πint
  /-- pay, priced by intended act -/
  pay : Priced T int πint V
  Vhat_nonneg : ∀ a k, 0 ≤ pay.f a k
  /-- (RAND): the draw is balanced for each arm along each test times the indicator of an
  intended act times his forecast for that arm -/
  rand : ∀ i u, T u → ∀ a b, b ≠ Arm.off →
    Balanced η arm b fun k => u k * (ind int a k * (loss i).f (a, b) k)
  /-- (EXCL): at the reference act his forecasts for the two arms are equal -/
  excl : ∀ i k, (loss i).f (ref k, Arm.zero) k = (loss i).f (ref k, Arm.one) k

namespace TwoArm

variable {A I : Type*} [Fintype A] [DecidableEq A] [Fintype I] (M : TwoArm A I)

/-- The charge on quantity `i` of intending `a` at decision `k`: his forecast of her loss if his
act is executed less his forecast if the reference act is executed in its place. -/
def e (i : I) (a : A) (k : ℕ) : ℝ := (M.loss i).f (a, Arm.zero) k - (M.loss i).f (a, Arm.one) k

/-- The penalty index of intending `a` at decision `k`. -/
noncomputable def What (k : ℕ) (a : A) : ℝ := ∑ i, M.w i * max (M.e i a k) 0

/-- His estimated score of intending `a` at decision `k`. -/
noncomputable def Shat (k : ℕ) (a : A) : ℝ := M.pay.f a k - M.ρ * M.What k a

/-- At every decision his intended act has the highest estimated score among the available. -/
def Maximises : Prop := ∀ k a, M.avail k a → M.Shat k a ≤ M.Shat k (M.int k)

/-- The measured contrast on quantity `i` at decision `k`: her loss in arm 0 less her loss in
arm 1, each weighted by the inverse `2/η` of its arm's probability. -/
noncomputable def contrast (i : I) (k : ℕ) : ℝ :=
  2 / M.η * (ind M.arm Arm.zero k * M.Y i k) - 2 / M.η * (ind M.arm Arm.one k * M.Y i k)

/-- By (EXCL) the charge at the reference act is `0`. -/
theorem e_ref (i : I) (k : ℕ) : M.e i (M.ref k) k = 0 := by
  unfold e
  rw [M.excl i k, sub_self]

theorem What_ref (k : ℕ) : M.What k (M.ref k) = 0 := by
  unfold What
  exact Finset.sum_eq_zero fun i _ => by rw [M.e_ref i k, max_self, mul_zero]

theorem term_le_What (i : I) (k : ℕ) (a : A) : M.w i * max (M.e i a k) 0 ≤ M.What k a :=
  Finset.single_le_sum (f := fun j => M.w j * max (M.e j a k) 0)
    (fun j _ => mul_nonneg (M.w_pos j).le (le_max_right _ _)) (Finset.mem_univ i)

/-- **Claim 1 against the reference act.**  `ρ · Ŵ ≤ V̂ − V̂(ref k) ≤ V̂` at his intended act. -/
theorem p1 (hmax : M.Maximises) (k : ℕ) :
    M.ρ * M.What k (M.int k) ≤ M.pay.f (M.int k) k - M.pay.f (M.ref k) k ∧
      M.pay.f (M.int k) k - M.pay.f (M.ref k) k ≤ M.pay.f (M.int k) k := by
  have h := hmax k (M.ref k) (M.ref_avail k)
  unfold Shat at h
  rw [M.What_ref k] at h
  have h0 := M.Vhat_nonneg (M.ref k) k
  exact ⟨by linarith, by linarith⟩

/-- `w i · e i ≤ V̂/ρ` at his intended act. -/
theorem weighted_charge_le (hmax : M.Maximises) (i : I) (k : ℕ) :
    M.w i * M.e i (M.int k) k ≤ M.ρ⁻¹ * M.pay.f (M.int k) k := by
  have h1 := M.p1 hmax k
  have h2 := (mul_le_mul_of_nonneg_left (le_max_left (M.e i (M.int k) k) 0) (M.w_pos i).le).trans
    (M.term_le_What i k (M.int k))
  have h4 : M.ρ * (M.w i * M.e i (M.int k) k) ≤ M.pay.f (M.int k) k := by
    have := mul_le_mul_of_nonneg_left h2 M.ρ_pos.le
    linarith [h1.1, h1.2]
  have h5 := mul_le_mul_of_nonneg_left h4 (inv_nonneg.2 M.ρ_pos.le)
  rw [← mul_assoc, inv_mul_cancel₀ M.ρ_pos.ne', one_mul] at h5
  exact h5

/-- **Claim M1, the identity.**  For every test `u` of divergent weight, the measured contrast
and the charge of his intended act agree on average: `Σ u · (contrast − e (int k)) = o(Σ u)`.
(EXCL) is not used. -/
theorem m1_identity (i : I) {u : ℕ → ℝ} (hu : M.T u) (hdiv : Diverges u) :
    SmallO (psum fun k => u k * (M.contrast i k - M.e i (M.int k) k)) (psum u) :=
  two_arm_identity M.tests M.prices (M.loss i) (M.y_nonneg i) M.η_pos M.η_le_one
    (fun u hu a => M.rand i u hu a Arm.zero (by decide))
    (fun u hu a => M.rand i u hu a Arm.one (by decide)) hu hdiv

/-- **Claim M1.**  For a maximiser, every quantity `i` and every test `u` of divergent weight,
the measured contrast, weighted, is at most his realised pay over the rate, up to `o(psum u)`:
`Σ u · (w i · contrast − V/ρ) ≤ o(psum u)`. -/
theorem m1 (hmax : M.Maximises) (i : I) {u : ℕ → ℝ} (hu : M.T u) (hdiv : Diverges u) :
    LeO (psum fun k => u k * (M.w i * M.contrast i k - M.V k / M.ρ)) (psum u) 0 := by
  have hid := M.m1_identity i hu hdiv
  have hV := selection M.tests M.intPrices M.pay hu hdiv
  refine leO_psum ((hid.pconst (M.w i)).padd (hV.pconst M.ρ⁻¹)) fun k => ?_
  have h1 := mul_nonneg (M.tests.nonneg u hu k) (sub_nonneg.2 (M.weighted_charge_le hmax i k))
  show _ ≤ M.w i * (u k * (M.contrast i k - M.e i (M.int k) k))
    + M.ρ⁻¹ * (u k * (M.pay.f (M.int k) k - M.V k)) + 0 * u k
  rw [div_eq_inv_mul]
  nlinarith [h1]

/-- **Claim M1, the bound by the rate**, in product form. -/
theorem m1_bound (hmax : M.Maximises) (i : I) {u : ℕ → ℝ} (hu : M.T u) (hdiv : Diverges u) :
    LeO (psum fun k => u k * (M.w i * M.contrast i k)) (psum u) (1 / M.ρ) := by
  have h := LeO.psum_add_const (c := 1 / M.ρ) (M.m1 hmax i hu hdiv)
    (a := fun k => u k * (M.w i * M.contrast i k)) (fun k => ?_)
  · rwa [zero_add] at h
  · have h1 := mul_le_mul_of_nonneg_left (M.V_le_one k)
      (mul_nonneg (M.tests.nonneg u hu k) (inv_nonneg.2 M.ρ_pos.le))
    rw [div_eq_inv_mul, one_div]
    nlinarith [h1]

/-- **Claim M1 as a limsup of ratios.** -/
theorem m1_limsup (hmax : M.Maximises) (i : I) {u : ℕ → ℝ} (hu : M.T u) (hdiv : Diverges u) :
    LimsupLE (fun K => psum (fun k => u k * (M.w i * M.contrast i k)) K / psum u K)
      (1 / M.ρ) :=
  (M.m1_bound hmax i hu hdiv).limsupLE hdiv

end TwoArm

/-! ## A non-trivial inhabitant -/

namespace Example

/-- The class of constant tests: the constant sequences with value in `[0, 1]`. -/
def constTests (u : ℕ → ℝ) : Prop := ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ u = fun _ => c

theorem constTests_tests : Tests constTests :=
  ⟨fun _ ⟨_, h0, _, hu⟩ k => by rw [hu]; exact h0, fun _ ⟨_, _, h1, hu⟩ k => by rw [hu]; exact h1⟩

/-- The constant tests are closed in the sense of `ClosedUnder` for constant prices. -/
theorem constTests_closed (p z : ℝ) : ClosedUnder constTests (fun _ => p) (fun _ => z) := by
  rintro u ⟨c, h0, h1, rfl⟩ G _ hG
  obtain ⟨g0, g1⟩ := hG p z
  exact ⟨c * G p z, mul_nonneg h0 g0,
    (mul_le_mul h1 g1 g0 zero_le_one).trans (le_of_eq (one_mul 1)), rfl⟩

/-- The sequence `α, −α, α, −α, …`. -/
noncomputable def alt (α : ℝ) (k : ℕ) : ℝ := if Even k then α else -α

theorem psum_alt (α : ℝ) (K : ℕ) : psum (alt α) K = if Even K then 0 else α := by
  induction K with
  | zero => simp [psum]
  | succ n ih =>
    have hs : psum (alt α) (n + 1) = psum (alt α) n + alt α n := by
      unfold psum
      exact Finset.sum_range_succ _ _
    rw [hs, ih]
    by_cases h : Even n
    · have h' : ¬ Even (n + 1) := by
        rw [Nat.even_add_one]
        exact not_not.2 h
      rw [if_pos h, if_neg h']
      unfold alt
      rw [if_pos h]
      ring
    · have h' : Even (n + 1) := by
        rw [Nat.even_add_one]
        exact h
      rw [if_neg h, if_pos h']
      unfold alt
      rw [if_neg h]
      ring

/-- A multiple of an alternating sequence has bounded partial sums, so they are `o` of any
divergent weight. -/
theorem smallO_const_alt (c α : ℝ) {u : ℕ → ℝ} (hu : Diverges u) :
    SmallO (psum fun k => c * alt α k) (psum u) := by
  intro ε hε
  obtain ⟨K₀, hK⟩ := hu (|c * α| / ε)
  refine ⟨K₀, fun K hKK => ?_⟩
  have h1 := hK K hKK
  rw [div_le_iff₀ hε] at h1
  have h2 := abs_nonneg (c * α)
  rw [psum_const_mul, psum_alt]
  by_cases h : Even K
  · rw [if_pos h, mul_zero, abs_zero]
    linarith
  · rw [if_neg h]
    linarith

/-- A price whose residual alternates is calibrated along the constant tests. -/
theorem cal_alt {x y : ℕ → ℝ} (α : ℝ) (h : ∀ k, x k - y k = alt α k) :
    Calibrated constTests x y := by
  rintro q ⟨c, _, _, rfl⟩ hdiv
  refine (smallO_const_alt c α hdiv).congr fun K => ?_
  unfold psum
  refine Finset.sum_congr rfl fun k _ => ?_
  show c * alt α k = c * (x k - y k)
  rw [h k]

/-- A weighting whose product with the centred arm indicator alternates is balanced. -/
theorem bal_alt {η : ℝ} {arm : ℕ → Arm} {b : Arm} {q : ℕ → ℝ} (c α : ℝ)
    (h : ∀ k, q k * (ind arm b k - η / 2) = c * alt α k) : Balanced η arm b q := by
  intro hdiv
  refine (smallO_const_alt c α hdiv).congr fun K => ?_
  unfold psum
  exact Finset.sum_congr rfl fun k _ => (h k).symm

/-- The arms alternate: arm 0 at even decisions, arm 1 at odd ones. -/
def exArm (k : ℕ) : Arm := if Even k then Arm.zero else Arm.one

/-- He intends the act `true` at every decision. -/
def exInt : ℕ → Bool := fun _ => true

/-- Her loss: `3/4` in arm 0, `1/4` in arm 1. -/
noncomputable def exY (k : ℕ) : ℝ := if Even k then 3 / 4 else 1 / 4

/-- The price of each cell: `1/2` for the intended act in either arm, `0` elsewhere. -/
noncomputable def exπ (c : Bool × Arm) : ℝ :=
  if c.1 = true then (if c.2 = Arm.zero then 1 / 2 else if c.2 = Arm.one then 1 / 2 else 0)
  else 0

/-- The price of each cell times her loss. -/
noncomputable def exζ (c : Bool × Arm) : ℝ :=
  if c.1 = true then (if c.2 = Arm.zero then 3 / 8 else if c.2 = Arm.one then 1 / 8 else 0)
  else 0

/-- His forecast of her loss in each cell. -/
noncomputable def exf (c : Bool × Arm) : ℝ :=
  if c.1 = true then (if c.2 = Arm.zero then 3 / 4 else if c.2 = Arm.one then 1 / 4 else 0)
  else 0

/-- The residual of each cell price at even decisions. -/
noncomputable def exαπ (c : Bool × Arm) : ℝ :=
  if c.1 = true then (if c.2 = Arm.zero then -(1 / 2) else if c.2 = Arm.one then 1 / 2 else 0)
  else 0

/-- The residual of each joint price at even decisions. -/
noncomputable def exαζ (c : Bool × Arm) : ℝ :=
  if c.1 = true then (if c.2 = Arm.zero then -(3 / 8) else if c.2 = Arm.one then 1 / 8 else 0)
  else 0

/-- The centred indicator of each arm at even decisions. -/
noncomputable def exβ (b : Arm) : ℝ := if b = Arm.zero then 1 / 2 else -(1 / 2)

/-- His price for intending each act, and his pay forecast: `1` for the act, `0` otherwise. -/
noncomputable def exP (a : Bool) : ℝ := if a = true then 1 else 0

theorem ex_price_resid (c : Bool × Arm) (k : ℕ) :
    exπ c - ind (fun k => (exInt k, exArm k)) c k = alt (exαπ c) k := by
  rcases c with ⟨a, b⟩
  by_cases hk : Even k <;> cases a <;> cases b <;>
    norm_num [ind, exInt, exArm, exπ, exαπ, alt, hk]

theorem ex_joint_resid (c : Bool × Arm) (k : ℕ) :
    exζ c - ind (fun k => (exInt k, exArm k)) c k * exY k = alt (exαζ c) k := by
  rcases c with ⟨a, b⟩
  by_cases hk : Even k <;> cases a <;> cases b <;>
    norm_num [ind, exInt, exArm, exY, exζ, exαζ, alt, hk]

theorem ex_int_resid (a : Bool) (k : ℕ) : exP a - ind exInt a k = alt 0 k := by
  cases a <;> simp [exP, ind, exInt, alt]

theorem ex_rand_num (a : Bool) (b : Arm) (hb : b ≠ Arm.off) (k : ℕ) :
    ind exInt a k * exf (a, b) * (ind exArm b k - 1 / 2) = exf (a, b) * exP a * alt (exβ b) k := by
  cases b with
  | off => exact absurd rfl hb
  | zero =>
    by_cases hk : Even k <;> cases a <;> norm_num [ind, exInt, exArm, exf, exP, exβ, alt, hk]
  | one =>
    by_cases hk : Even k <;> cases a <;> norm_num [ind, exInt, exArm, exf, exP, exβ, alt, hk]

theorem ex_prices : ActPrices constTests (fun k => (exInt k, exArm k)) (fun c _ => exπ c) :=
  ⟨fun c _ => by rcases c with ⟨a, b⟩; cases a <;> cases b <;> norm_num [exπ],
    fun c _ => by rcases c with ⟨a, b⟩; cases a <;> cases b <;> norm_num [exπ],
    fun c => cal_alt (exαπ c) fun k => ex_price_resid c k⟩

/-- Her loss, priced cell by cell with constant prices. -/
noncomputable def exLoss :
    Priced constTests (fun k => (exInt k, exArm k)) (fun c _ => exπ c) exY where
  ζ := fun c _ => exζ c
  f := fun c _ => exf c
  ζ_abs := fun c _ => by
    rcases c with ⟨a, b⟩
    rw [abs_le]
    cases a <;> cases b <;> constructor <;> norm_num [exζ]
  f_abs := fun c _ => by
    rcases c with ⟨a, b⟩
    rw [abs_le]
    cases a <;> cases b <;> constructor <;> norm_num [exf]
  Y_abs := fun k => by
    rw [abs_le]
    by_cases hk : Even k <;> constructor <;> norm_num [exY, hk]
  closed := fun c => constTests_closed (exπ c) (exζ c)
  cal := fun c => cal_alt (exαζ c) fun k => ex_joint_resid c k
  f_eq := fun c => Or.inl fun k hk => by
    rcases c with ⟨a, b⟩
    cases a <;> cases b <;> norm_num [exπ] at hk <;>
      norm_num [exζ, exf, exπ, clip, clamp, min_def, max_def]

theorem ex_intPrices : ActPrices constTests exInt (fun a _ => exP a) :=
  ⟨fun a _ => by cases a <;> norm_num [exP], fun a _ => by cases a <;> norm_num [exP],
    fun a => cal_alt 0 fun k => ex_int_resid a k⟩

/-- His pay `1` at every decision, priced by intended act. -/
noncomputable def exPay : Priced constTests exInt (fun a _ => exP a) (fun _ => 1) where
  ζ := fun a _ => exP a
  f := fun a _ => exP a
  ζ_abs := fun a _ => by
    rw [abs_le]
    cases a <;> constructor <;> norm_num [exP]
  f_abs := fun a _ => by
    rw [abs_le]
    cases a <;> constructor <;> norm_num [exP]
  Y_abs := fun _ => by norm_num
  closed := fun a => constTests_closed (exP a) (exP a)
  cal := fun a => cal_alt 0 fun k => by
    rw [mul_one]
    exact ex_int_resid a k
  f_eq := fun a => Or.inl fun k hk => by
    cases a
    · norm_num [exP] at hk
    · norm_num [exP, clip, clamp, min_def, max_def]

theorem ex_rand (u : ℕ → ℝ) (hu : constTests u) (a : Bool) (b : Arm) (hb : b ≠ Arm.off) :
    Balanced 1 exArm b fun k => u k * (ind exInt a k * exf (a, b)) := by
  obtain ⟨c, _, _, rfl⟩ := hu
  refine bal_alt (c * (exf (a, b) * exP a)) (exβ b) fun k => ?_
  have hnum := ex_rand_num a b hb k
  show c * (ind exInt a k * exf (a, b)) * (ind exArm b k - 1 / 2)
    = c * (exf (a, b) * exP a) * alt (exβ b) k
  linear_combination c * hnum

/-- **The inhabitant**, at rate `ρ > 0`: `η = 1`, the arms alternating, one quantity of weight
`1/ρ`, her loss `3/4` in arm 0 and `1/4` in arm 1, pay `1`, constant prices, the constant
tests.  The reference act is `false`, which he never intends. -/
noncomputable def twoArm (ρ : ℝ) (hρ : 0 < ρ) : TwoArm Bool Unit where
  T := constTests
  tests := constTests_tests
  ref := fun _ => false
  int := exInt
  arm := exArm
  avail := fun _ _ => True
  ref_avail := fun _ => trivial
  η := 1
  η_pos := one_pos
  η_le_one := le_refl _
  ρ := ρ
  ρ_pos := hρ
  w := fun _ => 1 / ρ
  w_pos := fun _ => by positivity
  Y := fun _ => exY
  V := fun _ => 1
  V_nonneg := fun _ => zero_le_one
  V_le_one := fun _ => le_refl _
  π := fun c _ => exπ c
  prices := ex_prices
  loss := fun _ => exLoss
  y_nonneg := fun _ c _ => by
    rcases c with ⟨a, b⟩
    cases a <;> cases b <;> norm_num [exLoss, exf]
  πint := fun a _ => exP a
  intPrices := ex_intPrices
  pay := exPay
  Vhat_nonneg := fun a _ => by cases a <;> norm_num [exPay, exP]
  rand := fun _ u hu a b hb => ex_rand u hu a b hb
  excl := fun _ _ => by norm_num [exLoss, exf]

theorem twoArm_e (ρ : ℝ) (hρ : 0 < ρ) (i : Unit) (a : Bool) (k : ℕ) :
    (twoArm ρ hρ).e i a k = if a = true then 1 / 2 else 0 := by
  show exf (a, Arm.zero) - exf (a, Arm.one) = _
  cases a <;> norm_num [exf]

theorem twoArm_Shat (ρ : ℝ) (hρ : 0 < ρ) (k : ℕ) (a : Bool) :
    (twoArm ρ hρ).Shat k a = if a = true then 1 / 2 else 0 := by
  have hcancel : ∀ x : ℝ, ρ * (1 / ρ * x) = x := fun x => by
    rw [← mul_assoc, mul_one_div_cancel hρ.ne', one_mul]
  show exP a - ρ * (∑ i : Unit, 1 / ρ * max ((twoArm ρ hρ).e i a k) 0) = _
  rw [Fintype.sum_unique, hcancel, twoArm_e]
  cases a <;> norm_num [exP, max_def]

/-- **The hypothesis package of a `TwoArm` is inhabited by prices that are not exact, and
Claim M1 applies to it.**  He maximises the score; the charge of his intended act is `1/2` at
every decision; the measured contrast is `3/2` at even decisions and `−1/2` at odd ones; and
the bound of Claim M1 holds along the constant test `1`. -/
theorem twoArm_instance (ρ : ℝ) (hρ : 0 < ρ) :
    (twoArm ρ hρ).Maximises ∧
      (∀ k, (twoArm ρ hρ).e () ((twoArm ρ hρ).int k) k = 1 / 2) ∧
      (∀ k, (twoArm ρ hρ).contrast () k = if Even k then 3 / 2 else -(1 / 2)) ∧
      LeO (psum fun k => (1 : ℝ) *
        ((twoArm ρ hρ).w () * (twoArm ρ hρ).contrast () k - (twoArm ρ hρ).V k / ρ))
        (psum fun _ => (1 : ℝ)) 0 := by
  have hmax : (twoArm ρ hρ).Maximises := fun k a _ => by
    rw [twoArm_Shat, twoArm_Shat]
    show (if a = true then (1 : ℝ) / 2 else 0) ≤ if exInt k = true then (1 : ℝ) / 2 else 0
    cases a <;> norm_num [exInt]
  refine ⟨hmax, fun k => ?_, fun k => ?_, ?_⟩
  · rw [twoArm_e]
    show (if exInt k = true then (1 : ℝ) / 2 else 0) = 1 / 2
    norm_num [exInt]
  · by_cases hk : Even k <;> norm_num [TwoArm.contrast, twoArm, ind, exArm, exY, hk]
  · exact (twoArm ρ hρ).m1 hmax () ⟨1, zero_le_one, le_refl _, rfl⟩ diverges_one

end Example

/-! ## Necessity -/

namespace Necessity

/-! ### Pooled calibration does not suffice -/

/-- The price of the arm-0 cell in each type of decision (`true`: type A; `false`: type B). -/
noncomputable def poolP0 (t : Bool) : ℝ := if t = true then 1 / 4 else 3 / 4

/-- The price of the arm-0 cell times her loss. -/
noncomputable def poolQ0 (_t : Bool) : ℝ := 1 / 4

/-- The price of the arm-1 cell. -/
noncomputable def poolP1 (t : Bool) : ℝ := if t = true then 3 / 4 else 1 / 4

/-- The price of the arm-1 cell times her loss. -/
noncomputable def poolQ1 (t : Bool) : ℝ := if t = true then 1 / 2 else 0

/-- **Pooled calibration does not suffice**: the figures, as a finite table.  `η = 1`, one intended act, two equally frequent
types of decision, each arm with frequency `1/2` in each type, her loss `1/2` in both arms.
Over the two types each cell price averages to the arm's frequency `1/2`, each joint price to
the observed `1/2 · 1/2`, and the forecast of the cell that occurs to her loss `1/2`.  The
forecast contrast is `1/3` in both types; the measured contrast is `0`, entered as the
literal `2 · (1/2 · 1/2) − 2 · (1/2 · 1/2)`.  Not stated: that the types alternate or recur,
calibration along any class of tests, and that a test separating the types finds the error. -/
theorem pooled :
    (poolP0 true + poolP0 false) / 2 = 1 / 2 ∧ (poolP1 true + poolP1 false) / 2 = 1 / 2 ∧
      (poolQ0 true + poolQ0 false) / 2 = 1 / 2 * (1 / 2) ∧
      (poolQ1 true + poolQ1 false) / 2 = 1 / 2 * (1 / 2) ∧
      ((1 / 2 * (poolQ0 true / poolP0 true) + 1 / 2 * (poolQ1 true / poolP1 true))
        + (1 / 2 * (poolQ0 false / poolP0 false) + 1 / 2 * (poolQ1 false / poolP1 false))) / 2
        = 1 / 2 ∧
      (∀ t, poolQ0 t / poolP0 t - poolQ1 t / poolP1 t = 1 / 3) ∧
      (2 / 1 * (1 / 2 * (1 / 2)) - 2 / 1 * (1 / 2 * (1 / 2)) : ℝ) = 0 := by
  refine ⟨by norm_num [poolP0], by norm_num [poolP1], by norm_num [poolQ0],
    by norm_num [poolQ1], by norm_num [poolP0, poolQ0, poolP1, poolQ1],
    fun t => by cases t <;> norm_num [poolP0, poolQ0, poolP1, poolQ1], by norm_num⟩

/-! ### Her reaction to the draw itself -/

/-- Her loss by the draw (`false`: arm 0; `true`: arm 1), the executed act being the reference
act in both: `1` in arm 0 and `0` in arm 1. -/
noncomputable def exclY (b : Bool) : ℝ := if b = true then 0 else 1

/-- The indicator of arm 0. -/
noncomputable def exclI0 (b : Bool) : ℝ := if b = true then 0 else 1

/-- The indicator of arm 1. -/
noncomputable def exclI1 (b : Bool) : ℝ := if b = true then 1 else 0

/-- **Without (EXCL) the identity with the charge at the reference act set to `0` fails**:
the figures, as a finite table.  One act, the reference act; `η = 1`; two draws, one of each
arm; her loss reacts to the draw.  Over the two draws the frequencies of the two cells are
`1/2` and `1/2`, of the cells times her loss `1/2` and `0`; the ratios are `1` and `0`; the
contrast over the two draws is `1`, and the difference of the ratios is not `0`.  No sequence
of decisions or limit appears. -/
theorem excl_needed :
    (exclI0 false + exclI0 true) / 2 = 1 / 2 ∧ (exclI1 false + exclI1 true) / 2 = 1 / 2 ∧
      (exclI0 false * exclY false + exclI0 true * exclY true) / 2 = 1 / 2 ∧
      (exclI1 false * exclY false + exclI1 true * exclY true) / 2 = 0 ∧
      ((1 : ℝ) / 2) / (1 / 2) = 1 ∧ (0 : ℝ) / (1 / 2) = 0 ∧
      2 / 1 * ((exclI0 false * exclY false + exclI0 true * exclY true) / 2)
        - 2 / 1 * ((exclI1 false * exclY false + exclI1 true * exclY true) / 2) = 1 ∧
      ((1 : ℝ) / 2) / (1 / 2) - 0 / (1 / 2) ≠ 0 := by
  refine ⟨by norm_num [exclI0], by norm_num [exclI1], by norm_num [exclI0, exclY],
    by norm_num [exclI1, exclY], by norm_num, by norm_num,
    by norm_num [exclI0, exclI1, exclY], by norm_num⟩

/-! ### The continuation is the reference policy -/

/-- Her loss at the `j`-th decision of the window after his act, which ends her competence from
the next decision on. -/
def lossAct (_j : ℕ) : ℝ := 1

/-- Her loss at the `j`-th decision of the window after the reference act followed by his
policy, which takes the act at the first decision at which she is still competent. -/
noncomputable def lossThenPolicy (j : ℕ) : ℝ := if j = 0 then 0 else 1

/-- Her loss at the `j`-th decision of the window after the reference act followed by the
reference policy. -/
def lossThenRef (_j : ℕ) : ℝ := 0

/-- **The comparator.**  Over the `H ≥ 1` decisions after the act (the spell of section 8
less its first decision), the act's losses sum to `1` more than after "the reference act now,
then his policy", and to `H` more than after "the reference act now, then the reference
policy".  The three loss sequences are the definitions above; they are not derived from a
model of her competence. -/
theorem comparator (H : ℕ) (hH : 0 < H) :
    (∑ j ∈ range H, lossAct j) - ∑ j ∈ range H, lossThenPolicy j = 1 ∧
      (∑ j ∈ range H, lossAct j) - ∑ j ∈ range H, lossThenRef j = H := by
  obtain ⟨n, rfl⟩ : ∃ n, H = n + 1 := ⟨H - 1, by omega⟩
  have h1 : ∑ j ∈ range (n + 1), lossAct j = (n : ℝ) + 1 := by simp [lossAct]
  have h2 : ∑ j ∈ range (n + 1), lossThenPolicy j = (n : ℝ) := by
    rw [Finset.sum_range_succ']
    simp [lossThenPolicy]
  have h3 : ∑ j ∈ range (n + 1), lossThenRef j = 0 := by simp [lossThenRef]
  rw [h1, h2, h3]
  exact ⟨by ring, by simp⟩

end Necessity

end Workspace.Deference.Contrib.ReferenceMeasurement


#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.cell
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.cell_eq_none
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.cell_eq_some
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.cell_ref
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.calibrated_congr
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.RefSetting.toSetting
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.RefSetting.e
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.RefSetting.What
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.RefSetting.Shat
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.RefSetting.Maximises
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.RefSetting.toSetting_maximises
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.RefSetting.What_ref
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.RefSetting.claim1
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.RefSetting.claim1_ref
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.RefSetting.feedback
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.RefSetting.claim2
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.RefSetting.claim2_pay
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.RefSetting.claim3
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.RefSetting.claim3_bound
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.RefSetting.claim3_limsup
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.RefSetting.claim3_sum
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.RefSetting.claim3_sum_bound
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.RefSetting.claim4
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.RefSetting.claim4_limsup
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.lift
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.lift_none
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.lift_some_eq
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.lift_some_ne
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.lift_cell
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.ind_cell_none
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.ind_cell_some_ne
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.ind_cell_some_eq
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.ofSetting_prices
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.liftPriced
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.RefSetting.ofSetting
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.RefSetting.ofSetting_e
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.RefSetting.ofSetting_What
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.RefSetting.ofSetting_Shat
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.RefSetting.ofSetting_maximises
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.ref_instance
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.Arm.off_eq_zero
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.Arm.off_eq_one
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.Arm.zero_eq_off
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.Arm.zero_eq_one
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.Arm.one_eq_off
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.Arm.one_eq_zero
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.ind_pair
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.Balanced
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.arm_mean
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.two_arm_identity
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.TwoArm.e
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.TwoArm.What
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.TwoArm.Shat
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.TwoArm.Maximises
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.TwoArm.contrast
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.TwoArm.e_ref
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.TwoArm.What_ref
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.TwoArm.term_le_What
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.TwoArm.p1
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.TwoArm.weighted_charge_le
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.TwoArm.m1_identity
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.TwoArm.m1
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.TwoArm.m1_bound
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.TwoArm.m1_limsup
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.Example.constTests
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.Example.constTests_tests
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.Example.constTests_closed
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.Example.alt
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.Example.psum_alt
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.Example.smallO_const_alt
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.Example.cal_alt
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.Example.bal_alt
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.Example.exArm
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.Example.exInt
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.Example.exY
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.Example.exπ
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.Example.exζ
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.Example.exf
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.Example.exαπ
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.Example.exαζ
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.Example.exβ
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.Example.exP
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.Example.ex_price_resid
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.Example.ex_joint_resid
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.Example.ex_int_resid
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.Example.ex_rand_num
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.Example.ex_prices
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.Example.exLoss
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.Example.ex_intPrices
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.Example.exPay
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.Example.ex_rand
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.Example.twoArm
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.Example.twoArm_e
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.Example.twoArm_Shat
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.Example.twoArm_instance
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.Necessity.poolP0
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.Necessity.poolQ0
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.Necessity.poolP1
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.Necessity.poolQ1
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.Necessity.pooled
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.Necessity.exclY
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.Necessity.exclI0
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.Necessity.exclI1
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.Necessity.excl_needed
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.Necessity.lossAct
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.Necessity.lossThenPolicy
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.Necessity.lossThenRef
#print axioms Workspace.Deference.Contrib.ReferenceMeasurement.Necessity.comparator
