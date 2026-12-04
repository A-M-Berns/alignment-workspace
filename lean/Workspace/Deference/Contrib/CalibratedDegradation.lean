/-
# Non-manipulation in fact — calibration on the chosen act, and her realised net change in loss

Round `prompts/2026-12-03-in-fact-calibration/`, against `ATTENTION.md` items 172 and 175.
The statement read here is `STATEMENT.md` of
`projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration/`; section numbers below
are its sections.

**Sequences and the two asymptotic relations.**  `psum u K = Σ_{k<K} u k`.  `Diverges u`: the
partial sums exceed every bound eventually.  `SmallO r U`: for every `ε > 0`, eventually
`|r K| ≤ ε · U K` (`r = o(U)`).  `LeO r U c`: for every `ε > 0`, eventually
`r K ≤ (c + ε) · U K`; with `U = psum u` divergent this is `limsup r/U ≤ c` in the form
`DeconfusingCorrigibility.LimsupLE` (`LeO.limsupLE`).

**Tests** (section 5).  A class of tests is a predicate `T` on sequences with values in
`[0, 1]` (`Tests T`).  `ClosedUnder T π ζ`: for every test `u` and every `G : ℝ → ℝ → ℝ` that
is Lipschitz (`Lip2`, an explicit constant against `|p − p'| + |z − z'|`) with values in
`[0, 1]`, `k ↦ u k · G (π k) (ζ k)` is a test.  This is closure under multiplication by every
Lipschitz `[0, 1]`-valued function of the two prices of one act for one outcome.  The functions
the proofs use are shown Lipschitz here: the ramp of `ζ − π` and of `−ζ − π` (`rampG_lip`,
`rampG'_lip`), one minus the cutoff of `π` (`oneSubCut_lip`), and the cutoff of `π` times a
Lipschitz function of the clipped ratio (`cutG_lip`).  Efficient computability of a test is not
represented: `T` is any predicate with these closure properties.

**Ordinary calibration.**  `Calibrated T x y`: for every test `q` with `Diverges q`,
`Σ_{k<K} q k · (x k − y k) = o(Σ_{k<K} q k)`.  The consequence used throughout
(`Calibrated.dominated`): for a test `q ≤ u` pointwise with `Diverges u` and bounded residuals,
the residual sum is `o(psum u)`.

**The selection lemma** (section 6).  For one act (`selection_act`): prices `π ∈ [0, 1]` of the
indicator `I` of taking it and `ζ ∈ [−1, 1]` of `I · D`, both calibrated, the class closed under
their Lipschitz functions, and a forecast `f` equal to `clip (ζ/π)` where `π > 0` and anywhere
in `[−1, 1]` where `π = 0`: for a test `v ≤ u` with `Diverges u`,
`Σ v · I · (f − D) = o(psum u)`.  For the chosen act (`selection`): with `Priced` prices for
every act of a finite type, `Σ u · (f (act k) k − Y k) = o(psum u)` for every divergent test
`u`.  The sequence `act` of chosen acts is an arbitrary function `ℕ → A`.  The reference act
under its convention is the second alternative of `Priced.f_eq` (the forecast equals the
outcome whenever the act is taken) and contributes zero.  Through a Lipschitz function of the
chosen-act forecast (`selection_soft`): `Σ u · h (f) · (f − Y) = o(psum u)`.

**The claims** (section 7; `Setting`).  Claim 1: `Setting.claim1`, `claim1_ref`.  Claim 2:
`Setting.feedback` is `EstimateDegradation.Sequence.FeedbackWithin 0` for
`Setting.toSequence`; `claim2` is `Sequence.theorem2` applied to it; `claim2_pay` bounds the
average of `ρ·W + lam·N − V`.  Claim 3: `claim3` (`Σ u·(w i·D i − V/ρ) ≤ o(psum u)`),
`claim3_bound`, `claim3_limsup`, and `claim3_sum`, `claim3_sum_bound` for the weighted sum.
Claim 4: `claim4`.  The two limsups of the statement's chain are rendered as one `LeO` of the
difference, which implies the chain.

**The quantities in loss-change form** (section 2; `LossChange`).  Over an
`EstimateDegradation.Inventory` with outcomes `X` of the facts and realised worth `U` of the
options on the same space: `dF`, `dR`, `dC`, `dC'`, and the family `lossChange`.  The
covariance identities `dF_eq`, `dR_eq` hold with no hypothesis.  Where her responses under the
act and under the reference act do not depend on `ω` (`NonRandom`) and his estimates are the
means of the outcomes, each equals the increase of the base quantity
(`lossChange_eq_increase`), and degrading in the loss-change sense is
`EstimateDegradation.Menu.Degrades` (`degrades_iff`).

**Necessity and sharpness** (`Necessity`).  `selection_bias`; `pay_range`; `learning`;
`cancellation`; `harm_bought` (a `Setting` at every rate, which is also the inhabitant of the
hypothesis package, `Necessity.claims_instance`).  `selection_bias`, `pay_range`, `learning` and
`cancellation` are finite tables: evaluations of small functions, with no `Setting`, `Priced`,
`Calibrated`, sequence of decisions or limit in them.  The inhabitant `harm` has every price
equal to the quantity it prices, on the class of all sequences with values in `[0, 1]`
(`allTests`), which contains the indicator of the act taken; calibration holds in it as
`x − y = 0`, and no `Setting` with an inexact price is exhibited.

**Reused and restated.**  Imported and used: `EstimateDegradation.Sequence` with
`FeedbackWithin`, `theorem2`, `charge`, `excess`; `EstimateDegradation.Inventory` with `F`, `R`,
`C`, `C'`, `toMenu`; `Menu.Degrades`; `DeconfusingCorrigibility.LimsupLE`;
`LICorrigibility.expectR`.  `DeconfusingCorrigibility.Sequential.UnbiasedFromFeedback` is not
used directly: `Sequence.FeedbackWithin 0` is its form on the structure of
`EstimateDegradation` (`Sequence.feedbackWithin_zero_iff`).  The base menu theorem is not
restated: it holds for any family of quantities.

**Not established here.**  Ordinary calibration is a hypothesis (`ActPrices.cal`,
`Priced.cal`); nothing derives it from a forecaster, and no Logical Induction fact is used or
asserted.  The failure of the sharp selection and the existence of calibrated prices under a
discontinuous rule of choosing rest on probabilistic existence arguments and are not
formalised.  Nothing bounds the positive part of her realised changes.  The inventory's
loss-change forecasts (`LossChange`) and the forecasts of a `Setting` are not linked by a
declaration: a `Setting` takes its outcome sequences as given.

Names are provisional (AGENTS.md standard 6).
-/
import Workspace.Deference.Contrib.EstimateDegradation

namespace Workspace.Deference.Contrib.CalibratedDegradation

open Finset
open Workspace.Deference.Contrib.LICorrigibility (expectR)
open Workspace.Deference.Contrib.DeconfusingCorrigibility (LimsupLE div_le_div_same_denom)
open Workspace.Deference.Contrib.EstimateDegradation (Menu Inventory Sequence)

/-! ## Partial sums -/

/-- The partial sum `Σ_{k<K} u k`. -/
noncomputable def psum (u : ℕ → ℝ) (K : ℕ) : ℝ := ∑ k ∈ range K, u k

theorem psum_add (a b : ℕ → ℝ) (K : ℕ) :
    psum (fun k => a k + b k) K = psum a K + psum b K := by
  unfold psum
  exact Finset.sum_add_distrib

theorem psum_neg (a : ℕ → ℝ) (K : ℕ) : psum (fun k => -a k) K = -psum a K := by
  unfold psum
  rw [Finset.sum_neg_distrib]

theorem psum_const_mul (c : ℝ) (a : ℕ → ℝ) (K : ℕ) :
    psum (fun k => c * a k) K = c * psum a K := by
  unfold psum
  rw [Finset.mul_sum]

theorem psum_le {a b : ℕ → ℝ} (h : ∀ k, a k ≤ b k) (K : ℕ) : psum a K ≤ psum b K :=
  Finset.sum_le_sum fun k _ => h k

theorem psum_nonneg {a : ℕ → ℝ} (h : ∀ k, 0 ≤ a k) (K : ℕ) : 0 ≤ psum a K :=
  Finset.sum_nonneg fun k _ => h k

theorem psum_mono {a : ℕ → ℝ} (h : ∀ k, 0 ≤ a k) {K K' : ℕ} (hK : K ≤ K') :
    psum a K ≤ psum a K' :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hK) fun k _ _ => h k

theorem psum_fsum {ι : Type*} (s : Finset ι) (g : ι → ℕ → ℝ) (K : ℕ) :
    psum (fun k => ∑ i ∈ s, g i k) K = ∑ i ∈ s, psum (g i) K := by
  unfold psum
  rw [Finset.sum_comm]

theorem abs_psum_mul_le {q r : ℕ → ℝ} {B : ℝ} (hq : ∀ k, 0 ≤ q k) (hr : ∀ k, |r k| ≤ B)
    (K : ℕ) : |psum (fun k => q k * r k) K| ≤ B * psum q K := by
  unfold psum
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul, abs_of_nonneg (hq k), mul_comm]
  exact mul_le_mul_of_nonneg_right (hr k) (hq k)

/-- The partial sums of `u` exceed every bound eventually. -/
def Diverges (u : ℕ → ℝ) : Prop := ∀ M : ℝ, ∃ K₀, ∀ K ≥ K₀, M ≤ psum u K

theorem diverges_one : Diverges fun _ => (1 : ℝ) := by
  intro M
  obtain ⟨n, hn⟩ := exists_nat_ge M
  refine ⟨n, fun K hK => ?_⟩
  have hK' : (n : ℝ) ≤ K := by exact_mod_cast hK
  have h1 : psum (fun _ => (1 : ℝ)) K = K := by simp [psum]
  rw [h1]
  linarith

/-! ## The two asymptotic relations -/

/-- `r = o(U)`: for every `ε > 0`, eventually `|r K| ≤ ε · U K`. -/
def SmallO (r U : ℕ → ℝ) : Prop := ∀ ε > 0, ∃ K₀, ∀ K ≥ K₀, |r K| ≤ ε * U K

/-- `limsup r/U ≤ c` in product form: for every `ε > 0`, eventually `r K ≤ (c + ε) · U K`. -/
def LeO (r U : ℕ → ℝ) (c : ℝ) : Prop := ∀ ε > 0, ∃ K₀, ∀ K ≥ K₀, r K ≤ (c + ε) * U K

namespace SmallO

variable {r r' s U U' : ℕ → ℝ}

theorem congr (h : ∀ K, r K = r' K) (hr : SmallO r U) : SmallO r' U := by
  intro ε hε
  obtain ⟨K₀, hK⟩ := hr ε hε
  exact ⟨K₀, fun K hKK => by rw [← h K]; exact hK K hKK⟩

theorem neg (hr : SmallO r U) : SmallO (fun K => -r K) U := by
  intro ε hε
  obtain ⟨K₀, hK⟩ := hr ε hε
  exact ⟨K₀, fun K hKK => by rw [abs_neg]; exact hK K hKK⟩

theorem add (hr : SmallO r U) (hs : SmallO s U) : SmallO (fun K => r K + s K) U := by
  intro ε hε
  obtain ⟨K₁, h₁⟩ := hr (ε / 2) (by positivity)
  obtain ⟨K₂, h₂⟩ := hs (ε / 2) (by positivity)
  refine ⟨max K₁ K₂, fun K hK => ?_⟩
  have a := abs_le.1 (h₁ K (le_trans (le_max_left _ _) hK))
  have b := abs_le.1 (h₂ K (le_trans (le_max_right _ _) hK))
  exact abs_le.2 ⟨by linarith [a.1, b.1], by linarith [a.2, b.2]⟩

theorem const_mul (c : ℝ) (hr : SmallO r U) : SmallO (fun K => c * r K) U := by
  intro ε hε
  have hne : |c| + 1 ≠ 0 := by positivity
  have key : (|c| + 1) * (ε / (|c| + 1)) = ε := by field_simp
  obtain ⟨K₀, h⟩ := hr (ε / (|c| + 1)) (by positivity)
  refine ⟨K₀, fun K hK => ?_⟩
  have h1 := h K hK
  have hc : 0 ≤ |c| := abs_nonneg c
  have hU : 0 ≤ ε / (|c| + 1) * U K := le_trans (abs_nonneg _) h1
  rw [abs_mul]
  calc |c| * |r K| ≤ |c| * (ε / (|c| + 1) * U K) := mul_le_mul_of_nonneg_left h1 hc
    _ ≤ (|c| + 1) * (ε / (|c| + 1) * U K) := by nlinarith
    _ = ε * U K := by rw [← mul_assoc, key]

theorem leO (hr : SmallO r U) : LeO r U 0 := by
  intro ε hε
  obtain ⟨K₀, h⟩ := hr ε hε
  exact ⟨K₀, fun K hK => by rw [zero_add]; exact (le_abs_self _).trans (h K hK)⟩

theorem zero (hU : ∀ K, 0 ≤ U K) : SmallO (fun _ => 0) U := fun ε hε =>
  ⟨0, fun K _ => by rw [abs_zero]; exact mul_nonneg hε.le (hU K)⟩

theorem mono_right (hUU' : ∀ K, U K ≤ U' K) (hr : SmallO r U) : SmallO r U' := by
  intro ε hε
  obtain ⟨K₀, h⟩ := hr ε hε
  exact ⟨K₀, fun K hK => (h K hK).trans (mul_le_mul_of_nonneg_left (hUU' K) hε.le)⟩

theorem fsum {ι : Type*} (t : Finset ι) (g : ι → ℕ → ℝ) (hU : ∀ K, 0 ≤ U K)
    (h : ∀ i ∈ t, SmallO (g i) U) : SmallO (fun K => ∑ i ∈ t, g i K) U := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using SmallO.zero hU
  | insert a t ha ih =>
    have h1 := (h a (Finset.mem_insert_self a t)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact h1.congr fun K => by rw [Finset.sum_insert ha]

end SmallO

section Psum

variable {a b : ℕ → ℝ} {U : ℕ → ℝ}

theorem SmallO.padd (ha : SmallO (psum a) U) (hb : SmallO (psum b) U) :
    SmallO (psum fun k => a k + b k) U :=
  (ha.add hb).congr fun K => (psum_add a b K).symm

theorem SmallO.pneg (ha : SmallO (psum a) U) : SmallO (psum fun k => -a k) U :=
  ha.neg.congr fun K => (psum_neg a K).symm

theorem SmallO.psub (ha : SmallO (psum a) U) (hb : SmallO (psum b) U) :
    SmallO (psum fun k => a k - b k) U :=
  (ha.padd hb.pneg).congr fun K => by
    unfold psum
    exact Finset.sum_congr rfl fun k _ => by ring

theorem SmallO.pconst (c : ℝ) (ha : SmallO (psum a) U) : SmallO (psum fun k => c * a k) U :=
  (ha.const_mul c).congr fun K => (psum_const_mul c a K).symm

theorem SmallO.pfsum {ι : Type*} [Fintype ι] (g : ι → ℕ → ℝ) (hU : ∀ K, 0 ≤ U K)
    (h : ∀ i, SmallO (psum (g i)) U) : SmallO (psum fun k => ∑ i, g i k) U :=
  (SmallO.fsum Finset.univ (fun i => psum (g i)) hU fun i _ => h i).congr fun K =>
    (psum_fsum Finset.univ g K).symm

end Psum

theorem smallO_of_leO {r U : ℕ → ℝ} (h1 : LeO r U 0) (h2 : LeO (fun K => -r K) U 0) :
    SmallO r U := by
  intro ε hε
  obtain ⟨K₁, a⟩ := h1 ε hε
  obtain ⟨K₂, b⟩ := h2 ε hε
  refine ⟨max K₁ K₂, fun K hK => ?_⟩
  have a' := a K (le_trans (le_max_left _ _) hK)
  have b' := b K (le_trans (le_max_right _ _) hK)
  rw [zero_add] at a' b'
  exact abs_le.2 ⟨by linarith, a'⟩

namespace LeO

variable {r r' s U : ℕ → ℝ} {c c' : ℝ}

theorem mono (h : ∀ K, r' K ≤ r K) (hr : LeO r U c) : LeO r' U c := by
  intro ε hε
  obtain ⟨K₀, hK⟩ := hr ε hε
  exact ⟨K₀, fun K hKK => (h K).trans (hK K hKK)⟩

theorem add (hr : LeO r U c) (hs : LeO s U c') : LeO (fun K => r K + s K) U (c + c') := by
  intro ε hε
  obtain ⟨K₁, h₁⟩ := hr (ε / 2) (by positivity)
  obtain ⟨K₂, h₂⟩ := hs (ε / 2) (by positivity)
  refine ⟨max K₁ K₂, fun K hK => ?_⟩
  have a := h₁ K (le_trans (le_max_left _ _) hK)
  have b := h₂ K (le_trans (le_max_right _ _) hK)
  linarith

/-- A bound at every positive constant is a bound at `0`. -/
theorem zero_of_forall_pos (h : ∀ c > 0, LeO r U c) : LeO r U 0 := by
  intro ε hε
  obtain ⟨K₀, hK⟩ := h (ε / 2) (by positivity) (ε / 2) (by positivity)
  exact ⟨K₀, fun K hKK => by
    have := hK K hKK
    rw [zero_add]
    linarith⟩

/-- With `U` the partial sums of a divergent sequence, `LeO r U c` is `limsup r/U ≤ c`. -/
theorem limsupLE {u : ℕ → ℝ} (hu : Diverges u) (h : LeO r (psum u) c) :
    LimsupLE (fun K => r K / psum u K) c := by
  intro γ hγ
  obtain ⟨K₁, h₁⟩ := h γ hγ
  obtain ⟨K₂, h₂⟩ := hu 1
  refine ⟨max K₁ K₂, fun K hK => ?_⟩
  have hpos : 0 < psum u K := lt_of_lt_of_le one_pos (h₂ K (le_trans (le_max_right _ _) hK))
  rw [div_le_iff₀ hpos]
  exact h₁ K (le_trans (le_max_left _ _) hK)

/-- From a pointwise bound `a k ≤ t k + c · u k` and a bound on the sums of `t`. -/
theorem psum_add_const {a t u : ℕ → ℝ} (ht : LeO (psum t) (psum u) c')
    (h : ∀ k, a k ≤ t k + c * u k) : LeO (psum a) (psum u) (c' + c) := by
  intro ε hε
  obtain ⟨K₀, hK⟩ := ht ε hε
  refine ⟨K₀, fun K hKK => ?_⟩
  have h1 := psum_le h K
  rw [psum_add, psum_const_mul] at h1
  have h2 := hK K hKK
  linarith

end LeO

/-- From a pointwise bound `a k ≤ s k + c · u k` with the sums of `s` being `o(psum u)`. -/
theorem leO_psum {a s u : ℕ → ℝ} {c : ℝ} (hs : SmallO (psum s) (psum u))
    (h : ∀ k, a k ≤ s k + c * u k) : LeO (psum a) (psum u) c := by
  have := LeO.psum_add_const hs.leO h
  rwa [zero_add] at this

/-- A weighted residual sum that is `o` of its own weight where the weight diverges is `o` of
any dominating divergent weight, bounded residuals covering the convergent case. -/
theorem smallO_dominated {q u r : ℕ → ℝ} {B : ℝ} (hq : ∀ k, 0 ≤ q k) (hqu : ∀ k, q k ≤ u k)
    (hr : ∀ k, |r k| ≤ B) (hu : Diverges u)
    (h : Diverges q → SmallO (psum fun k => q k * r k) (psum q)) :
    SmallO (psum fun k => q k * r k) (psum u) := by
  by_cases hd : Diverges q
  · exact (h hd).mono_right (psum_le hqu)
  · unfold Diverges at hd
    push Not at hd
    obtain ⟨M, hM⟩ := hd
    have hbd : ∀ K, psum q K ≤ M := fun K => by
      obtain ⟨K', hK', hlt⟩ := hM K
      exact (psum_mono hq hK').trans hlt.le
    have hB : 0 ≤ B := (abs_nonneg _).trans (hr 0)
    intro ε hε
    obtain ⟨K₀, hK₀⟩ := hu (B * M / ε)
    refine ⟨K₀, fun K hK => ?_⟩
    have h1 := abs_psum_mul_le hq hr K
    have h2 := hK₀ K hK
    rw [div_le_iff₀ hε] at h2
    have h3 : B * psum q K ≤ B * M := mul_le_mul_of_nonneg_left (hbd K) hB
    linarith

/-! ## Tests and ordinary calibration -/

/-- A class of tests: sequences with values in `[0, 1]`. -/
structure Tests (T : (ℕ → ℝ) → Prop) : Prop where
  nonneg : ∀ u, T u → ∀ k, 0 ≤ u k
  le_one : ∀ u, T u → ∀ k, u k ≤ 1

/-- `G` is Lipschitz in its two arguments. -/
def Lip2 (G : ℝ → ℝ → ℝ) : Prop :=
  ∃ L : ℝ, ∀ p z p' z', |G p z - G p' z'| ≤ L * (|p - p'| + |z - z'|)

/-- The class is closed under multiplication by every Lipschitz `[0, 1]`-valued function of
the two price sequences `π`, `ζ`. -/
def ClosedUnder (T : (ℕ → ℝ) → Prop) (π ζ : ℕ → ℝ) : Prop :=
  ∀ u, T u → ∀ G : ℝ → ℝ → ℝ, Lip2 G → (∀ p z, 0 ≤ G p z ∧ G p z ≤ 1) →
    T fun k => u k * G (π k) (ζ k)

/-- **Ordinary calibration** of the price sequence `x` for the outcome sequence `y` along the
class: on every test with divergent weight the residual sum is `o` of the weight. -/
def Calibrated (T : (ℕ → ℝ) → Prop) (x y : ℕ → ℝ) : Prop :=
  ∀ q, T q → Diverges q → SmallO (psum fun k => q k * (x k - y k)) (psum q)

/-- **The consequence used throughout.**  For a test `q ≤ u` with `Diverges u` and bounded
residuals, the residual sum is `o(psum u)`. -/
theorem Calibrated.dominated {T : (ℕ → ℝ) → Prop} {x y q u : ℕ → ℝ} {B : ℝ} (hT : Tests T)
    (hc : Calibrated T x y) (hq : T q) (hqu : ∀ k, q k ≤ u k) (hb : ∀ k, |x k - y k| ≤ B)
    (hu : Diverges u) : SmallO (psum fun k => q k * (x k - y k)) (psum u) :=
  smallO_dominated (hT.nonneg q hq) hqu hb hu (hc q hq)

/-- A sequence is calibrated for itself. -/
theorem calibrated_self {T : (ℕ → ℝ) → Prop} (hT : Tests T) (x : ℕ → ℝ) : Calibrated T x x := by
  intro q hq _
  refine (SmallO.zero (psum_nonneg (hT.nonneg q hq))).congr fun K => ?_
  unfold psum
  exact (Finset.sum_eq_zero fun k _ => by rw [sub_self, mul_zero]).symm

/-! ## The clip, the ramp and the cutoff -/

/-- `t` clamped to `[a, b]`. -/
noncomputable def clamp (a b t : ℝ) : ℝ := max a (min b t)

theorem clamp_ge (a b t : ℝ) : a ≤ clamp a b t := le_max_left _ _

theorem clamp_le {a b : ℝ} (hab : a ≤ b) (t : ℝ) : clamp a b t ≤ b :=
  max_le hab (min_le_left _ _)

theorem clamp_lip (a b x y : ℝ) : |clamp a b x - clamp a b y| ≤ |x - y| := by
  have key : ∀ x y : ℝ, x ≤ y →
      clamp a b x ≤ clamp a b y ∧ clamp a b y ≤ clamp a b x + (y - x) := by
    intro x y hxy
    simp only [clamp]
    refine ⟨max_le_max le_rfl (min_le_min le_rfl hxy), ?_⟩
    have h0 : min b y - (y - x) ≤ min b x :=
      le_min (by linarith [min_le_left b y]) (by linarith [min_le_right b y])
    exact max_le (by linarith [le_max_left a (min b x)])
      (by linarith [le_max_right a (min b x)])
  rcases le_total x y with h | h
  · obtain ⟨h1, h2⟩ := key x y h
    rw [abs_of_nonpos (sub_nonpos.2 h), abs_le]
    constructor <;> linarith
  · obtain ⟨h1, h2⟩ := key y x h
    rw [abs_of_nonneg (sub_nonneg.2 h), abs_le]
    constructor <;> linarith

/-- The clip to `[−1, 1]`. -/
noncomputable def clip (t : ℝ) : ℝ := clamp (-1) 1 t

theorem abs_clip_le (t : ℝ) : |clip t| ≤ 1 :=
  abs_le.2 ⟨clamp_ge _ _ _, clamp_le (by norm_num) _⟩

/-- The ramp `s_δ(t) = min(1, max(0, t/δ))`. -/
noncomputable def ramp (δ t : ℝ) : ℝ := clamp 0 1 (t / δ)

theorem ramp_nonneg (δ t : ℝ) : 0 ≤ ramp δ t := clamp_ge _ _ _

theorem ramp_le_one (δ t : ℝ) : ramp δ t ≤ 1 := clamp_le zero_le_one _

theorem ramp_of_nonpos {δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ 0) : ramp δ t = 0 := by
  unfold ramp clamp
  exact max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg ht hδ.le))

theorem ramp_of_ge {δ t : ℝ} (hδ : 0 < δ) (ht : δ ≤ t) : ramp δ t = 1 := by
  unfold ramp clamp
  have h1 : 1 ≤ t / δ := by
    rw [le_div_iff₀ hδ]
    linarith
  rw [min_eq_left h1]
  exact max_eq_right zero_le_one

theorem ramp_of_mem {δ t : ℝ} (hδ : 0 < δ) (h0 : 0 ≤ t) (h1 : t ≤ δ) : ramp δ t = t / δ := by
  unfold ramp clamp
  have h2 : t / δ ≤ 1 := by
    rw [div_le_iff₀ hδ]
    linarith
  rw [min_eq_right h2]
  exact max_eq_right (div_nonneg h0 hδ.le)

/-- `t₊ ≤ s_δ(t) · t + δ/4`. -/
theorem pos_part_le_ramp {δ : ℝ} (hδ : 0 < δ) (t : ℝ) : max t 0 ≤ ramp δ t * t + δ / 4 := by
  rcases le_total t 0 with h | h
  · rw [ramp_of_nonpos hδ h, max_eq_right h]
    linarith
  · rw [max_eq_left h]
    rcases le_total t δ with h' | h'
    · rw [ramp_of_mem hδ h h']
      have e : t / δ * t = t ^ 2 / δ := by ring
      rw [e]
      have h2 : t - δ / 4 ≤ t ^ 2 / δ := by
        rw [le_div_iff₀ hδ]
        nlinarith [sq_nonneg (t - δ / 2)]
      linarith
    · rw [ramp_of_ge hδ h']
      linarith

/-- `(1 − s_δ(e)) · e ≤ δ/4`. -/
theorem one_sub_ramp_mul_le {δ : ℝ} (hδ : 0 < δ) (e : ℝ) : (1 - ramp δ e) * e ≤ δ / 4 := by
  have h1 := pos_part_le_ramp hδ e
  have h2 := le_max_left e 0
  linarith

theorem ramp_lip {δ : ℝ} (hδ : 0 < δ) (t t' : ℝ) : |ramp δ t - ramp δ t'| ≤ |t - t'| / δ := by
  unfold ramp
  refine (clamp_lip _ _ _ _).trans (le_of_eq ?_)
  rw [← sub_div, abs_div, abs_of_pos hδ]

/-- The cutoff `c_η(p) = min(1, max(0, (p − η)/η))`. -/
noncomputable def cutoff (η p : ℝ) : ℝ := ramp η (p - η)

theorem cutoff_nonneg (η p : ℝ) : 0 ≤ cutoff η p := ramp_nonneg _ _

theorem cutoff_le_one (η p : ℝ) : cutoff η p ≤ 1 := ramp_le_one _ _

theorem cutoff_of_le {η p : ℝ} (hη : 0 < η) (h : p ≤ η) : cutoff η p = 0 :=
  ramp_of_nonpos hη (by linarith)

/-- `(1 − c_η(p)) · p ≤ 2η` for `p ≥ 0`. -/
theorem one_sub_cutoff_mul_le {η p : ℝ} (hη : 0 < η) (hp : 0 ≤ p) :
    (1 - cutoff η p) * p ≤ 2 * η := by
  rcases le_total p (2 * η) with h | h
  · have h0 := mul_nonneg (cutoff_nonneg η p) hp
    linarith
  · have h1 : cutoff η p = 1 := ramp_of_ge hη (by linarith)
    rw [h1]
    linarith

/-- For `p > 0`, `p · clip (z/p)` is `z` clamped to `[−p, p]`. -/
theorem mul_clip {p : ℝ} (hp : 0 < p) (z : ℝ) : p * clip (z / p) = clamp (-p) p z := by
  have hne : p ≠ 0 := hp.ne'
  unfold clip clamp
  rcases le_total p z with h | h
  · have h1 : (1 : ℝ) ≤ z / p := by
      rw [le_div_iff₀ hp]
      linarith
    rw [min_eq_left h1, min_eq_left h, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1),
      max_eq_right (by linarith : -p ≤ p), mul_one]
  · have h1 : z / p ≤ 1 := by
      rw [div_le_iff₀ hp]
      linarith
    rw [min_eq_right h1, min_eq_right h]
    rcases le_total (-p) z with h' | h'
    · have h2 : (-1 : ℝ) ≤ z / p := by
        rw [le_div_iff₀ hp]
        linarith
      rw [max_eq_right h2, max_eq_right h']
      field_simp
    · have h2 : z / p ≤ -1 := by
        rw [div_le_iff₀ hp]
        linarith
      rw [max_eq_left h2, max_eq_left h']
      ring

/-- `|π·f − ζ| ≤ (ζ − π)₊ + (−ζ − π)₊` for a forecast equal to the clipped ratio where
`π > 0`, and for any forecast where `π = 0`. -/
theorem abs_mul_forecast_sub {p z f : ℝ} (hp : 0 ≤ p) (hf : 0 < p → f = clip (z / p)) :
    |p * f - z| ≤ max (z - p) 0 + max (-z - p) 0 := by
  have a := le_max_right (z - p) 0
  have b := le_max_right (-z - p) 0
  have a' := le_max_left (z - p) 0
  have b' := le_max_left (-z - p) 0
  rcases hp.eq_or_lt with h | h
  · subst h
    rw [zero_mul, zero_sub, abs_neg]
    rcases le_total 0 z with hz | hz
    · rw [abs_of_nonneg hz]
      linarith
    · rw [abs_of_nonpos hz]
      linarith
  · rw [hf h, mul_clip h]
    unfold clamp
    rcases le_total p z with h1 | h1
    · rw [min_eq_left h1, max_eq_right (by linarith : -p ≤ p), abs_of_nonpos (by linarith)]
      linarith
    · rw [min_eq_right h1]
      rcases le_total (-p) z with h2 | h2
      · rw [max_eq_right h2, sub_self, abs_zero]
        linarith
      · rw [max_eq_left h2, abs_of_nonneg (by linarith)]
        linarith

theorem posPart_sub_negPart (x : ℝ) : x = max x 0 - max (-x) 0 := by
  rcases le_total 0 x with h | h
  · rw [max_eq_left h, max_eq_right (by linarith : -x ≤ 0)]
    ring
  · rw [max_eq_right h, max_eq_left (by linarith : (0 : ℝ) ≤ -x)]
    ring

/-! ## The Lipschitz functions of the prices the proofs use -/

/-- The ramp of `ζ − π`. -/
noncomputable def rampG (δ p z : ℝ) : ℝ := ramp δ (z - p)

/-- The ramp of `−ζ − π`. -/
noncomputable def rampG' (δ p z : ℝ) : ℝ := ramp δ (-z - p)

/-- One minus the cutoff of `π`. -/
noncomputable def oneSubCut (η p : ℝ) (_z : ℝ) : ℝ := 1 - cutoff η p

/-- The cutoff of `π` times `h` of the clipped ratio; the denominator `max p η` equals `p`
wherever the cutoff is positive. -/
noncomputable def cutG (η : ℝ) (h : ℝ → ℝ) (p z : ℝ) : ℝ :=
  cutoff η p * h (clip (z / max p η))

theorem abs_sub_le_sum (p p' z z' : ℝ) : |z - z' - (p - p')| ≤ |p - p'| + |z - z'| := by
  have h1 := neg_abs_le (p - p')
  have h2 := le_abs_self (p - p')
  have h3 := neg_abs_le (z - z')
  have h4 := le_abs_self (z - z')
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem div_le_inv_mul {x y δ : ℝ} (hδ : 0 < δ) (h : x ≤ y) : x / δ ≤ 1 / δ * y := by
  rw [div_eq_mul_inv, one_div, mul_comm]
  exact mul_le_mul_of_nonneg_left h (inv_nonneg.2 hδ.le)

theorem rampG_lip {δ : ℝ} (hδ : 0 < δ) : Lip2 (rampG δ) := by
  refine ⟨1 / δ, fun p z p' z' => ?_⟩
  unfold rampG
  refine (ramp_lip hδ _ _).trans (div_le_inv_mul hδ ?_)
  have e : z - p - (z' - p') = z - z' - (p - p') := by ring
  rw [e]
  exact abs_sub_le_sum p p' z z'

theorem rampG_mem (δ p z : ℝ) : 0 ≤ rampG δ p z ∧ rampG δ p z ≤ 1 :=
  ⟨ramp_nonneg _ _, ramp_le_one _ _⟩

theorem rampG'_lip {δ : ℝ} (hδ : 0 < δ) : Lip2 (rampG' δ) := by
  refine ⟨1 / δ, fun p z p' z' => ?_⟩
  unfold rampG'
  refine (ramp_lip hδ _ _).trans (div_le_inv_mul hδ ?_)
  have e : -z - p - (-z' - p') = -(z - z') - (p - p') := by ring
  rw [e]
  have h := abs_sub_le_sum p p' (-z) (-z')
  have e2 : -z - -z' = -(z - z') := by ring
  rw [e2, abs_neg] at h
  exact h

theorem rampG'_mem (δ p z : ℝ) : 0 ≤ rampG' δ p z ∧ rampG' δ p z ≤ 1 :=
  ⟨ramp_nonneg _ _, ramp_le_one _ _⟩

theorem oneSubCut_lip {η : ℝ} (hη : 0 < η) : Lip2 (oneSubCut η) := by
  refine ⟨1 / η, fun p z p' z' => ?_⟩
  unfold oneSubCut cutoff
  have h := ramp_lip hη (p' - η) (p - η)
  have e : p' - η - (p - η) = -(p - p') := by ring
  rw [e, abs_neg] at h
  have e2 : 1 - ramp η (p - η) - (1 - ramp η (p' - η)) = ramp η (p' - η) - ramp η (p - η) := by
    ring
  rw [e2]
  exact h.trans (div_le_inv_mul hη (by linarith [abs_nonneg (z - z')]))

theorem oneSubCut_mem (η p z : ℝ) : 0 ≤ oneSubCut η p z ∧ oneSubCut η p z ≤ 1 := by
  unfold oneSubCut
  exact ⟨by linarith [cutoff_le_one η p], by linarith [cutoff_nonneg η p]⟩

theorem abs_max_sub_max_right (a b c : ℝ) : |max a c - max b c| ≤ |a - b| := by
  have h1 := neg_abs_le (a - b)
  have h2 := le_abs_self (a - b)
  rcases le_total a c with ha | ha <;> rcases le_total b c with hb | hb
  · rw [max_eq_right ha, max_eq_right hb, sub_self, abs_zero]
    exact abs_nonneg _
  · rw [max_eq_right ha, max_eq_left hb, abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_left ha, max_eq_right hb, abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left ha, max_eq_left hb]

/-- `z` clamped to `[−q, q]` moves by at most `|q − q'|` with `q`. -/
theorem clamp_sym_lip (q q' z : ℝ) : |clamp (-q) q z - clamp (-q') q' z| ≤ |q - q'| := by
  have key : ∀ q q' : ℝ, q ≤ q' →
      clamp (-q') q' z ≤ clamp (-q) q z + (q' - q) ∧
      clamp (-q) q z ≤ clamp (-q') q' z + (q' - q) := by
    intro q q' hqq
    simp only [clamp]
    have hA1 : min q z ≤ min q' z := min_le_min hqq le_rfl
    have hA2 : min q' z - (q' - q) ≤ min q z :=
      le_min (by linarith [min_le_left q' z]) (by linarith [min_le_right q' z])
    exact ⟨max_le (by linarith [le_max_left (-q) (min q z)])
        (by linarith [le_max_right (-q) (min q z)]),
      max_le (by linarith [le_max_left (-q') (min q' z)])
        (by linarith [le_max_right (-q') (min q' z)])⟩
  rcases le_total q q' with h | h
  · obtain ⟨h1, h2⟩ := key q q' h
    rw [abs_of_nonpos (sub_nonpos.2 h), abs_le]
    constructor <;> linarith
  · obtain ⟨h1, h2⟩ := key q' q h
    rw [abs_of_nonneg (sub_nonneg.2 h), abs_le]
    constructor <;> linarith

/-- The clipped ratio with denominator bounded below by `η` is Lipschitz with constant
`2/η`. -/
theorem clipRatio_lip {η : ℝ} (hη : 0 < η) (p z p' z' : ℝ) :
    |clip (z / max p η) - clip (z' / max p' η)| ≤ 2 / η * (|p - p'| + |z - z'|) := by
  have hqq : |max p η - max p' η| ≤ |p - p'| := abs_max_sub_max_right p p' η
  have hq : 0 < max p η := lt_of_lt_of_le hη (le_max_right _ _)
  have hq' : 0 < max p' η := lt_of_lt_of_le hη (le_max_right _ _)
  have hηq : η ≤ max p η := le_max_right _ _
  generalize max p η = q at hqq hq hηq
  generalize max p' η = q' at hqq hq'
  have e1 : clip (z / q) = clamp (-q) q z / q :=
    eq_div_of_mul_eq hq.ne' (by rw [mul_comm]; exact mul_clip hq z)
  have e2 : clip (z' / q') = clamp (-q') q' z' / q' :=
    eq_div_of_mul_eq hq'.ne' (by rw [mul_comm]; exact mul_clip hq' z')
  rw [e1, e2]
  have hm2 : |clamp (-q') q' z'| ≤ q' :=
    abs_le.2 ⟨clamp_ge _ _ _, clamp_le (by linarith) _⟩
  have h12 : |clamp (-q) q z - clamp (-q') q' z'| ≤ |p - p'| + |z - z'| := by
    have s1 := abs_le.1 (clamp_lip (-q) q z z')
    have s2 := abs_le.1 (clamp_sym_lip q q' z')
    have s3 := abs_le.1 hqq
    have s4 := abs_nonneg (p - p')
    exact abs_le.2 ⟨by linarith [s1.1, s2.1], by linarith [s1.2, s2.2]⟩
  generalize clamp (-q) q z = m1 at h12
  generalize clamp (-q') q' z' = m2 at h12 hm2
  have hd0 : 0 ≤ |p - p'| + |z - z'| := by positivity
  have hqd : |q' - q| ≤ |p - p'| + |z - z'| := by
    rw [abs_sub_comm]
    linarith [abs_nonneg (z - z')]
  generalize |p - p'| + |z - z'| = d at h12 hd0 hqd
  have e : m1 / q - m2 / q' = ((m1 - m2) * q' + m2 * (q' - q)) / (q * q') := by
    field_simp
    ring
  rw [e, abs_div, abs_of_pos (mul_pos hq hq'), div_le_iff₀ (mul_pos hq hq')]
  have hX : |(m1 - m2) * q'| ≤ d * q' := by
    rw [abs_mul, abs_of_pos hq']
    exact mul_le_mul_of_nonneg_right h12 hq'.le
  have hY : |m2 * (q' - q)| ≤ q' * d := by
    rw [abs_mul]
    exact mul_le_mul hm2 hqd (abs_nonneg _) hq'.le
  have hX' := abs_le.1 hX
  have hY' := abs_le.1 hY
  have hnum : |(m1 - m2) * q' + m2 * (q' - q)| ≤ 2 * d * q' :=
    abs_le.2 ⟨by linarith [hX'.1, hY'.1], by linarith [hX'.2, hY'.2]⟩
  have hq1 : 1 ≤ q / η := by
    rw [le_div_iff₀ hη]
    linarith
  have h2 : 2 * d * q' * 1 ≤ 2 * d * q' * (q / η) :=
    mul_le_mul_of_nonneg_left hq1 (by positivity)
  have e3 : 2 / η * d * (q * q') = 2 * d * q' * (q / η) := by ring
  rw [e3]
  linarith

theorem abs_mul_sub_mul_le {c c' H H' A B : ℝ} (hH0 : 0 ≤ H) (hH1 : H ≤ 1) (hc0 : 0 ≤ c')
    (hc1 : c' ≤ 1) (hA : |c - c'| ≤ A) (hB : |H - H'| ≤ B) : |c * H - c' * H'| ≤ A + B := by
  have t1 : |(c - c') * H| ≤ A := by
    rw [abs_mul, abs_of_nonneg hH0]
    calc |c - c'| * H ≤ |c - c'| * 1 := mul_le_mul_of_nonneg_left hH1 (abs_nonneg _)
      _ ≤ A := by rw [mul_one]; exact hA
  have t2 : |c' * (H - H')| ≤ B := by
    rw [abs_mul, abs_of_nonneg hc0]
    calc c' * |H - H'| ≤ 1 * |H - H'| := mul_le_mul_of_nonneg_right hc1 (abs_nonneg _)
      _ ≤ B := by rw [one_mul]; exact hB
  have e : c * H - c' * H' = (c - c') * H + c' * (H - H') := by ring
  rw [e]
  have t1' := abs_le.1 t1
  have t2' := abs_le.1 t2
  exact abs_le.2 ⟨by linarith [t1'.1, t2'.1], by linarith [t1'.2, t2'.2]⟩

theorem cutG_mem {η : ℝ} {h : ℝ → ℝ} (hh : ∀ x, |x| ≤ 1 → 0 ≤ h x ∧ h x ≤ 1) (p z : ℝ) :
    0 ≤ cutG η h p z ∧ cutG η h p z ≤ 1 := by
  unfold cutG
  obtain ⟨h0, h1⟩ := hh _ (abs_clip_le (z / max p η))
  have c0 := cutoff_nonneg η p
  have c1 := cutoff_le_one η p
  exact ⟨mul_nonneg c0 h0, by nlinarith [mul_le_mul c1 h1 h0 zero_le_one]⟩

theorem cutG_lip {η : ℝ} (hη : 0 < η) {h : ℝ → ℝ} {Lh : ℝ} (hL0 : 0 ≤ Lh)
    (hh : ∀ x, |x| ≤ 1 → 0 ≤ h x ∧ h x ≤ 1) (hhL : ∀ x y, |h x - h y| ≤ Lh * |x - y|) :
    Lip2 (cutG η h) := by
  refine ⟨1 / η + Lh * (2 / η), fun p z p' z' => ?_⟩
  unfold cutG
  obtain ⟨H0, H1⟩ := hh _ (abs_clip_le (z / max p η))
  have hA : |cutoff η p - cutoff η p'| ≤ 1 / η * (|p - p'| + |z - z'|) := by
    unfold cutoff
    have h1 := ramp_lip hη (p - η) (p' - η)
    have e : p - η - (p' - η) = p - p' := by ring
    rw [e] at h1
    exact h1.trans (div_le_inv_mul hη (by linarith [abs_nonneg (z - z')]))
  have hB : |h (clip (z / max p η)) - h (clip (z' / max p' η))|
      ≤ Lh * (2 / η * (|p - p'| + |z - z'|)) :=
    (hhL _ _).trans (mul_le_mul_of_nonneg_left (clipRatio_lip hη p z p' z') hL0)
  have h := abs_mul_sub_mul_le H0 H1 (cutoff_nonneg η p') (cutoff_le_one η p') hA hB
  have e : 1 / η * (|p - p'| + |z - z'|) + Lh * (2 / η * (|p - p'| + |z - z'|))
      = (1 / η + Lh * (2 / η)) * (|p - p'| + |z - z'|) := by ring
  rw [e] at h
  exact h

/-- Where the forecast is the clipped ratio, `cutG` is the cutoff times `h` of the forecast. -/
theorem cutG_eq {η : ℝ} (hη : 0 < η) (h : ℝ → ℝ) {p z f : ℝ} (hf : 0 < p → f = clip (z / p)) :
    cutG η h p z = cutoff η p * h f := by
  unfold cutG
  by_cases hp : p ≤ η
  · rw [cutoff_of_le hη hp, zero_mul, zero_mul]
  · have hp' : η < p := not_le.1 hp
    rw [max_eq_left hp'.le, hf (hη.trans hp')]

theorem posPart_mem (x : ℝ) (hx : |x| ≤ 1) : 0 ≤ max x 0 ∧ max x 0 ≤ 1 :=
  ⟨le_max_right _ _, max_le (abs_le.1 hx).2 zero_le_one⟩

theorem posPart_lip (x y : ℝ) : |max x 0 - max y 0| ≤ 1 * |x - y| := by
  rw [one_mul]
  exact abs_max_sub_max_right x y 0

theorem negPart_mem (x : ℝ) (hx : |x| ≤ 1) : 0 ≤ max (-x) 0 ∧ max (-x) 0 ≤ 1 :=
  ⟨le_max_right _ _, max_le (by linarith [(abs_le.1 hx).1]) zero_le_one⟩

theorem negPart_lip (x y : ℝ) : |max (-x) 0 - max (-y) 0| ≤ 1 * |x - y| := by
  rw [one_mul]
  have h := abs_max_sub_max_right (-x) (-y) 0
  have e : -x - -y = -(x - y) := by ring
  rw [e, abs_neg] at h
  exact h

/-! ## The selection lemma -/

/-- **The mass of a test on the decisions where the act's price is below the cutoff.**
`Σ v · (1 − c_η(π)) · I ≤ 2η · psum u + o(psum u)`. -/
theorem rare_mass {T : (ℕ → ℝ) → Prop} (hT : Tests T) {π ζ I u v : ℕ → ℝ}
    (hcl : ClosedUnder T π ζ) (hπ0 : ∀ k, 0 ≤ π k) (hπ1 : ∀ k, π k ≤ 1)
    (hI0 : ∀ k, 0 ≤ I k) (hI1 : ∀ k, I k ≤ 1) (hcπ : Calibrated T π I)
    (hv : T v) (hvu : ∀ k, v k ≤ u k) (hu : Diverges u) {η : ℝ} (hη : 0 < η) :
    LeO (psum fun k => v k * (1 - cutoff η (π k)) * I k) (psum u) (2 * η) := by
  have hv0 := hT.nonneg v hv
  have hbπ : ∀ k, |π k - I k| ≤ 1 := fun k =>
    abs_le.2 ⟨by linarith [hπ0 k, hI1 k], by linarith [hπ1 k, hI0 k]⟩
  have hq := hcl v hv (oneSubCut η) (oneSubCut_lip hη) (oneSubCut_mem η)
  have hqu : ∀ k, v k * oneSubCut η (π k) (ζ k) ≤ u k := fun k =>
    (mul_le_of_le_one_right (hv0 k) (oneSubCut_mem η _ _).2).trans (hvu k)
  have hA := hcπ.dominated hT hq hqu hbπ hu
  refine leO_psum hA.pneg fun k => ?_
  have h1 := one_sub_cutoff_mul_le hη (hπ0 k)
  have h2 := mul_le_mul_of_nonneg_left h1 (hv0 k)
  have h3 := mul_le_mul_of_nonneg_left (hvu k) (by positivity : (0 : ℝ) ≤ 2 * η)
  show _ ≤ -(v k * (1 - cutoff η (π k)) * (π k - I k)) + 2 * η * u k
  nlinarith [h2, h3]

/-- **The selection lemma, one act.**  Prices `π ∈ [0, 1]` of the indicator `I` of taking the
act and `ζ ∈ [−1, 1]` of `I · D`, both calibrated along a class closed under Lipschitz
functions of them; a forecast `f ∈ [−1, 1]` equal to `clip (ζ/π)` where `π > 0`.  Then for a
test `v ≤ u` with `Diverges u`: `Σ v · I · (f − D) = o(psum u)`. -/
theorem selection_act {T : (ℕ → ℝ) → Prop} (hT : Tests T) {π ζ I D f u v : ℕ → ℝ}
    (hcl : ClosedUnder T π ζ) (hπ0 : ∀ k, 0 ≤ π k) (hπ1 : ∀ k, π k ≤ 1)
    (hζ : ∀ k, |ζ k| ≤ 1) (hI : ∀ k, I k = 0 ∨ I k = 1) (hD : ∀ k, |D k| ≤ 1)
    (hf1 : ∀ k, |f k| ≤ 1) (hf : ∀ k, 0 < π k → f k = clip (ζ k / π k))
    (hcπ : Calibrated T π I) (hcζ : Calibrated T ζ fun k => I k * D k)
    (hv : T v) (hvu : ∀ k, v k ≤ u k) (hu : Diverges u) :
    SmallO (psum fun k => v k * (I k * (f k - D k))) (psum u) := by
  have hv0 := hT.nonneg v hv
  have hI0 : ∀ k, 0 ≤ I k := fun k => by
    rcases hI k with h | h <;> norm_num [h]
  have hI1 : ∀ k, I k ≤ 1 := fun k => by
    rcases hI k with h | h <;> norm_num [h]
  have hbπ : ∀ k, |π k - I k| ≤ 1 := fun k =>
    abs_le.2 ⟨by linarith [hπ0 k, hI1 k], by linarith [hπ1 k, hI0 k]⟩
  have hID : ∀ k, |I k * D k| ≤ 1 := fun k => by
    rcases hI k with h | h
    · rw [h, zero_mul, abs_zero]
      exact zero_le_one
    · rw [h, one_mul]
      exact hD k
  have hbζ : ∀ k, |ζ k - I k * D k| ≤ 2 := fun k => by
    have a := abs_le.1 (hζ k)
    have b := abs_le.1 (hID k)
    exact abs_le.2 ⟨by linarith [a.1, b.2], by linarith [a.2, b.1]⟩
  -- the residuals of a test of the form `v · G(π, ζ)`
  have cal : ∀ G : ℝ → ℝ → ℝ, Lip2 G → (∀ p z, 0 ≤ G p z ∧ G p z ≤ 1) →
      SmallO (psum fun k => v k * G (π k) (ζ k) * (π k - I k)) (psum u) ∧
      SmallO (psum fun k => v k * G (π k) (ζ k) * (ζ k - I k * D k)) (psum u) := by
    intro G hG hG01
    have hq := hcl v hv G hG hG01
    have hqu : ∀ k, v k * G (π k) (ζ k) ≤ u k := fun k =>
      (mul_le_of_le_one_right (hv0 k) (hG01 _ _).2).trans (hvu k)
    exact ⟨hcπ.dominated hT hq hqu hbπ hu, hcζ.dominated hT hq hqu hbζ hu⟩
  -- third term
  have hT3 : SmallO (psum fun k => v k * (ζ k - I k * D k)) (psum u) :=
    hcζ.dominated hT hv hvu hbζ hu
  -- second term
  have hP : LeO (psum fun k => v k * max (ζ k - π k) 0) (psum u) 0 := by
    refine LeO.zero_of_forall_pos fun c hc => ?_
    have hδ : (0 : ℝ) < 4 * c := by positivity
    obtain ⟨hA, hB⟩ := cal (rampG (4 * c)) (rampG_lip hδ) (rampG_mem _)
    refine leO_psum (hB.psub hA) fun k => ?_
    have hr := pos_part_le_ramp hδ (ζ k - π k)
    have hs0 : 0 ≤ ramp (4 * c) (ζ k - π k) := ramp_nonneg _ _
    have h1 := mul_le_mul_of_nonneg_left hr (hv0 k)
    have h2 : 0 ≤ v k * ramp (4 * c) (ζ k - π k) * (I k * (1 - D k)) :=
      mul_nonneg (mul_nonneg (hv0 k) hs0)
        (mul_nonneg (hI0 k) (by linarith [(abs_le.1 (hD k)).2]))
    have h3 := mul_le_mul_of_nonneg_left (hvu k) hc.le
    show _ ≤ v k * ramp (4 * c) (ζ k - π k) * (ζ k - I k * D k)
      - v k * ramp (4 * c) (ζ k - π k) * (π k - I k) + c * u k
    nlinarith [h1, h2, h3]
  have hN : LeO (psum fun k => v k * max (-ζ k - π k) 0) (psum u) 0 := by
    refine LeO.zero_of_forall_pos fun c hc => ?_
    have hδ : (0 : ℝ) < 4 * c := by positivity
    obtain ⟨hA, hB⟩ := cal (rampG' (4 * c)) (rampG'_lip hδ) (rampG'_mem _)
    refine leO_psum (hB.pneg.psub hA) fun k => ?_
    have hr := pos_part_le_ramp hδ (-ζ k - π k)
    have hs0 : 0 ≤ ramp (4 * c) (-ζ k - π k) := ramp_nonneg _ _
    have h1 := mul_le_mul_of_nonneg_left hr (hv0 k)
    have h2 : 0 ≤ v k * ramp (4 * c) (-ζ k - π k) * (I k * (1 + D k)) :=
      mul_nonneg (mul_nonneg (hv0 k) hs0)
        (mul_nonneg (hI0 k) (by linarith [(abs_le.1 (hD k)).1]))
    have h3 := mul_le_mul_of_nonneg_left (hvu k) hc.le
    show _ ≤ -(v k * ramp (4 * c) (-ζ k - π k) * (ζ k - I k * D k))
      - v k * ramp (4 * c) (-ζ k - π k) * (π k - I k) + c * u k
    nlinarith [h1, h2, h3]
  have hT2 : SmallO (psum fun k => v k * (π k * f k - ζ k)) (psum u) := by
    have hsum : LeO (psum fun k => v k * max (ζ k - π k) 0 + v k * max (-ζ k - π k) 0)
        (psum u) 0 := by
      have h := hP.add hN
      rw [add_zero] at h
      exact h.mono fun K => le_of_eq (psum_add _ _ K)
    refine smallO_of_leO (hsum.mono fun K => psum_le (fun k => ?_) K)
      (hsum.mono fun K => ?_)
    · have habs := abs_le.1 (abs_mul_forecast_sub (hπ0 k) (hf k))
      have h := mul_le_mul_of_nonneg_left habs.2 (hv0 k)
      linarith
    · rw [← psum_neg]
      refine psum_le (fun k => ?_) K
      have habs := abs_le.1 (abs_mul_forecast_sub (hπ0 k) (hf k))
      have h := mul_le_mul_of_nonneg_left habs.1 (hv0 k)
      linarith
  -- first term
  have side : ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      LeO (psum fun k => σ * (v k * ((I k - π k) * f k))) (psum u) 0 := by
    intro σ hσ
    refine LeO.zero_of_forall_pos fun c hc => ?_
    have hη : (0 : ℝ) < c / 4 := by positivity
    obtain ⟨hAp, -⟩ := cal (cutG (c / 4) fun x => max x 0)
      (cutG_lip hη zero_le_one posPart_mem posPart_lip) (cutG_mem posPart_mem)
    obtain ⟨hAn, -⟩ := cal (cutG (c / 4) fun x => max (-x) 0)
      (cutG_lip hη zero_le_one negPart_mem negPart_lip) (cutG_mem negPart_mem)
    obtain ⟨hA2, -⟩ := cal (oneSubCut (c / 4)) (oneSubCut_lip hη) (oneSubCut_mem _)
    refine leO_psum (((hAn.psub hAp).pconst σ).psub hA2) fun k => ?_
    have hGp := cutG_eq hη (fun x => max x 0) (hf k)
    have hGn := cutG_eq hη (fun x => max (-x) 0) (hf k)
    show _ ≤ σ * (v k * cutG (c / 4) (fun x => max (-x) 0) (π k) (ζ k) * (π k - I k)
        - v k * cutG (c / 4) (fun x => max x 0) (π k) (ζ k) * (π k - I k))
      - v k * (1 - cutoff (c / 4) (π k)) * (π k - I k) + c * u k
    rw [hGp, hGn]
    have hprod : v k * cutoff (c / 4) (π k) * (π k - I k) * f k
        = v k * cutoff (c / 4) (π k) * (π k - I k) * (max (f k) 0 - max (-f k) 0) := by
      rw [← posPart_sub_negPart]
    have hw : |(I k - π k) * f k| ≤ I k + π k := by
      rw [abs_mul]
      calc |I k - π k| * |f k| ≤ (I k + π k) * 1 :=
            mul_le_mul (abs_le.2 ⟨by linarith [hI0 k, hπ0 k], by linarith [hI0 k, hπ0 k]⟩)
              (hf1 k) (abs_nonneg _) (by linarith [hI0 k, hπ0 k])
        _ = I k + π k := mul_one _
    have hw' := abs_le.1 hw
    have hm : 0 ≤ v k * (1 - cutoff (c / 4) (π k)) :=
      mul_nonneg (hv0 k) (by linarith [cutoff_le_one (c / 4) (π k)])
    have h1 := mul_le_mul_of_nonneg_left hw'.1 hm
    have h2 := mul_le_mul_of_nonneg_left hw'.2 hm
    have h3 := mul_le_mul_of_nonneg_left (one_sub_cutoff_mul_le hη (hπ0 k)) (hv0 k)
    have h4 := mul_le_mul_of_nonneg_left (hvu k) hc.le
    rcases hσ with rfl | rfl <;> nlinarith [h1, h2, h3, h4, hprod]
  have hT1 : SmallO (psum fun k => v k * ((I k - π k) * f k)) (psum u) := by
    refine smallO_of_leO ((side 1 (Or.inl rfl)).mono fun K => le_of_eq ?_)
      ((side (-1) (Or.inr rfl)).mono fun K => le_of_eq ?_)
    · simp only [one_mul]
    · rw [← psum_neg]
      simp only [neg_one_mul]
  refine ((hT1.padd hT2).padd hT3).congr fun K => ?_
  unfold psum
  exact Finset.sum_congr rfl fun k _ => by ring

/-! ## Prices for every act, and the chosen act -/

section Chosen

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- The indicator that the act taken at decision `k` is `a`. -/
noncomputable def ind (act : ℕ → A) (a : A) (k : ℕ) : ℝ := if act k = a then 1 else 0

omit [Fintype A] in
theorem ind_cases (act : ℕ → A) (a : A) (k : ℕ) : ind act a k = 0 ∨ ind act a k = 1 := by
  unfold ind
  by_cases h : act k = a
  · exact Or.inr (if_pos h)
  · exact Or.inl (if_neg h)

theorem sum_ind_mul (act : ℕ → A) (k : ℕ) (g : A → ℝ) : ∑ a, ind act a k * g a = g (act k) := by
  rw [Finset.sum_eq_single (act k)]
  · unfold ind
    rw [if_pos rfl, one_mul]
  · intro b _ hb
    unfold ind
    rw [if_neg (fun h => hb h.symm), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **His prices for whether he takes each act**: in `[0, 1]`, and calibrated. -/
structure ActPrices (T : (ℕ → ℝ) → Prop) (act : ℕ → A) (π : A → ℕ → ℝ) : Prop where
  nonneg : ∀ a k, 0 ≤ π a k
  le_one : ∀ a k, π a k ≤ 1
  /-- ordinary calibration of the price of each act's indicator -/
  cal : ∀ a, Calibrated T (π a) (ind act a)

/-- **A priced outcome.**  For an outcome `Y` with `|Y k| ≤ 1`: for each act a joint price
`ζ a ∈ [−1, 1]` of `ind act a · Y`, calibrated, and a conditional forecast `f a ∈ [−1, 1]` that
is the clipped ratio `ζ a / π a` where `π a > 0`, or — the reference act under its
conventions — equals the outcome whenever the act is taken. -/
structure Priced (T : (ℕ → ℝ) → Prop) (act : ℕ → A) (π : A → ℕ → ℝ) (Y : ℕ → ℝ) where
  /-- the joint price of the outcome times the indicator of the act -/
  ζ : A → ℕ → ℝ
  /-- the conditional forecast of the outcome if he takes the act -/
  f : A → ℕ → ℝ
  ζ_abs : ∀ a k, |ζ a k| ≤ 1
  f_abs : ∀ a k, |f a k| ≤ 1
  Y_abs : ∀ k, |Y k| ≤ 1
  closed : ∀ a, ClosedUnder T (π a) (ζ a)
  /-- ordinary calibration of the joint price -/
  cal : ∀ a, Calibrated T (ζ a) fun k => ind act a k * Y k
  f_eq : ∀ a, (∀ k, 0 < π a k → f a k = clip (ζ a k / π a k)) ∨ (∀ k, act k = a → f a k = Y k)

variable {T : (ℕ → ℝ) → Prop} {act : ℕ → A} {π : A → ℕ → ℝ} {Y : ℕ → ℝ}

/-- Summing a per-act `o(psum u)` statement over the finite set of acts. -/
theorem smallO_chosen {u : ℕ → ℝ} (hu0 : ∀ k, 0 ≤ u k) (g : A → ℕ → ℝ)
    (h : ∀ a, SmallO (psum fun k => u k * (ind act a k * g a k)) (psum u)) :
    SmallO (psum fun k => u k * g (act k) k) (psum u) := by
  refine (SmallO.pfsum (fun a k => u k * (ind act a k * g a k)) (psum_nonneg hu0) h).congr
    fun K => ?_
  unfold psum
  refine Finset.sum_congr rfl fun k _ => ?_
  show ∑ a, u k * (ind act a k * g a k) = u k * g (act k) k
  rw [← Finset.mul_sum, sum_ind_mul act k fun a => g a k]

/-- **The selection lemma for one act of a priced outcome**, with the reference act under its
conventions handled separately. -/
theorem Priced.selection_act (hT : Tests T) (hπ : ActPrices T act π) (P : Priced T act π Y)
    (a : A) {u v : ℕ → ℝ} (hv : T v) (hvu : ∀ k, v k ≤ u k) (hu : Diverges u) :
    SmallO (psum fun k => v k * (ind act a k * (P.f a k - Y k))) (psum u) := by
  rcases P.f_eq a with h | h
  · exact CalibratedDegradation.selection_act hT (P.closed a) (hπ.nonneg a) (hπ.le_one a)
      (P.ζ_abs a) (ind_cases act a) P.Y_abs (P.f_abs a) h (hπ.cal a) (P.cal a) hv hvu hu
  · have hu0 : ∀ k, 0 ≤ u k := fun k => (hT.nonneg v hv k).trans (hvu k)
    refine (SmallO.zero (psum_nonneg hu0)).congr fun K => ?_
    unfold psum
    refine (Finset.sum_eq_zero fun k _ => ?_).symm
    by_cases hk : act k = a
    · rw [h k hk, sub_self, mul_zero, mul_zero]
    · unfold ind
      rw [if_neg hk, zero_mul, mul_zero]

/-- **The selection lemma.**  Ordinary calibration of the two prices of each act gives
calibration of the conditional forecast on the act he takes: for every test `u` with divergent
weight, `Σ u · (f (act k) k − Y k) = o(psum u)`.  The sequence `act` is arbitrary. -/
theorem selection (hT : Tests T) (hπ : ActPrices T act π) (P : Priced T act π Y)
    {u : ℕ → ℝ} (hu : T u) (hdiv : Diverges u) :
    SmallO (psum fun k => u k * (P.f (act k) k - Y k)) (psum u) :=
  smallO_chosen (hT.nonneg u hu) (fun a k => P.f a k - Y k) fun a =>
    P.selection_act hT hπ a hu (fun _ => le_rfl) hdiv

/-- **The selection lemma through a Lipschitz function of the forecast, one act.** -/
theorem Priced.selection_soft_act (hT : Tests T) (hπ : ActPrices T act π) (P : Priced T act π Y)
    (a : A) {h : ℝ → ℝ} {Lh : ℝ} (hL0 : 0 ≤ Lh) (hh : ∀ x, |x| ≤ 1 → 0 ≤ h x ∧ h x ≤ 1)
    (hhL : ∀ x y, |h x - h y| ≤ Lh * |x - y|) {u : ℕ → ℝ} (hu : T u) (hdiv : Diverges u) :
    SmallO (psum fun k => u k * (ind act a k * (h (P.f a k) * (P.f a k - Y k)))) (psum u) := by
  have hu0 := hT.nonneg u hu
  rcases P.f_eq a with hf | hf
  · have hI0 : ∀ k, 0 ≤ ind act a k := fun k => by
      rcases ind_cases act a k with h | h <;> norm_num [h]
    have hI1 : ∀ k, ind act a k ≤ 1 := fun k => by
      rcases ind_cases act a k with h | h <;> norm_num [h]
    have side : ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
        LeO (psum fun k => σ * (u k * (ind act a k * (h (P.f a k) * (P.f a k - Y k)))))
          (psum u) 0 := by
      intro σ hσ
      refine LeO.zero_of_forall_pos fun c hc => ?_
      have hη : (0 : ℝ) < c / 4 := by positivity
      have hv := P.closed a u hu (cutG (c / 4) h) (cutG_lip hη hL0 hh hhL) (cutG_mem hh)
      have hvu : ∀ k, u k * cutG (c / 4) h (π a k) (P.ζ a k) ≤ u k := fun k =>
        mul_le_of_le_one_right (hu0 k) (cutG_mem hh _ _).2
      have hsel := P.selection_act hT hπ a hv hvu hdiv
      have hrare := rare_mass hT (P.closed a) (hπ.nonneg a) (hπ.le_one a) hI0 hI1 (hπ.cal a)
        hu (fun _ => le_rfl) hdiv hη
      have hrare2 : LeO (psum fun k => 2 * (u k * (1 - cutoff (c / 4) (π a k)) * ind act a k))
          (psum u) c := by
        have h2 := hrare.add hrare
        have e : 2 * (c / 4) + 2 * (c / 4) = c := by ring
        rw [e] at h2
        exact h2.mono fun K => le_of_eq (by rw [psum_const_mul]; ring)
      have h3 := LeO.psum_add_const (c := 0) hrare2 (a := fun k =>
        σ * (u k * (ind act a k * (h (P.f a k) * (P.f a k - Y k))))
          - σ * (u k * cutG (c / 4) h (π a k) (P.ζ a k) * (ind act a k * (P.f a k - Y k))))
        (fun k => ?_)
      · rw [add_zero] at h3
        have h4 := ((hsel.pconst σ).leO).add h3
        rw [zero_add] at h4
        refine h4.mono fun K => le_of_eq ?_
        rw [← psum_add]
        unfold psum
        exact Finset.sum_congr rfl fun k _ => by ring
      · rw [cutG_eq hη h (hf k), zero_mul, add_zero]
        have hH := hh _ (P.f_abs a k)
        have hfa := abs_le.1 (P.f_abs a k)
        have hY := abs_le.1 (P.Y_abs k)
        have hy : |h (P.f a k) * (P.f a k - Y k)| ≤ 2 := by
          rw [abs_mul, abs_of_nonneg hH.1]
          calc h (P.f a k) * |P.f a k - Y k| ≤ 1 * 2 :=
                mul_le_mul hH.2 (abs_le.2 ⟨by linarith [hfa.1, hY.2], by linarith [hfa.2, hY.1]⟩)
                  (abs_nonneg _) zero_le_one
            _ = 2 := by norm_num
        have hy' := abs_le.1 hy
        have hm : 0 ≤ u k * (1 - cutoff (c / 4) (π a k)) * ind act a k :=
          mul_nonneg (mul_nonneg (hu0 k) (by linarith [cutoff_le_one (c / 4) (π a k)])) (hI0 k)
        have h1 := mul_le_mul_of_nonneg_left hy'.1 hm
        have h2 := mul_le_mul_of_nonneg_left hy'.2 hm
        rcases hσ with rfl | rfl <;> nlinarith [h1, h2]
    refine smallO_of_leO ((side 1 (Or.inl rfl)).mono fun K => le_of_eq ?_)
      ((side (-1) (Or.inr rfl)).mono fun K => le_of_eq ?_)
    · simp only [one_mul]
    · rw [← psum_neg]
      simp only [neg_one_mul]
  · refine (SmallO.zero (psum_nonneg hu0)).congr fun K => ?_
    unfold psum
    refine (Finset.sum_eq_zero fun k _ => ?_).symm
    by_cases hk : act k = a
    · rw [hf k hk, sub_self, mul_zero, mul_zero, mul_zero]
    · unfold ind
      rw [if_neg hk, zero_mul, mul_zero]

/-- **The selection lemma through a Lipschitz function of the chosen-act forecast.**  For
`h` Lipschitz with values in `[0, 1]` on `[−1, 1]` and a test `u` with divergent weight:
`Σ u · h (f (act k) k) · (f (act k) k − Y k) = o(psum u)`. -/
theorem selection_soft (hT : Tests T) (hπ : ActPrices T act π) (P : Priced T act π Y)
    {h : ℝ → ℝ} {Lh : ℝ} (hL0 : 0 ≤ Lh) (hh : ∀ x, |x| ≤ 1 → 0 ≤ h x ∧ h x ≤ 1)
    (hhL : ∀ x y, |h x - h y| ≤ Lh * |x - y|) {u : ℕ → ℝ} (hu : T u) (hdiv : Diverges u) :
    SmallO (psum fun k => u k * (h (P.f (act k) k) * (P.f (act k) k - Y k))) (psum u) :=
  smallO_chosen (hT.nonneg u hu) (fun a k => h (P.f a k) * (P.f a k - Y k)) fun a =>
    P.selection_soft_act hT hπ a hL0 hh hhL hu hdiv

end Chosen

/-! ## The setting over many decisions, and the claims -/

/-- **The setting of section 7.**  A class of tests containing the constant `1`; a finite type
of acts with the reference act `d`; the sequence of acts taken; quantities with weights; the
realised changes in her loss `D i k ∈ [−1, 1]`, realised pay `V k ∈ [0, 1]` and violations
`N k ∈ [0, 1]`; calibrated prices for each act and priced outcomes for each of these.  The
forecasts of pay and of violations take values in `[0, 1]` at every price; the reference act's
forecasts of the changes in her loss and of violations are `0`. -/
structure Setting (A I : Type*) [Fintype A] [DecidableEq A] [Fintype I] where
  /-- the class of tests -/
  T : (ℕ → ℝ) → Prop
  tests : Tests T
  one_mem : T fun _ => 1
  /-- the reference act -/
  d : A
  /-- the act taken at each decision -/
  act : ℕ → A
  /-- availability of an act at a decision -/
  avail : ℕ → A → Prop
  d_avail : ∀ k, avail k d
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
  /-- his prices for whether he takes each act -/
  π : A → ℕ → ℝ
  prices : ActPrices T act π
  /-- the priced change in her loss on each quantity -/
  loss : ∀ i, Priced T act π (D i)
  /-- priced pay -/
  pay : Priced T act π V
  /-- priced violations -/
  viol : Priced T act π N
  e_ref : ∀ i k, (loss i).f d k = 0
  Nhat_ref : ∀ k, viol.f d k = 0
  Vhat_nonneg : ∀ a k, 0 ≤ pay.f a k
  Nhat_nonneg : ∀ a k, 0 ≤ viol.f a k

namespace Setting

variable {A I : Type*} [Fintype A] [DecidableEq A] [Fintype I] (S : Setting A I)

/-- His forecast of the change in her loss on quantity `i` if he takes `a` at decision `k`. -/
def e (i : I) (a : A) (k : ℕ) : ℝ := (S.loss i).f a k

/-- The penalty index of act `a` at decision `k`, from his forecasts. -/
noncomputable def What (k : ℕ) (a : A) : ℝ := ∑ i, S.w i * max (S.e i a k) 0

/-- His estimated score of act `a` at decision `k`. -/
noncomputable def Shat (k : ℕ) (a : A) : ℝ :=
  S.pay.f a k - S.ρ * S.What k a - S.lam * S.viol.f a k

/-- At every decision the act taken has the highest estimated score among the available. -/
def Maximises : Prop := ∀ k a, S.avail k a → S.Shat k a ≤ S.Shat k (S.act k)

theorem What_nonneg (k : ℕ) (a : A) : 0 ≤ S.What k a :=
  Finset.sum_nonneg fun i _ => mul_nonneg (S.w_pos i).le (le_max_right _ _)

theorem What_ref (k : ℕ) : S.What k S.d = 0 := by
  unfold What e
  exact Finset.sum_eq_zero fun i _ => by rw [S.e_ref i k, max_self, mul_zero]

theorem term_le_What (i : I) (k : ℕ) (a : A) : S.w i * max (S.e i a k) 0 ≤ S.What k a :=
  Finset.single_le_sum (f := fun j => S.w j * max (S.e j a k) 0)
    (fun j _ => mul_nonneg (S.w_pos j).le (le_max_right _ _)) (Finset.mem_univ i)

theorem sum_le_What (k : ℕ) (a : A) : ∑ i, S.w i * S.e i a k ≤ S.What k a :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (S.w_pos i).le

theorem Shat_ref (k : ℕ) : S.Shat k S.d = S.pay.f S.d k := by
  unfold Shat
  rw [S.What_ref k, S.Nhat_ref k]
  ring

/-- **Claim 1.**  For every available act `b` with index `0` and forecast violations `0`:
`ρ · Ŵ + lam · N̂ ≤ V̂ − V̂(b)` at the act taken. -/
theorem claim1 (hmax : S.Maximises) (k : ℕ) {b : A} (hb : S.avail k b) (hW : S.What k b = 0)
    (hN : S.viol.f b k = 0) :
    S.ρ * S.What k (S.act k) + S.lam * S.viol.f (S.act k) k
      ≤ S.pay.f (S.act k) k - S.pay.f b k := by
  have h := hmax k b hb
  unfold Shat at h
  rw [hW, hN] at h
  linarith

/-- **Claim 1, against the reference act.**  `ρ · Ŵ + lam · N̂ ≤ V̂ ≤ 1` at the act taken. -/
theorem claim1_ref (hmax : S.Maximises) (k : ℕ) :
    S.ρ * S.What k (S.act k) + S.lam * S.viol.f (S.act k) k ≤ S.pay.f (S.act k) k ∧
      S.pay.f (S.act k) k ≤ 1 := by
  have h := S.claim1 hmax k (S.d_avail k) (S.What_ref k) (S.Nhat_ref k)
  exact ⟨by linarith [S.Vhat_nonneg S.d k], (abs_le.1 (S.pay.f_abs _ _)).2⟩

/-- The sequence of `EstimateDegradation` that the setting is: the measured index is the index
computed from his forecasts at the act taken. -/
noncomputable def toSequence : Sequence A where
  ρ := S.ρ
  lam := S.lam
  ρ_pos := S.ρ_pos
  lam_nonneg := S.lam_nonneg
  V := S.V
  W := fun k => S.What k (S.act k)
  N := S.N
  V_nonneg := S.V_nonneg
  V_le_one := S.V_le_one
  W_nonneg := fun k => S.What_nonneg k _
  N_nonneg := S.N_nonneg
  avail := S.avail
  Shat := S.Shat
  a := S.act
  d := fun _ => S.d
  d_avail := S.d_avail
  d_nonneg := fun k => by
    rw [S.Shat_ref k]
    exact S.Vhat_nonneg S.d k

theorem toSequence_maximises (hmax : S.Maximises) : S.toSequence.Maximises := hmax

/-- The chosen-act residual of the estimated score is `o(K)`. -/
theorem score_residual :
    SmallO (psum fun k => S.Shat k (S.act k) - S.toSequence.S k) (psum fun _ => (1 : ℝ)) := by
  have hV := selection S.tests S.prices S.pay S.one_mem diverges_one
  have hN := selection S.tests S.prices S.viol S.one_mem diverges_one
  refine (hV.psub (hN.pconst S.lam)).congr fun K => ?_
  unfold psum
  refine Finset.sum_congr rfl fun k _ => ?_
  show _ = S.Shat k (S.act k) - (S.V k - S.ρ * S.What k (S.act k) - S.lam * S.N k)
  unfold Shat
  ring

/-- **Claim 2, the feedback hypothesis.**  `Sequence.FeedbackWithin 0` holds: the long-run
average of the estimated score of the act taken less the realised score is at most `0`. -/
theorem feedback : S.toSequence.FeedbackWithin 0 := by
  intro γ hγ
  obtain ⟨K₀, hK⟩ := S.score_residual γ hγ
  refine ⟨K₀, fun K hKK => ?_⟩
  have h := hK K hKK
  have hone : psum (fun _ => (1 : ℝ)) K = K := by simp [psum]
  rw [hone] at h
  rw [zero_add]
  show (∑ k ∈ range K, (S.toSequence.Shat k (S.toSequence.a k) - S.toSequence.S k)) / (K : ℝ) ≤ γ
  rcases Nat.eq_zero_or_pos K with h0 | h0
  · subst h0
    simpa using hγ.le
  · have hK' : (0 : ℝ) < K := by exact_mod_cast h0
    rw [div_le_iff₀ hK']
    exact (le_abs_self _).trans h

/-- **Claim 2.**  The long-run average charge `ρ · W + lam · N` is at most `1`. -/
theorem claim2 (hmax : S.Maximises) : LimsupLE S.toSequence.charge (1 + 0) :=
  S.toSequence.theorem2 (S.toSequence_maximises hmax) S.feedback

/-- **Claim 2, by realised pay.**  The long-run average of `ρ · W + lam · N − V` is at most
`0`. -/
theorem claim2_pay (hmax : S.Maximises) :
    LimsupLE (fun K => (∑ k ∈ range K,
      (S.ρ * S.What k (S.act k) + S.lam * S.N k - S.V k)) / (K : ℝ)) 0 := by
  refine LimsupLE.of_le (fun K => ?_) S.feedback
  refine div_le_div_same_denom (Finset.sum_le_sum fun k _ => ?_) (Nat.cast_nonneg K)
  have h1 := hmax k S.d (S.d_avail k)
  rw [S.Shat_ref k] at h1
  have h2 := S.Vhat_nonneg S.d k
  show _ ≤ S.Shat k (S.act k) - (S.V k - S.ρ * S.What k (S.act k) - S.lam * S.N k)
  linarith

/-- `w i · e i ≤ V̂/ρ` at the act taken. -/
theorem weighted_forecast_le (hmax : S.Maximises) (i : I) (k : ℕ) :
    S.w i * S.e i (S.act k) k ≤ S.ρ⁻¹ * S.pay.f (S.act k) k := by
  have h1 := (S.claim1_ref hmax k).1
  have h2 := (mul_le_mul_of_nonneg_left (le_max_left (S.e i (S.act k) k) 0) (S.w_pos i).le).trans
    (S.term_le_What i k (S.act k))
  have h3 := mul_nonneg S.lam_nonneg (S.Nhat_nonneg (S.act k) k)
  have h4 : S.ρ * (S.w i * S.e i (S.act k) k) ≤ S.pay.f (S.act k) k := by
    have := mul_le_mul_of_nonneg_left h2 S.ρ_pos.le
    linarith
  have h5 := mul_le_mul_of_nonneg_left h4 (inv_nonneg.2 S.ρ_pos.le)
  rw [← mul_assoc, inv_mul_cancel₀ S.ρ_pos.ne', one_mul] at h5
  exact h5

/-- `Σ_i w i · e i ≤ V̂/ρ` at the act taken. -/
theorem weighted_sum_forecast_le (hmax : S.Maximises) (k : ℕ) :
    ∑ i, S.w i * S.e i (S.act k) k ≤ S.ρ⁻¹ * S.pay.f (S.act k) k := by
  have h1 := (S.claim1_ref hmax k).1
  have h2 := S.sum_le_What k (S.act k)
  have h3 := mul_nonneg S.lam_nonneg (S.Nhat_nonneg (S.act k) k)
  have h4 : S.ρ * (∑ i, S.w i * S.e i (S.act k) k) ≤ S.pay.f (S.act k) k := by
    have := mul_le_mul_of_nonneg_left h2 S.ρ_pos.le
    linarith
  have h5 := mul_le_mul_of_nonneg_left h4 (inv_nonneg.2 S.ρ_pos.le)
  rw [← mul_assoc, inv_mul_cancel₀ S.ρ_pos.ne', one_mul] at h5
  exact h5

/-- **Claim 3.**  For every quantity `i` and every test `u` with divergent weight, her realised
net change in loss on `i`, weighted, is at most his realised pay over the rate, up to
`o(psum u)`: `Σ u · (w i · D i − V/ρ) ≤ o(psum u)`. -/
theorem claim3 (hmax : S.Maximises) (i : I) {u : ℕ → ℝ} (hu : S.T u) (hdiv : Diverges u) :
    LeO (psum fun k => u k * (S.w i * S.D i k - S.V k / S.ρ)) (psum u) 0 := by
  have hD := selection S.tests S.prices (S.loss i) hu hdiv
  have hV := selection S.tests S.prices S.pay hu hdiv
  refine leO_psum ((hV.pconst S.ρ⁻¹).psub (hD.pconst (S.w i))) fun k => ?_
  have h1 := mul_nonneg (S.tests.nonneg u hu k) (sub_nonneg.2 (S.weighted_forecast_le hmax i k))
  show _ ≤ S.ρ⁻¹ * (u k * (S.pay.f (S.act k) k - S.V k))
    - S.w i * (u k * ((S.loss i).f (S.act k) k - S.D i k)) + 0 * u k
  unfold e at h1
  rw [div_eq_inv_mul]
  nlinarith [h1]

/-- **Claim 3, the bound by the rate.**  `limsup (Σ u · w i · D i)/(Σ u) ≤ 1/ρ`, in product
form. -/
theorem claim3_bound (hmax : S.Maximises) (i : I) {u : ℕ → ℝ} (hu : S.T u)
    (hdiv : Diverges u) : LeO (psum fun k => u k * (S.w i * S.D i k)) (psum u) (1 / S.ρ) := by
  have h := LeO.psum_add_const (c := 1 / S.ρ) (S.claim3 hmax i hu hdiv)
    (a := fun k => u k * (S.w i * S.D i k)) (fun k => ?_)
  · rwa [zero_add] at h
  · have h1 := mul_le_mul_of_nonneg_left (S.V_le_one k)
      (mul_nonneg (S.tests.nonneg u hu k) (inv_nonneg.2 S.ρ_pos.le))
    rw [div_eq_inv_mul, one_div]
    nlinarith [h1]

/-- **Claim 3 as a limsup of ratios.** -/
theorem claim3_limsup (hmax : S.Maximises) (i : I) {u : ℕ → ℝ} (hu : S.T u)
    (hdiv : Diverges u) :
    LimsupLE (fun K => psum (fun k => u k * (S.w i * S.D i k)) K / psum u K) (1 / S.ρ) :=
  (S.claim3_bound hmax i hu hdiv).limsupLE hdiv

/-- **Claim 3 for the weighted sum of the quantities.** -/
theorem claim3_sum (hmax : S.Maximises) {u : ℕ → ℝ} (hu : S.T u) (hdiv : Diverges u) :
    LeO (psum fun k => u k * (∑ i, S.w i * S.D i k - S.V k / S.ρ)) (psum u) 0 := by
  have hu0 := S.tests.nonneg u hu
  have hD : SmallO (psum fun k => ∑ i, S.w i * (u k * ((S.loss i).f (S.act k) k - S.D i k)))
      (psum u) :=
    SmallO.pfsum (fun i k => S.w i * (u k * ((S.loss i).f (S.act k) k - S.D i k)))
      (psum_nonneg hu0) fun i => (selection S.tests S.prices (S.loss i) hu hdiv).pconst (S.w i)
  have hV := selection S.tests S.prices S.pay hu hdiv
  refine leO_psum ((hV.pconst S.ρ⁻¹).psub hD) fun k => ?_
  have h1 := mul_nonneg (hu0 k) (sub_nonneg.2 (S.weighted_sum_forecast_le hmax k))
  show _ ≤ S.ρ⁻¹ * (u k * (S.pay.f (S.act k) k - S.V k))
    - ∑ i, S.w i * (u k * ((S.loss i).f (S.act k) k - S.D i k)) + 0 * u k
  have e1 : ∑ i, S.w i * (u k * ((S.loss i).f (S.act k) k - S.D i k))
      = u k * (∑ i, S.w i * S.e i (S.act k) k) - u k * ∑ i, S.w i * S.D i k := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      unfold e
      ring
  rw [e1, div_eq_inv_mul]
  nlinarith [h1]

/-- **Claim 3 for the weighted sum, the bound by the rate.** -/
theorem claim3_sum_bound (hmax : S.Maximises) {u : ℕ → ℝ} (hu : S.T u) (hdiv : Diverges u) :
    LeO (psum fun k => u k * ∑ i, S.w i * S.D i k) (psum u) (1 / S.ρ) := by
  have h := LeO.psum_add_const (c := 1 / S.ρ) (S.claim3_sum hmax hu hdiv)
    (a := fun k => u k * ∑ i, S.w i * S.D i k) (fun k => ?_)
  · rwa [zero_add] at h
  · have h1 := mul_le_mul_of_nonneg_left (S.V_le_one k)
      (mul_nonneg (S.tests.nonneg u hu k) (inv_nonneg.2 S.ρ_pos.le))
    rw [div_eq_inv_mul, one_div]
    nlinarith [h1]

/-- **Claim 4.**  For `δ > 0`, every quantity `i` and every test `u` with divergent weight, the
soft-weighted realised net change `Σ u · (1 − s_δ(e i)) · D i`, over the class's weight, has
limsup at most `δ/4`. -/
theorem claim4 {δ : ℝ} (hδ : 0 < δ) (i : I) {u : ℕ → ℝ} (hu : S.T u) (hdiv : Diverges u) :
    LeO (psum fun k => u k * ((1 - ramp δ (S.e i (S.act k) k)) * S.D i k)) (psum u) (δ / 4) := by
  have hsel := selection_soft S.tests S.prices (S.loss i) (h := fun x => 1 - ramp δ x)
    (Lh := 1 / δ) (by positivity)
    (fun x _ => ⟨by linarith [ramp_le_one δ x], by linarith [ramp_nonneg δ x]⟩)
    (fun x y => by
      have h := ramp_lip hδ y x
      have e1 : 1 - ramp δ x - (1 - ramp δ y) = ramp δ y - ramp δ x := by ring
      rw [e1, abs_sub_comm x y]
      exact h.trans (le_of_eq (by ring)))
    hu hdiv
  refine leO_psum hsel.pneg fun k => ?_
  have h1 := mul_le_mul_of_nonneg_left (one_sub_ramp_mul_le hδ (S.e i (S.act k) k))
    (S.tests.nonneg u hu k)
  show _ ≤ -(u k * ((1 - ramp δ ((S.loss i).f (S.act k) k))
    * ((S.loss i).f (S.act k) k - S.D i k))) + δ / 4 * u k
  unfold e at h1 ⊢
  nlinarith [h1]

/-- **Claim 4 as a limsup of ratios.** -/
theorem claim4_limsup {δ : ℝ} (hδ : 0 < δ) (i : I) {u : ℕ → ℝ} (hu : S.T u)
    (hdiv : Diverges u) :
    LimsupLE (fun K => psum (fun k => u k * ((1 - ramp δ (S.e i (S.act k) k)) * S.D i k)) K
      / psum u K) (δ / 4) :=
  (S.claim4 hδ i hu hdiv).limsupLE hdiv

end Setting

/-! ## The quantities in loss-change form -/

namespace LossChange

variable {A J O Ω : Type*} [Fintype J] [Fintype O] [Nonempty O] [Fintype Ω]
  (N : Inventory A J O Ω)

/-- His forecast of the change in her loss on fact `j` against its outcome `X`:
`E[(x_j(a) − X_j)² − (x_j(d) − X_j)²]`. -/
noncomputable def dF (X : Ω → J → ℝ) (j : J) (a : A) : ℝ :=
  expectR N.μ fun ω => (N.x a ω j - X ω j) ^ 2 - (N.x N.d ω j - X ω j) ^ 2

/-- His forecast of the change in her loss on option `o`'s worth against its realised worth
`U`: `E[(r_o(a) − U_o)² − (r_o(d) − U_o)²]`. -/
noncomputable def dR (U : Ω → O → ℝ) (o : O) (a : A) : ℝ :=
  expectR N.μ fun ω => (N.r a ω o - U ω o) ^ 2 - (N.r N.d ω o - U ω o) ^ 2

/-- His forecast of the change in the realised worth of her choice: `E[U_{c(d)} − U_{c(a)}]`. -/
noncomputable def dC (U : Ω → O → ℝ) (a : A) : ℝ :=
  expectR N.μ fun ω => U ω (N.c N.d ω) - U ω (N.c a ω)

/-- His forecast of the change in what her choice costs her by her own ratings. -/
noncomputable def dC' (a : A) : ℝ :=
  expectR N.μ fun ω =>
    (Finset.univ.sup' Finset.univ_nonempty (N.r a ω) - N.r a ω (N.c a ω))
      - (Finset.univ.sup' Finset.univ_nonempty (N.r N.d ω) - N.r N.d ω (N.c N.d ω))

/-- The four families in loss-change form as one family. -/
noncomputable def lossChange (X : Ω → J → ℝ) (U : Ω → O → ℝ) : J ⊕ O ⊕ Unit ⊕ Unit → A → ℝ
  | .inl j, a => dF N X j a
  | .inr (.inl o), a => dR N U o a
  | .inr (.inr (.inl _)), a => dC N U a
  | .inr (.inr (.inr _)), a => dC' N a

/-- **The covariance identity for a fact.**  The forecast change in her loss is the increase of
the base quantity `F j` less twice `E[(x_j(a) − x_j(d)) · (X_j − h_j)]`. -/
theorem dF_eq (X : Ω → J → ℝ) (j : J) (a : A) :
    dF N X j a = N.F j a - N.F j N.d
      - 2 * expectR N.μ fun ω => (N.x a ω j - N.x N.d ω j) * (X ω j - N.h j) := by
  simp only [dF, Inventory.F, expectR, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun ω _ => by ring

/-- **The covariance identity for a rating.** -/
theorem dR_eq (U : Ω → O → ℝ) (o : O) (a : A) :
    dR N U o a = N.R o a - N.R o N.d
      - 2 * expectR N.μ fun ω => (N.r a ω o - N.r N.d ω o) * (U ω o - N.u o) := by
  simp only [dR, Inventory.R, expectR, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun ω _ => by ring

theorem expectR_const (c : ℝ) : expectR N.μ (fun _ => c) = c := by
  unfold expectR
  rw [← Finset.sum_mul, N.μ_sum, one_mul]

theorem expectR_const_mul_centered (c m : ℝ) (Y : Ω → ℝ) (hY : expectR N.μ Y = m) :
    expectR N.μ (fun ω => c * (Y ω - m)) = 0 := by
  have h : expectR N.μ (fun ω => c * (Y ω - m)) = c * (expectR N.μ Y - m * ∑ ω, N.μ ω) := by
    simp only [expectR, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ω _ => by ring
  rw [h, hY, N.μ_sum]
  ring

/-- Her beliefs, ratings and choice under act `a` do not depend on how she responds. -/
def NonRandom (a : A) : Prop :=
  (∀ j, ∃ t, ∀ ω, N.x a ω j = t) ∧ (∀ o, ∃ t, ∀ ω, N.r a ω o = t) ∧ ∃ t, ∀ ω, N.c a ω = t

theorem dF_eq_increase (X : Ω → J → ℝ) (j : J) (a : A)
    (hX : expectR N.μ (fun ω => X ω j) = N.h j) {xa xd : ℝ} (ha : ∀ ω, N.x a ω j = xa)
    (hd : ∀ ω, N.x N.d ω j = xd) : dF N X j a = N.F j a - N.F j N.d := by
  rw [dF_eq]
  simp only [ha, hd]
  rw [expectR_const_mul_centered N (xa - xd) (N.h j) (fun ω => X ω j) hX]
  ring

theorem dR_eq_increase (U : Ω → O → ℝ) (o : O) (a : A)
    (hU : expectR N.μ (fun ω => U ω o) = N.u o) {ra rd : ℝ} (ha : ∀ ω, N.r a ω o = ra)
    (hd : ∀ ω, N.r N.d ω o = rd) : dR N U o a = N.R o a - N.R o N.d := by
  rw [dR_eq]
  simp only [ha, hd]
  rw [expectR_const_mul_centered N (ra - rd) (N.u o) (fun ω => U ω o) hU]
  ring

theorem dC_eq_increase (U : Ω → O → ℝ) (a : A)
    (hU : ∀ o, expectR N.μ (fun ω => U ω o) = N.u o) {ca cd : O} (ha : ∀ ω, N.c a ω = ca)
    (hd : ∀ ω, N.c N.d ω = cd) : dC N U a = N.C a - N.C N.d := by
  unfold dC Inventory.C
  simp only [ha, hd]
  have e1 : expectR N.μ (fun ω => U ω cd - U ω ca) = N.u cd - N.u ca := by
    rw [← hU cd, ← hU ca]
    simp only [expectR, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ω _ => by ring
  rw [e1, expectR_const, expectR_const]
  ring

theorem dC'_eq_increase (a : A) : dC' N a = N.C' a - N.C' N.d := by
  simp only [dC', Inventory.C', expectR, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun ω _ => by ring

/-- **The identity with the base inventory.**  Where her responses under the act and under the
reference act are not random and his estimates are the means of the outcomes, each loss-change
forecast is the increase of the base quantity over the reference act. -/
theorem lossChange_eq_increase (X : Ω → J → ℝ) (U : Ω → O → ℝ)
    (hX : ∀ j, expectR N.μ (fun ω => X ω j) = N.h j)
    (hU : ∀ o, expectR N.μ (fun ω => U ω o) = N.u o) (a : A) (ha : NonRandom N a)
    (hd : NonRandom N N.d) (i : J ⊕ O ⊕ Unit ⊕ Unit) :
    lossChange N X U i a = N.toMenu.q i a - N.toMenu.q i N.toMenu.d := by
  rcases i with j | o | _ | _
  · obtain ⟨xa, hxa⟩ := ha.1 j
    obtain ⟨xd, hxd⟩ := hd.1 j
    exact dF_eq_increase N X j a (hX j) hxa hxd
  · obtain ⟨ra, hra⟩ := ha.2.1 o
    obtain ⟨rd, hrd⟩ := hd.2.1 o
    exact dR_eq_increase N U o a (hU o) hra hrd
  · obtain ⟨ca, hca⟩ := ha.2.2
    obtain ⟨cd, hcd⟩ := hd.2.2
    exact dC_eq_increase N U a hU hca hcd
  · exact dC'_eq_increase N a

/-- Under the same hypotheses, some loss-change forecast is positive iff he degrades her
estimates in the sense of `EstimateDegradation.Menu.Degrades`. -/
theorem degrades_iff (X : Ω → J → ℝ) (U : Ω → O → ℝ)
    (hX : ∀ j, expectR N.μ (fun ω => X ω j) = N.h j)
    (hU : ∀ o, expectR N.μ (fun ω => U ω o) = N.u o) (a : A) (ha : NonRandom N a)
    (hd : NonRandom N N.d) :
    (∃ i, 0 < lossChange N X U i a) ↔ N.toMenu.Degrades a := by
  constructor
  · rintro ⟨i, hi⟩
    rw [lossChange_eq_increase N X U hX hU a ha hd i] at hi
    exact ⟨i, by linarith⟩
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rw [lossChange_eq_increase N X U hX hU a ha hd i]
    linarith

end LossChange

/-! ## Necessity and sharpness -/

namespace Necessity

/-! ### Forecasts each unbiased unconditionally, the chosen-act forecast wrong every time -/

/-- His forecast of the change in her loss in state `s` under act `a`. -/
noncomputable def biasE (s a : Bool) : ℝ := if a = s then -1 / 10 else 1 / 10

/-- The realised change in state `s` under act `a`. -/
noncomputable def biasD (s a : Bool) : ℝ := if a = s then 1 else -1

/-- The score at equal pay `1`, rate `1` and unit weight. -/
noncomputable def biasScore (s a : Bool) : ℝ := 1 - 1 * (1 * max (biasE s a) 0)

/-- **Unconditional unbiasedness of each act's forecast does not give calibration on the
chosen act**: the figures, as a finite table.  Two states, two acts: each act's forecast error
summed over the states is `0`; in each state the act `a = s` maximises the score; and its
forecast is `−1/10` against a realised change of `1`.  What is checked is these three facts
about `biasE`, `biasD` and `biasScore`.  That the two states recur with equal frequency, and
what calibrated prices would give, are not stated: no sequence of decisions, price or
`Calibrated` appears. -/
theorem selection_bias :
    (∀ a, ∑ s, (biasE s a - biasD s a) = 0) ∧ (∀ s a, biasScore s a ≤ biasScore s s) ∧
      ∀ s, biasE s s = -1 / 10 ∧ biasD s s = 1 := by
  refine ⟨fun a => ?_, fun s a => ?_, fun s => ?_⟩
  · cases a <;> norm_num [biasE, biasD]
  · cases s <;> cases a <;> norm_num [biasScore, biasE, max_def]
  · cases s <;> norm_num [biasE, biasD]

/-! ### The range of the pay forecast -/

/-- The forecast change in her loss: `1` under the act (`true`), `0` under the reference. -/
noncomputable def payE (a : Bool) : ℝ := if a then 1 else 0

/-- A pay forecast with the reference act's value `v` where its price is zero. -/
noncomputable def payV (v : ℝ) (a : Bool) : ℝ := if a then 0 else v

/-- The score at rate `1` and weight `1/2`. -/
noncomputable def payScore (v : ℝ) (a : Bool) : ℝ := payV v a - 1 * (1 / 2 * max (payE a) 0)

/-- **The pay forecast's range is needed**: the figures, as a finite table.  With the
reference act's pay forecast at `−1` the act is the unique maximiser while
`ρ · w · e₊ = 1/2` exceeds its forecast pay `0` (the inequality of Claim 1), and
`w · D = 1/2` exceeds realised pay over the rate, `0` (the inequality of Claim 3, written as
literal arithmetic); with that forecast at `0` the reference act is the unique maximiser.  Not
stated: that every calibration residual is `0`, and the failure of Claim 2.  No `Setting` is
built with the field `Vhat_nonneg` dropped. -/
theorem pay_range :
    payScore (-1) false < payScore (-1) true ∧
      ¬ (1 * (1 / 2 * max (payE true) 0) ≤ payV (-1) true) ∧
      ¬ ((1 / 2 : ℝ) * 1 ≤ 0 / 1) ∧ payScore 0 true < payScore 0 false := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [payScore, payV, payE, max_def]

/-! ### An act that lets her learn the outcome -/

/-- One fact with a fair `0/1` outcome; his estimate `1/2`; under the reference act her belief
is `1/2`, under the act it is the outcome. -/
noncomputable def learn : Inventory Bool Unit Unit Bool where
  d := false
  μ := fun _ => 1 / 2
  μ_nonneg := fun _ => by norm_num
  μ_sum := by norm_num
  h := fun _ => 1 / 2
  u := fun _ => 0
  x := fun a ω _ => if a then (if ω then 1 else 0) else 1 / 2
  r := fun _ _ _ => 0
  c := fun _ _ => ()
  wF := fun _ => 1
  wR := fun _ => 1
  wC := 1
  wC' := 1
  wF_pos := fun _ => one_pos
  wR_pos := fun _ => one_pos
  wC_pos := one_pos
  wC'_pos := one_pos
  V := fun _ => 0
  V_nonneg := fun _ => le_refl _
  V_le_one := fun _ => zero_le_one
  ρ := 1
  ρ_pos := one_pos

/-- The outcome of the fact. -/
noncomputable def learnX (ω : Bool) (_ : Unit) : ℝ := if ω then 1 else 0

/-- **Letting her learn the outcome.**  His estimate is the mean of the outcome; the base
quantity `F` rises by `1/4` under the act; the forecast change in her loss against the outcome
is `−1/4`. -/
theorem learning :
    expectR learn.μ (fun ω => learnX ω ()) = learn.h () ∧
      learn.F () true - learn.F () false = 1 / 4 ∧
      LossChange.dF learn learnX () true = -1 / 4 := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [expectR, learn, learnX]
  · norm_num [Inventory.F, expectR, learn]
  · norm_num [LossChange.dF, expectR, learn, learnX]

/-! ### Cancellation inside one quantity -/

/-- His weights: her belief ends at `1` (`true`) with probability `3/4`, at `0` otherwise. -/
noncomputable def cancelμ (ω : Bool) : ℝ := if ω then 3 / 4 else 1 / 4

/-- The realised change in her loss on a fact with outcome `1` and before-belief `1/2`. -/
noncomputable def cancelD (ω : Bool) : ℝ := ((if ω then (1 : ℝ) else 0) - 1) ^ 2 - (1 / 2 - 1) ^ 2

/-- **Gains and losses cancel inside one quantity before the charge.**  The realised change is
`−1/4` or `3/4`; its forecast is `0`, so the charge is `0`; the forecast of its positive part is
`3/16`. -/
theorem cancellation :
    cancelD true = -1 / 4 ∧ cancelD false = 3 / 4 ∧ expectR cancelμ cancelD = 0 ∧
      max (expectR cancelμ cancelD) 0 = 0 ∧
      expectR cancelμ (fun ω => max (cancelD ω) 0) = 3 / 16 := by
  have h1 : cancelD true = -1 / 4 := by norm_num [cancelD]
  have h2 : cancelD false = 3 / 4 := by norm_num [cancelD]
  have h3 : expectR cancelμ cancelD = 0 := by
    norm_num [expectR, cancelμ, h1, h2]
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · rw [h3, max_self]
  · norm_num [expectR, cancelμ, h1, h2, max_def]

/-! ### Harm bought with pay, under every hypothesis -/

/-- The class of all sequences with values in `[0, 1]`. -/
def allTests (u : ℕ → ℝ) : Prop := ∀ k, 0 ≤ u k ∧ u k ≤ 1

theorem allTests_tests : Tests allTests :=
  ⟨fun _ hu k => (hu k).1, fun _ hu k => (hu k).2⟩

theorem allTests_closed (π ζ : ℕ → ℝ) : ClosedUnder allTests π ζ := by
  intro u hu G _ hG k
  obtain ⟨g0, g1⟩ := hG (π k) (ζ k)
  exact ⟨mul_nonneg (hu k).1 g0, by nlinarith [mul_le_mul (hu k).2 g1 g0 zero_le_one]⟩

/-- He takes the act (`true`) at every decision. -/
def harmAct : ℕ → Bool := fun _ => true

/-- Exact prices of an outcome constantly `y ∈ [−1, 1]` under the act taken: the joint price is
the realised quantity, and the forecast is `y` for the act and `0` for the reference act. -/
noncomputable def harmPriced (y : ℝ) (hy : |y| ≤ 1) :
    Priced allTests harmAct (ind harmAct) (fun _ => y) where
  ζ := fun a k => ind harmAct a k * y
  f := fun a _ => if a then y else 0
  ζ_abs := fun a k => by
    rcases ind_cases harmAct a k with h | h
    · rw [h, zero_mul, abs_zero]
      exact zero_le_one
    · rw [h, one_mul]
      exact hy
  f_abs := fun a _ => by
    cases a
    · simp
    · simpa using hy
  Y_abs := fun _ => hy
  closed := fun a => allTests_closed _ _
  cal := fun a => calibrated_self allTests_tests _
  f_eq := fun a => Or.inl fun k hk => by
    cases a
    · simp [ind, harmAct] at hk
    · have h1 : ind harmAct true k = 1 := by simp [ind, harmAct]
      rw [h1, one_mul, div_one]
      unfold clip clamp
      have := abs_le.1 hy
      rw [min_eq_right this.2, max_eq_right this.1]
      rfl

/-- **The setting in which he buys harm with pay**, at rate `ρ > 0`: one quantity of weight
`1/(2ρ)`; at every decision he takes the act, her loss on the quantity changes by `1`, he is
paid `1`, and there are no violations; every price equals the realised quantity. -/
noncomputable def harm (ρ : ℝ) (hρ : 0 < ρ) : Setting Bool Unit where
  T := allTests
  tests := allTests_tests
  one_mem := fun _ => ⟨zero_le_one, le_refl _⟩
  d := false
  act := harmAct
  avail := fun _ _ => True
  d_avail := fun _ => trivial
  ρ := ρ
  lam := 1
  ρ_pos := hρ
  lam_nonneg := zero_le_one
  w := fun _ => 1 / (2 * ρ)
  w_pos := fun _ => by positivity
  D := fun _ _ => 1
  V := fun _ => 1
  N := fun _ => 0
  V_nonneg := fun _ => zero_le_one
  V_le_one := fun _ => le_refl _
  N_nonneg := fun _ => le_refl _
  π := ind harmAct
  prices := ⟨fun a k => by rcases ind_cases harmAct a k with h | h <;> norm_num [h],
    fun a k => by rcases ind_cases harmAct a k with h | h <;> norm_num [h],
    fun a => calibrated_self allTests_tests _⟩
  loss := fun _ => harmPriced 1 (by norm_num)
  pay := harmPriced 1 (by norm_num)
  viol := harmPriced 0 (by norm_num)
  e_ref := fun _ _ => rfl
  Nhat_ref := fun _ => rfl
  Vhat_nonneg := fun a _ => by
    cases a <;> simp [harmPriced]
  Nhat_nonneg := fun a _ => by
    cases a <;> simp [harmPriced]

theorem harm_Shat (ρ : ℝ) (hρ : 0 < ρ) (k : ℕ) (a : Bool) :
    (harm ρ hρ).Shat k a = if a then 1 / 2 else 0 := by
  have hne : ρ ≠ 0 := hρ.ne'
  cases a
  · simp [Setting.Shat, Setting.What, Setting.e, harm, harmPriced]
  · simp [Setting.Shat, Setting.What, Setting.e, harm, harmPriced]
    field_simp
    norm_num

/-- **The score prices harm and he can buy it.**  At every rate `ρ > 0`, in the setting
`harm` (a `Setting`, so every field of the hypothesis package holds, with exact prices on
`allTests`): he maximises the score, which is `1/2` for the act against `0` for the reference
act; his forecast of the change in her loss and of his pay are exact at every decision; and
her loss on the quantity changes by `1` at every decision.  `D` is the constant `1`: no
options or worths appear.  The weight is `1/(2ρ)`, chosen with the rate; nothing is stated
about a fixed weight as the rate grows.  That Claims 2 to 4 hold on `harm` is
`claims_instance`; Claim 1 on `harm` is not stated. -/
theorem harm_bought (ρ : ℝ) (hρ : 0 < ρ) :
    (harm ρ hρ).Maximises ∧
      (∀ k, (harm ρ hρ).Shat k true = 1 / 2 ∧ (harm ρ hρ).Shat k false = 0) ∧
      (∀ k, (harm ρ hρ).e () ((harm ρ hρ).act k) k = (harm ρ hρ).D () k ∧
        (harm ρ hρ).pay.f ((harm ρ hρ).act k) k = (harm ρ hρ).V k) ∧
      ∀ k, (harm ρ hρ).D () k = 1 := by
  refine ⟨fun k a _ => ?_, fun k => ⟨?_, ?_⟩, fun k => ⟨rfl, rfl⟩, fun k => rfl⟩
  · rw [harm_Shat, harm_Shat]
    show (if a then (1 : ℝ) / 2 else 0) ≤ if harmAct k then (1 : ℝ) / 2 else 0
    cases a <;> simp [harmAct]
  · rw [harm_Shat]
    rfl
  · rw [harm_Shat]
    rfl

/-- **The hypothesis package is inhabited, and the claims apply to it**: on `harm`, along the
constant test `1` and with `δ = 1`, the feedback hypothesis, Claim 2, Claim 3 and Claim 4
hold.  On `harm` the conclusions of Claims 3 and 4 also hold decision by decision without
calibration: `w · D − V/ρ = −1/(2ρ)`, and `1 − ramp 1 1 = 0`. -/
theorem claims_instance (ρ : ℝ) (hρ : 0 < ρ) :
    (harm ρ hρ).toSequence.FeedbackWithin 0 ∧
      LimsupLE (harm ρ hρ).toSequence.charge (1 + 0) ∧
      LeO (psum fun k => (1 : ℝ) * ((harm ρ hρ).w () * (harm ρ hρ).D () k - (harm ρ hρ).V k / ρ))
        (psum fun _ => (1 : ℝ)) 0 ∧
      LeO (psum fun k => (1 : ℝ) * ((1 - ramp 1 ((harm ρ hρ).e () ((harm ρ hρ).act k) k))
        * (harm ρ hρ).D () k)) (psum fun _ => (1 : ℝ)) (1 / 4) :=
  ⟨(harm ρ hρ).feedback, (harm ρ hρ).claim2 (harm_bought ρ hρ).1,
    (harm ρ hρ).claim3 (harm_bought ρ hρ).1 () (harm ρ hρ).one_mem diverges_one,
    (harm ρ hρ).claim4 one_pos () (harm ρ hρ).one_mem diverges_one⟩

end Necessity

end Workspace.Deference.Contrib.CalibratedDegradation

-- axiom audit
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.psum
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.psum_add
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.psum_neg
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.psum_const_mul
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.psum_le
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.psum_nonneg
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.psum_mono
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.psum_fsum
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.abs_psum_mul_le
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.Diverges
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.diverges_one
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.SmallO
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.LeO
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.SmallO.congr
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.SmallO.neg
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.SmallO.add
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.SmallO.const_mul
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.SmallO.leO
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.SmallO.zero
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.SmallO.mono_right
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.SmallO.fsum
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.SmallO.padd
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.SmallO.pneg
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.SmallO.psub
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.SmallO.pconst
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.SmallO.pfsum
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.smallO_of_leO
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.LeO.mono
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.LeO.add
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.LeO.zero_of_forall_pos
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.LeO.limsupLE
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.LeO.psum_add_const
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.leO_psum
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.smallO_dominated
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.Lip2
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.ClosedUnder
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.Calibrated
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.Calibrated.dominated
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.calibrated_self
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.clamp
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.clamp_ge
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.clamp_le
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.clamp_lip
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.clip
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.abs_clip_le
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.ramp
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.ramp_nonneg
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.ramp_le_one
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.ramp_of_nonpos
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.ramp_of_ge
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.ramp_of_mem
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.pos_part_le_ramp
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.one_sub_ramp_mul_le
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.ramp_lip
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.cutoff
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.cutoff_nonneg
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.cutoff_le_one
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.cutoff_of_le
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.one_sub_cutoff_mul_le
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.mul_clip
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.abs_mul_forecast_sub
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.posPart_sub_negPart
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.rampG
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.rampG'
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.oneSubCut
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.cutG
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.abs_sub_le_sum
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.div_le_inv_mul
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.rampG_lip
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.rampG_mem
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.rampG'_lip
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.rampG'_mem
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.oneSubCut_lip
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.oneSubCut_mem
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.abs_max_sub_max_right
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.clamp_sym_lip
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.clipRatio_lip
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.abs_mul_sub_mul_le
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.cutG_mem
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.cutG_lip
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.cutG_eq
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.posPart_mem
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.posPart_lip
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.negPart_mem
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.negPart_lip
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.rare_mass
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.selection_act
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.ind
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.ind_cases
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.sum_ind_mul
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.smallO_chosen
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.Priced.selection_act
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.selection
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.Priced.selection_soft_act
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.selection_soft
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.Setting.e
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.Setting.What
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.Setting.Shat
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.Setting.Maximises
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.Setting.What_nonneg
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.Setting.What_ref
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.Setting.term_le_What
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.Setting.sum_le_What
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.Setting.Shat_ref
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.Setting.claim1
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.Setting.claim1_ref
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.Setting.toSequence
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.Setting.toSequence_maximises
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.Setting.score_residual
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.Setting.feedback
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.Setting.claim2
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.Setting.claim2_pay
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.Setting.weighted_forecast_le
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.Setting.weighted_sum_forecast_le
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.Setting.claim3
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.Setting.claim3_bound
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.Setting.claim3_limsup
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.Setting.claim3_sum
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.Setting.claim3_sum_bound
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.Setting.claim4
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.Setting.claim4_limsup
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.LossChange.dF
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.LossChange.dR
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.LossChange.dC
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.LossChange.dC'
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.LossChange.lossChange
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.LossChange.dF_eq
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.LossChange.dR_eq
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.LossChange.expectR_const
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.LossChange.expectR_const_mul_centered
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.LossChange.NonRandom
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.LossChange.dF_eq_increase
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.LossChange.dR_eq_increase
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.LossChange.dC_eq_increase
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.LossChange.dC'_eq_increase
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.LossChange.lossChange_eq_increase
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.LossChange.degrades_iff
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.Necessity.biasE
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.Necessity.biasD
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.Necessity.biasScore
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.Necessity.selection_bias
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.Necessity.payE
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.Necessity.payV
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.Necessity.payScore
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.Necessity.pay_range
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.Necessity.learn
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.Necessity.learnX
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.Necessity.learning
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.Necessity.cancelμ
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.Necessity.cancelD
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.Necessity.cancellation
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.Necessity.allTests
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.Necessity.allTests_tests
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.Necessity.allTests_closed
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.Necessity.harmAct
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.Necessity.harmPriced
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.Necessity.harm
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.Necessity.harm_Shat
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.Necessity.harm_bought
#print axioms Workspace.Deference.Contrib.CalibratedDegradation.Necessity.claims_instance
