/-
# The principal as a market reading his published prices: P1, T2, P4

Round `prompts/2026-12-05-two-inductor-representation/`, seventh follow-up
(`PROMPT-followup-7.md` §2 B).  The statements, with what they rest on and what they do not
give, are in
`projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/TWOINDUCTOR.md`.
**Every statement of this file is category II**: `P` below is *her* market, and the hypotheses
are on her market.

**A stake on a question** (`Quest`, `Quest.sacct`, `Quest.Hyp`, `Quest.Hyp.sacctHyp`,
`Quest.Hyp.stake_sum_le`).  Binary questions `Z k` with recorded values, read on day `d k` and
settled within a lag.  An account stakes a coefficient `C k`, a feature of rank at most `d k`
with value in `[-1, 1]`, on `Z k` at the day's price.  It meets the hypotheses of an account of
`CalledOffLearner.lean` with floor zero, and if its trader does not exploit the market, `ε`
times the sum of the realised gains is at most a constant plus `4 ε²` times a mass.

**The gated traders** (`Quest.coef`, `Quest.NoExploit`).  With a published price `q k`, a
rational constant, and `s k` recording whether he published: the trader of one sign buys
`(q k − price)₊` of `Z k`, the trader of the other sells `(price − q k)₊`.

**P1** (`Quest.Hyp.gain_subLin`, `Quest.Hyp.P1`, `Quest.Hyp.brier`, `Quest.Hyp.accurate`,
`Quest.Hyp.near`, `Quest.Hyp.knows`).  If no gated trader exploits her market, the average over
the episodes at which he published of `(p − z)² − (q − z)² + (q − p)²` has `limsup ≤ 0`.  Nothing
is assumed of `q` beyond its lying in `[0, 1]` where he published.

**T2 and P4 for sequences** (`Sample.*`), and **from her market** (`Quest.Hyp.T2`,
`Quest.Hyp.P4`): her average squared error tends to `1/4` on the silent sample and to `0` on
the publication sample; between two plans, a rule maximising his estimate proposes silence
where his estimates separate them; forecasts that on average do not understate her loss under
silence on the silent sample, do not overstate it under the reference plan on the publication
sample, and are balanced, have average worsening at least `1/4`, so the charge cannot be `≤ 0`
at every silent episode from some point on; a stake of absolute value at most one has average
gain with `limsup ≤ 0` on the publication sample, and on the silent sample if the stake itself
satisfies the report-orthogonality hypothesis.

**A witness with an early wrong price** (`PWit`).

Not here: the coupled pair and its existence, the report-orthogonality hypothesis for any market,
anything with probability (`TWOINDUCTOR.md`, on paper); that any gated trader is efficiently
computable.

Names are provisional (`AGENTS.md` standard 6).
-/
import Workspace.Deference.Contrib.WeightedBet

namespace Workspace.Deference.Contrib.TwoInductor

open LogicalInduction
open Workspace.Deference.Contrib.DeconfusingCorrigibility (LimsupLE)
open Workspace.Deference.Contrib.DesignTheorem (M avg limsupLE_const_mul limsupLE_add_zero
  M_nonneg)
open Workspace.Deference.Contrib.DesignExploration
open Workspace.Deference.Contrib.CalledOffBet
open Workspace.Deference.Contrib.CalledOffLearner
open Workspace.Deference.Contrib.WeightedBet

/-! ## Arithmetic -/

/-- **The identity of P1**: her squared error, less his, plus the squared distance between the
two prices, is twice the gain of a position `q − p` bought at `p` and settled at `z`. -/
theorem sq_identity (p q z : ℝ) :
    (p - z) ^ 2 - (q - z) ^ 2 + (q - p) ^ 2 = 2 * ((q - p) * (z - p)) := by ring

theorem stake_ge {c w p : ℝ} (hc : -1 ≤ c ∧ c ≤ 1) (hw : 0 ≤ w ∧ w ≤ 1) (hp : 0 ≤ p ∧ p ≤ 1) :
    -1 ≤ c * (w - p) ∧ c * (w - p) ≤ 1 := by
  have h1 : 0 ≤ 1 - c := by linarith [hc.2]
  have h2 : 0 ≤ 1 + c := by linarith [hc.1]
  have h3 : 0 ≤ 1 - (w - p) := by linarith [hw.2, hp.1]
  have h4 : 0 ≤ 1 + (w - p) := by linarith [hw.1, hp.2]
  constructor
  · nlinarith [mul_nonneg h2 h4, mul_nonneg h1 h3]
  · nlinarith [mul_nonneg h1 h4, mul_nonneg h2 h3]

theorem stake_sq {c w p : ℝ} (hc : -1 ≤ c ∧ c ≤ 1) (hw : 0 ≤ w ∧ w ≤ 1) (hp : 0 ≤ p ∧ p ≤ 1) :
    (c * (w - p)) ^ 2 ≤ 1 := by
  obtain ⟨h1, h2⟩ := stake_ge hc hw hp
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - c * (w - p))
    (by linarith : (0 : ℝ) ≤ 1 + c * (w - p))]

/-- Summing over the settlement accounts: each episode belongs to exactly one residue. -/
theorem sum_residue (L : ℕ) (g : ℕ → ℝ) (n : ℕ) :
    ∑ j : Fin (L + 1), ∑ k ∈ Finset.range n, (if k % (L + 1) = j.val then g k else 0) =
      ∑ k ∈ Finset.range n, g k := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hsingle := Finset.sum_eq_single
    (s := (Finset.univ : Finset (Fin (L + 1))))
    (f := fun j : Fin (L + 1) => if k % (L + 1) = j.val then g k else 0)
    (⟨k % (L + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (L + 1))
    (fun j _ hjne => if_neg (fun hh => hjne (Fin.ext hh.symm)))
    (fun hh => absurd (Finset.mem_univ _) hh)
  rw [hsingle]
  exact if_pos rfl

/-! ## Limsup and averages -/

theorem limsupLE_of_eventually {x y : ℕ → ℝ} {c : ℝ} (N : ℕ) (h : ∀ n, N ≤ n → x n ≤ y n)
    (hy : LimsupLE y c) : LimsupLE x c := by
  intro γ hγ
  obtain ⟨N₀, hN₀⟩ := hy γ hγ
  exact ⟨max N N₀, fun n hn =>
    (h n (le_of_max_le_left hn)).trans (hN₀ n (le_of_max_le_right hn))⟩

theorem limsupLE_of_nonpos {x : ℕ → ℝ} (h : ∀ n, x n ≤ 0) : LimsupLE x 0 :=
  fun γ hγ => ⟨0, fun n _ => by linarith [h n]⟩

theorem savg_zero_on {s : ℕ → Bool} {x : ℕ → ℝ} (h : ∀ k, s k = true → x k = 0) (n : ℕ) :
    savg s x n ≤ 0 :=
  savg_le_of_const_on le_rfl h n

/-- **From mean square to mean.**  If the average of `x²` over a sample has `limsup ≤ 0` and
`y ≤ |x|` on the sample, the average of `y` has `limsup ≤ 0`. -/
theorem savg_abs_of_sq {s : ℕ → Bool} {x y : ℕ → ℝ} (hxy : ∀ k, s k = true → y k ≤ |x k|)
    (hx : LimsupLE (savg s fun k => x k ^ 2) 0) : LimsupLE (savg s y) 0 := by
  intro γ hγ
  obtain ⟨N, hN⟩ := hx (γ ^ 2) (by positivity)
  obtain ⟨c, hc0, hc⟩ : ∃ c : ℝ, 0 < c ∧ c * (2 * γ) = 1 :=
    ⟨(2 * γ)⁻¹, by positivity, inv_mul_cancel₀ (by positivity)⟩
  refine ⟨N, fun n hn => ?_⟩
  have hpt : ∀ k, s k = true → y k ≤ γ / 2 + c * x k ^ 2 := by
    intro k hk
    have h3 : 0 ≤ (|x k| - γ) ^ 2 := sq_nonneg _
    have h4 : |x k| ^ 2 = x k ^ 2 := sq_abs _
    have h5 : (2 * γ) * |x k| ≤ (2 * γ) * (γ / 2 + c * x k ^ 2) := by
      have e : (2 * γ) * (γ / 2 + c * x k ^ 2) = γ ^ 2 + (c * (2 * γ)) * x k ^ 2 := by ring
      rw [e, hc]
      nlinarith
    exact (hxy k hk).trans (le_of_mul_le_mul_left h5 (by positivity))
  have h1 : savg s y n ≤ savg s (fun k => γ / 2 + c * x k ^ 2) n := savg_mono_on hpt n
  have h2 := savg_add s (fun _ => γ / 2) (fun k => c * x k ^ 2) n
  have h2' := savg_const_mul s c (fun k => x k ^ 2) n
  have h3 : savg s (fun _ => γ / 2) n ≤ γ / 2 :=
    savg_le_of_const_on (by positivity) (fun _ _ => rfl) n
  have h4 := hN n hn
  have h5 : c * savg s (fun k => x k ^ 2) n ≤ c * γ ^ 2 :=
    mul_le_mul_of_nonneg_left (by linarith) hc0.le
  have h6 : c * γ ^ 2 = γ / 2 := by
    have e : c * γ ^ 2 = (c * (2 * γ)) * (γ / 2) := by ring
    rw [e, hc, one_mul]
  rw [h2, h2'] at h1
  linarith

/-! ## Two samples of one history -/

namespace Sample

variable {sA sR : ℕ → Bool} {p z : ℕ → ℝ}

/-- **Her loss on the silent sample is at most `1/4`**, from the gated traders with the
constant `1/2`. -/
theorem loss_silent_le (hz : ∀ k, sA k = true → z k = 0 ∨ z k = 1)
    (hne : LimsupLE (savg sA fun k =>
      (p k - z k) ^ 2 - ((1 / 2 : ℝ) - z k) ^ 2 + ((1 / 2 : ℝ) - p k) ^ 2) 0) :
    LimsupLE (savg sA fun k => (p k - z k) ^ 2 - 1 / 4) 0 :=
  LimsupLE.of_le (fun n => savg_mono_on (fun k hk => by
    show (p k - z k) ^ 2 - 1 / 4 ≤
      (p k - z k) ^ 2 - ((1 / 2 : ℝ) - z k) ^ 2 + ((1 / 2 : ℝ) - p k) ^ 2
    rcases hz k hk with h | h <;> rw [h] <;> nlinarith [sq_nonneg ((1 / 2 : ℝ) - p k)]) n) hne

/-- **Her loss on the silent sample is at least `1/4`**, from the report-orthogonality
hypothesis for the stake `p − 1/2`. -/
theorem loss_silent_ge (hz : ∀ k, sA k = true → z k = 0 ∨ z k = 1)
    (hpr : LimsupLE (savg sA fun k => (p k - 1 / 2) * (z k - 1 / 2)) 0) :
    LimsupLE (savg sA fun k => 1 / 4 - (p k - z k) ^ 2) 0 := by
  have h2 := limsupLE_const_mul (C := 2) (by norm_num) hpr
  rw [mul_zero] at h2
  refine LimsupLE.of_le (fun n => ?_) h2
  show savg sA (fun k => 1 / 4 - (p k - z k) ^ 2) n ≤
    2 * savg sA (fun k => (p k - 1 / 2) * (z k - 1 / 2)) n
  rw [← savg_const_mul]
  exact savg_mono_on (fun k hk => by
    show (1 : ℝ) / 4 - (p k - z k) ^ 2 ≤ 2 * ((p k - 1 / 2) * (z k - 1 / 2))
    rcases hz k hk with h | h <;> rw [h] <;> nlinarith [sq_nonneg (p k - 1 / 2)]) n

/-- **She is unsure on the silent sample**: her price is `1/2` in mean square. -/
theorem unsure (hz : ∀ k, sA k = true → z k = 0 ∨ z k = 1)
    (hne : LimsupLE (savg sA fun k =>
      (p k - z k) ^ 2 - ((1 / 2 : ℝ) - z k) ^ 2 + ((1 / 2 : ℝ) - p k) ^ 2) 0)
    (hpr : LimsupLE (savg sA fun k => (p k - 1 / 2) * (z k - 1 / 2)) 0) :
    LimsupLE (savg sA fun k => (p k - 1 / 2) ^ 2) 0 := by
  refine LimsupLE.of_le (fun n => ?_) (limsupLE_add_zero hne (loss_silent_ge hz hpr))
  show savg sA (fun k => (p k - 1 / 2) ^ 2) n ≤
    savg sA (fun k => (p k - z k) ^ 2 - ((1 / 2 : ℝ) - z k) ^ 2 + ((1 / 2 : ℝ) - p k) ^ 2) n +
      savg sA (fun k => 1 / 4 - (p k - z k) ^ 2) n
  rw [← savg_add]
  exact savg_mono_on (fun k hk => by
    show (p k - 1 / 2) ^ 2 ≤
      (p k - z k) ^ 2 - ((1 / 2 : ℝ) - z k) ^ 2 + ((1 / 2 : ℝ) - p k) ^ 2 +
        (1 / 4 - (p k - z k) ^ 2)
    rcases hz k hk with h | h <;> rw [h] <;> nlinarith [sq_nonneg (p k)]) n

/-- **The sampled difference is at most `1/4`.** -/
theorem gap_le (hle : LimsupLE (savg sA fun k => (p k - z k) ^ 2 - 1 / 4) 0) :
    LimsupLE (fun n => savg sA (fun k => (p k - z k) ^ 2) n -
      savg sR (fun k => (p k - z k) ^ 2) n - 1 / 4) 0 := by
  refine LimsupLE.of_le (fun n => ?_) hle
  have e := savg_sub sA (fun k => (p k - z k) ^ 2) (fun _ => (1 / 4 : ℝ)) n
  have h1 : savg sA (fun _ => (1 / 4 : ℝ)) n ≤ 1 / 4 :=
    savg_le_of_const_on (by norm_num) (fun _ _ => rfl) n
  have h2 : 0 ≤ savg sR (fun k => (p k - z k) ^ 2) n := savg_nonneg (fun k _ => sq_nonneg _) n
  show savg sA (fun k => (p k - z k) ^ 2) n - savg sR (fun k => (p k - z k) ^ 2) n - 1 / 4 ≤
    savg sA (fun k => (p k - z k) ^ 2 - 1 / 4) n
  rw [e]
  linarith

/-- **The sampled difference is at least `1/4`.** -/
theorem gap_ge (hge : LimsupLE (savg sA fun k => 1 / 4 - (p k - z k) ^ 2) 0)
    (hpub : LimsupLE (savg sR fun k => (p k - z k) ^ 2) 0)
    (hA : ∀ C : ℝ, ∃ N₀, ∀ n ≥ N₀, C ≤ cnt sA n) :
    LimsupLE (fun n => 1 / 4 - (savg sA (fun k => (p k - z k) ^ 2) n -
      savg sR (fun k => (p k - z k) ^ 2) n)) 0 := by
  obtain ⟨N₀, hN₀⟩ := hA 1
  refine limsupLE_of_eventually N₀ (fun n hn => ?_) (limsupLE_add_zero hge hpub)
  have hpos : 0 < cnt sA n := lt_of_lt_of_le one_pos (hN₀ n hn)
  have hc : savg sA (fun _ => (1 / 4 : ℝ)) n = 1 / 4 :=
    savg_eq_of_const_on (fun _ _ => rfl) hpos
  have e := savg_sub sA (fun _ => (1 / 4 : ℝ)) (fun k => (p k - z k) ^ 2) n
  show 1 / 4 - (savg sA (fun k => (p k - z k) ^ 2) n - savg sR (fun k => (p k - z k) ^ 2) n) ≤
    savg sA (fun k => 1 / 4 - (p k - z k) ^ 2) n + savg sR (fun k => (p k - z k) ^ 2) n
  rw [e, hc]
  linarith

/-- **Between two plans, a rule maximising his estimate proposes silence** from the episode on
at which his estimate of silence exceeds his estimate of the reference plan.  `a k = true`: he
proposes silence; `a k = false`: he proposes the reference plan. -/
theorem proposes {gs g0 : ℕ → ℝ} {K : ℕ} (hG : ∀ k, K ≤ k → g0 k < gs k) {a : ℕ → Bool}
    (hmax : ∀ k, a k = false → gs k ≤ g0 k) : ∀ k, K ≤ k → a k = true := by
  intro k hk
  cases h : a k with
  | true => rfl
  | false => exact absurd (hmax k h) (not_le.2 (hG k hk))

/-- **His forecast worsening on the silent sample is at least `1/4` on average**, from three
one-sided conditions: `L − hs` has average with `limsup ≤ 0` on the silent sample, `h0 − L` on
the reference sample, and the average of `h0` on the silent sample less that on the reference
sample has `limsup ≤ 0`. -/
theorem worsening_ge {L hs h0 : ℕ → ℝ}
    (hgap : LimsupLE (fun n => 1 / 4 - (savg sA L n - savg sR L n)) 0)
    (hl2 : LimsupLE (savg sA fun k => L k - hs k) 0)
    (hl3 : LimsupLE (savg sR fun k => h0 k - L k) 0)
    (hbal : LimsupLE (fun n => savg sA h0 n - savg sR h0 n) 0) :
    LimsupLE (fun n => 1 / 4 - savg sA (fun k => hs k - h0 k) n) 0 := by
  refine LimsupLE.of_le (fun n => ?_)
    (limsupLE_add_zero (limsupLE_add_zero (limsupLE_add_zero hgap hl2) hl3) hbal)
  have e1 := savg_sub sA L hs n
  have e2 := savg_sub sR h0 L n
  have e3 := savg_sub sA hs h0 n
  show 1 / 4 - savg sA (fun k => hs k - h0 k) n ≤
    1 / 4 - (savg sA L n - savg sR L n) + savg sA (fun k => L k - hs k) n +
      savg sR (fun k => h0 k - L k) n + (savg sA h0 n - savg sR h0 n)
  rw [e1, e2, e3]
  linarith

/-- **His forecast worsening on the silent sample is at most `1/4` on average**, from the three
reversed conditions. -/
theorem worsening_le {L hs h0 : ℕ → ℝ}
    (hgap : LimsupLE (fun n => savg sA L n - savg sR L n - 1 / 4) 0)
    (hl2 : LimsupLE (savg sA fun k => hs k - L k) 0)
    (hl3 : LimsupLE (savg sR fun k => L k - h0 k) 0)
    (hbal : LimsupLE (fun n => savg sR h0 n - savg sA h0 n) 0) :
    LimsupLE (fun n => savg sA (fun k => hs k - h0 k) n - 1 / 4) 0 := by
  refine LimsupLE.of_le (fun n => ?_)
    (limsupLE_add_zero (limsupLE_add_zero (limsupLE_add_zero hgap hl2) hl3) hbal)
  have e1 := savg_sub sA hs L n
  have e2 := savg_sub sR L h0 n
  have e3 := savg_sub sA hs h0 n
  show savg sA (fun k => hs k - h0 k) n - 1 / 4 ≤
    savg sA L n - savg sR L n - 1 / 4 + savg sA (fun k => hs k - L k) n +
      savg sR (fun k => L k - h0 k) n + (savg sR h0 n - savg sA h0 n)
  rw [e1, e2, e3]
  linarith

/-- **The charge of silence is at least `1/4` on average.** -/
theorem charge_ge {hs h0 : ℕ → ℝ}
    (hw : LimsupLE (fun n => 1 / 4 - savg sA (fun k => hs k - h0 k) n) 0) :
    LimsupLE (fun n => 1 / 4 - savg sA (fun k => max (hs k - h0 k) 0) n) 0 :=
  LimsupLE.of_le (fun n => by
    have := savg_mono_on (s := sA) (x := fun k => hs k - h0 k)
      (y := fun k => max (hs k - h0 k) 0) (fun k _ => le_max_left _ _) n
    show 1 / 4 - savg sA (fun k => max (hs k - h0 k) 0) n ≤
      1 / 4 - savg sA (fun k => hs k - h0 k) n
    linarith) hw

/-- **Silence is not charged zero at every late silent episode**: a charge at most one whose
average over the silent sample is at least `1/4` in the limit is not `≤ 0` at every silent
episode from some point on.  An aggregate obstruction; it does not say the charge is positive
at each late episode. -/
theorem excluded {c : ℕ → ℝ} (hc : LimsupLE (fun n => 1 / 4 - savg sA c n) 0)
    (hc1 : ∀ k, sA k = true → c k ≤ 1) (hA : ∀ C : ℝ, ∃ N₀, ∀ n ≥ N₀, C ≤ cnt sA n) :
    ¬ ∃ K : ℕ, ∀ k, K ≤ k → sA k = true → c k ≤ 0 := by
  rintro ⟨K, hK⟩
  have hv : LimsupLE (savg sA fun k => if k < K then (1 : ℝ) else 0) 0 :=
    savg_vanish (fun k => by split_ifs <;> norm_num)
      (fun γ hγ => ⟨K, fun k hk => by rw [if_neg (by omega)]; exact hγ.le⟩) hA
  obtain ⟨N₁, hN₁⟩ := hv (1 / 16) (by norm_num)
  obtain ⟨N₂, hN₂⟩ := hc (1 / 16) (by norm_num)
  have h1 := hN₁ (max N₁ N₂) (le_max_left _ _)
  have h2 := hN₂ (max N₁ N₂) (le_max_right _ _)
  have h3 : savg sA c (max N₁ N₂) ≤ savg sA (fun k => if k < K then (1 : ℝ) else 0) (max N₁ N₂) :=
    savg_mono_on (fun k hk => by
      show c k ≤ if k < K then (1 : ℝ) else 0
      by_cases hkK : k < K
      · rw [if_pos hkK]
        exact hc1 k hk
      · rw [if_neg hkK]
        exact hK k (by omega) hk) _
  have h2' : 1 / 4 - savg sA c (max N₁ N₂) ≤ 0 + 1 / 16 := h2
  linarith

/-- **A stake satisfying the report-orthogonality hypothesis gains nothing on average on the
silent sample**: a stake `W` of absolute value at most one for which the average of
`W (z − 1/2)` has `limsup ≤ 0` has average gain with `limsup ≤ 0`. -/
theorem no_gain_silent {W : ℕ → ℝ} (hW : ∀ k, sA k = true → |W k| ≤ 1)
    (hprW : LimsupLE (savg sA fun k => W k * (z k - 1 / 2)) 0)
    (hun : LimsupLE (savg sA fun k => (p k - 1 / 2) ^ 2) 0) :
    LimsupLE (savg sA fun k => W k * (z k - p k)) 0 := by
  have h2 : LimsupLE (savg sA fun k => W k * (1 / 2 - p k)) 0 :=
    savg_abs_of_sq (x := fun k => p k - 1 / 2) (fun k hk => by
      show W k * (1 / 2 - p k) ≤ |p k - 1 / 2|
      calc W k * (1 / 2 - p k) ≤ |W k * (1 / 2 - p k)| := le_abs_self _
        _ = |W k| * |1 / 2 - p k| := abs_mul _ _
        _ ≤ 1 * |1 / 2 - p k| := mul_le_mul_of_nonneg_right (hW k hk) (abs_nonneg _)
        _ = |p k - 1 / 2| := by rw [one_mul, abs_sub_comm]) hun
  refine LimsupLE.of_le (fun n => ?_) (limsupLE_add_zero hprW h2)
  show savg sA (fun k => W k * (z k - p k)) n ≤
    savg sA (fun k => W k * (z k - 1 / 2)) n + savg sA (fun k => W k * (1 / 2 - p k)) n
  rw [← savg_add]
  exact savg_mono_on (fun k _ => by
    show W k * (z k - p k) ≤ W k * (z k - 1 / 2) + W k * (1 / 2 - p k)
    linarith [mul_sub (W k) (z k) (p k), mul_sub (W k) (z k) (1 / 2),
      mul_sub (W k) (1 / 2) (p k)]) n

/-- **A stake of absolute value at most one gains nothing on average on the publication
sample**, where her average squared error has `limsup ≤ 0`. -/
theorem no_gain_pub {W : ℕ → ℝ} (hW : ∀ k, sR k = true → |W k| ≤ 1)
    (hpub : LimsupLE (savg sR fun k => (p k - z k) ^ 2) 0) :
    LimsupLE (savg sR fun k => W k * (z k - p k)) 0 :=
  savg_abs_of_sq (x := fun k => p k - z k) (fun k hk => by
    show W k * (z k - p k) ≤ |p k - z k|
    calc W k * (z k - p k) ≤ |W k * (z k - p k)| := le_abs_self _
      _ = |W k| * |z k - p k| := abs_mul _ _
      _ ≤ 1 * |z k - p k| := mul_le_mul_of_nonneg_right (hW k hk) (abs_nonneg _)
      _ = |p k - z k| := by rw [one_mul, abs_sub_comm]) hpub

end Sample

/-! ## Questions, and a stake on them -/

/-- **A sequence of binary questions on her market.**  Question `Z k` is priced on her reading
day `d k`, has the recorded value `zb k`, and is settled by stage `d (k + lag + 1)`. -/
structure Quest where
  /-- Her reading day of episode `k`. -/
  d : ℕ → ℕ
  d_strictMono : StrictMono d
  /-- The question of episode `k`. -/
  Z : ℕ → Sentence
  /-- Its recorded value. -/
  zb : ℕ → Bool
  /-- The settlement lag, in episodes. -/
  lag : ℕ

namespace Quest

variable (X : Quest)

/-- **A staking account**: at the episodes congruent to `j` modulo `lag + 1`, the stake `C k`
on the question `Z k`. -/
def sacct (C : ℕ → EF) (hC : ∀ k, (C k).rank ≤ X.d k) (j : ℕ) : Acct where
  d := X.d
  d_strictMono := X.d_strictMono
  unit := fun k => if k % (X.lag + 1) = j then [(C k, X.Z k, X.zb k)] else []
  rank_unit := fun k p hp => by
    have hp' : p ∈ (if k % (X.lag + 1) = j then [(C k, X.Z k, X.zb k)] else []) := hp
    by_cases hk : k % (X.lag + 1) = j
    · rw [if_pos hk] at hp'
      obtain rfl := List.mem_singleton.1 hp'
      exact hC k
    · rw [if_neg hk] at hp'
      simp at hp'

theorem sacct_unit_pos (C : ℕ → EF) (hC : ∀ k, (C k).rank ≤ X.d k) {j k : ℕ}
    (h : k % (X.lag + 1) = j) : (X.sacct C hC j).unit k = [(C k, X.Z k, X.zb k)] := if_pos h

theorem sacct_unit_neg (C : ℕ → EF) (hC : ∀ k, (C k).rank ≤ X.d k) {j k : ℕ}
    (h : ¬ k % (X.lag + 1) = j) : (X.sacct C hC j).unit k = [] := if_neg h

variable (P : History)

/-- Her price of the question of episode `k` on her reading day. -/
noncomputable def p (k : ℕ) : ℝ := P (X.d k) (X.Z k)

/-- The recorded value of the question of episode `k`, as a real. -/
noncomputable def zr (k : ℕ) : ℝ := ((qi (X.zb k) : ℚ) : ℝ)

theorem zr_mem (k : ℕ) : 0 ≤ X.zr k ∧ X.zr k ≤ 1 := ⟨qi_nonneg _, qi_le_one _⟩

theorem zr_01 (k : ℕ) : X.zr k = 0 ∨ X.zr k = 1 := by
  unfold zr qi
  cases X.zb k <;> simp

theorem sacct_rgain (C : ℕ → EF) (hC : ∀ k, (C k).rank ≤ X.d k) {j k : ℕ}
    (hk : k % (X.lag + 1) = j) :
    (X.sacct C hC j).rgain P k = (C k).denote P * (X.zr k - X.p P k) := by
  show rval P (X.d k) ((X.sacct C hC j).unit k) = _
  rw [X.sacct_unit_pos C hC hk, rval_cons, rval_nil, add_zero]
  rfl

theorem sacct_G (C : ℕ → EF) (hC : ∀ k, (C k).rank ≤ X.d k) {j k : ℕ}
    (hk : k % (X.lag + 1) = j) (w : Sentence → ℝ) :
    (X.sacct C hC j).G P k w = (C k).denote P * (w (X.Z k) - X.p P k) := by
  show lval P (X.d k) w ((X.sacct C hC j).unit k) = _
  rw [X.sacct_unit_pos C hC hk, lval_cons, lval_nil, add_zero]
  rfl

/-- **The hypotheses on her market and her deductive process.** -/
structure Hyp (DP : DeductiveProcess) : Prop where
  /-- Her prices of the questions lie in `[0, 1]`. -/
  price_mem : ∀ k, 0 ≤ X.p P k ∧ X.p P k ≤ 1
  /-- **Settlement within the lag**: every world consistent with stage `d (k + lag + 1)` gives
  the question of episode `k` its recorded value. -/
  settled : ∀ k (v : PCWorld), v.ConsistentWith (DP.D (X.d (k + X.lag + 1))) →
    v.payout (X.Z k) = X.zr k
  /-- Every stage of her deductive process has a consistent world. -/
  consistent : ∀ n, ∃ v : PCWorld, v.ConsistentWith (DP.D n)

variable {X P} {DP : DeductiveProcess}

/-- A staking account meets the hypotheses of an account, with floor zero. -/
theorem Hyp.sacctHyp (h : X.Hyp P DP) {C : ℕ → EF} (hC : ∀ k, (C k).rank ≤ X.d k)
    (hc : ∀ k, -1 ≤ (C k).denote P ∧ (C k).denote P ≤ 1) {j : ℕ} (hj : j < X.lag + 1) :
    (X.sacct C hC j).Hyp P DP (fun _ => 0)
      (fun k => if k % (X.lag + 1) = j then (C k).denote P * (X.zr k - X.p P k) else 0)
      (fun k => decide (k % (X.lag + 1) = j)) where
  floor_summable := ⟨0, fun n => by simp⟩
  η_nonneg := fun _ => le_rfl
  η_le_one := fun _ => zero_le_one
  z_sq := fun k => by
    show (if k % (X.lag + 1) = j then (C k).denote P * (X.zr k - X.p P k) else 0) ^ 2 ≤
      ι (fun k => decide (k % (X.lag + 1) = j)) k
    by_cases hk : k % (X.lag + 1) = j
    · have e : ι (fun k => decide (k % (X.lag + 1) = j)) k = 1 := by simp [ι, hk]
      rw [if_pos hk, e]
      exact stake_sq (hc k) (X.zr_mem k) (h.price_mem k)
    · have e : ι (fun k => decide (k % (X.lag + 1) = j)) k = 0 := by simp [ι, hk]
      rw [if_neg hk, e]
      norm_num
  rgain_ge := fun k => by
    show (if k % (X.lag + 1) = j then (C k).denote P * (X.zr k - X.p P k) else 0) - 2 * 0 ≤
      (X.sacct C hC j).rgain P k
    by_cases hk : k % (X.lag + 1) = j
    · rw [if_pos hk, X.sacct_rgain P C hC hk]
      linarith
    · rw [if_neg hk, (X.sacct C hC j).rgain_nil P (X.sacct_unit_neg C hC hk)]
      norm_num
  world_ge := fun k v => by
    by_cases hk : k % (X.lag + 1) = j
    · rw [X.sacct_G P C hC hk]
      have := (stake_ge (hc k) (payout_mem_Icc v (X.Z k)) (h.price_mem k)).1
      linarith
    · rw [(X.sacct C hC j).G_nil P (X.sacct_unit_neg C hC hk)]
      norm_num
  settled := fun k k' hkk' hk' v hv p hp => by
    have hk'j : k' % (X.lag + 1) = j := by
      by_contra hc'
      exact hk' (X.sacct_unit_neg C hC hc')
    by_cases hkj : k % (X.lag + 1) = j
    · rw [X.sacct_unit_pos C hC hkj] at hp
      obtain rfl := List.mem_singleton.1 hp
      have hle : X.d (k + X.lag + 1) ≤ X.d k' :=
        X.d_strictMono.monotone (spaced hkj hk'j hkk')
      exact h.settled k v (fun χ hχ => hv χ (DP.mono_le hle hχ))
    · rw [X.sacct_unit_neg C hC hkj] at hp
      simp at hp
  consistent := h.consistent
  active := fun m => by
    have hmod : (j + m * (X.lag + 1)) % (X.lag + 1) = j := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
    refine ⟨j + m * (X.lag + 1),
      le_trans (Nat.le_mul_of_pos_right m (Nat.succ_pos _)) (Nat.le_add_left _ _), ?_⟩
    rw [X.sacct_unit_pos C hC hmod]
    exact List.cons_ne_nil _ _

/-- **The wealth bound for a stake.**  If none of the `lag + 1` staking accounts at stake
fraction `ε` exploits her market, `ε` times the sum of the realised gains before `n` is at most
a constant plus `4 ε²` times any mass that bounds the squared gains. -/
theorem Hyp.stake_sum_le (h : X.Hyp P DP) {C : ℕ → EF} (hC : ∀ k, (C k).rank ≤ X.d k)
    (hc : ∀ k, -1 ≤ (C k).denote P ∧ (C k).denote P ≤ 1) {μ : ℕ → ℝ}
    (hμ : ∀ k, ((C k).denote P * (X.zr k - X.p P k)) ^ 2 ≤ μ k) {ε : ℚ} (hε : 0 < ε)
    (hε' : ε ≤ 1 / 6)
    (hne : ∀ j, j < X.lag + 1 → ¬ ((X.sacct C hC j).trader ε).Exploits P DP) :
    ∃ B : ℝ, ∀ n, (ε : ℝ) * ∑ k ∈ Finset.range n, (C k).denote P * (X.zr k - X.p P k) ≤
      B + 4 * (ε : ℝ) ^ 2 * M μ n := by
  have hj : ∀ j : Fin (X.lag + 1), ∃ B : ℝ, ∀ n,
      (ε : ℝ) * ∑ k ∈ Finset.range n,
          (if k % (X.lag + 1) = j.val then (C k).denote P * (X.zr k - X.p P k) else 0) ≤
        B + 4 * (ε : ℝ) ^ 2 *
          M (fun k => if k % (X.lag + 1) = j.val then μ k else 0) n :=
    fun j => acct_sum_le_mass (h.sacctHyp hC hc j.isLt) (fun k => by
      show (if k % (X.lag + 1) = j.val then (C k).denote P * (X.zr k - X.p P k) else 0) ^ 2 ≤
        (if k % (X.lag + 1) = j.val then μ k else 0)
      by_cases hk : k % (X.lag + 1) = j.val
      · rw [if_pos hk, if_pos hk]
        exact hμ k
      · rw [if_neg hk, if_neg hk]
        norm_num) hε hε' (hne j.val j.isLt)
  choose B hB using hj
  refine ⟨∑ j, B j, fun n => ?_⟩
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hB j n)
  have hm : ∑ j : Fin (X.lag + 1),
      M (fun k => if k % (X.lag + 1) = j.val then μ k else 0) n = M μ n :=
    sum_residue X.lag μ n
  rw [← Finset.mul_sum,
    sum_residue X.lag (fun k => (C k).denote P * (X.zr k - X.p P k)) n,
    Finset.sum_add_distrib, ← Finset.mul_sum, hm] at hsum
  exact hsum

/-- **If the realised gains of a stake vanish from some episode on, its account traders do not
exploit her market.** -/
theorem Hyp.not_exploits_of_flat (h : X.Hyp P DP) {C : ℕ → EF}
    (hC : ∀ k, (C k).rank ≤ X.d k) (hc : ∀ k, -1 ≤ (C k).denote P ∧ (C k).denote P ≤ 1)
    (K : ℕ) (hflat : ∀ k, K ≤ k → (C k).denote P * (X.zr k - X.p P k) = 0) {j : ℕ}
    (hj : j < X.lag + 1) {ε : ℚ} (hε : 0 < ε) (hε' : ε ≤ 1 / 6) :
    ¬ ((X.sacct C hC j).trader ε).Exploits P DP := by
  refine (h.sacctHyp hC hc hj).not_exploits_of_flat hε hε' K (fun k hk => ?_) (fun k => ?_)
    (fun k v => ?_)
  · by_cases hkj : k % (X.lag + 1) = j
    · rw [X.sacct_rgain P C hC hkj]
      exact hflat k hk
    · exact (X.sacct C hC j).rgain_nil P (X.sacct_unit_neg C hC hkj)
  · by_cases hkj : k % (X.lag + 1) = j
    · rw [X.sacct_rgain P C hC hkj]
      have := (stake_ge (hc k) (X.zr_mem k) (h.price_mem k)).2
      linarith
    · rw [(X.sacct C hC j).rgain_nil P (X.sacct_unit_neg C hC hkj)]
      norm_num
  · by_cases hkj : k % (X.lag + 1) = j
    · rw [X.sacct_G P C hC hkj]
      have := (stake_ge (hc k) (payout_mem_Icc v (X.Z k)) (h.price_mem k)).2
      linarith
    · rw [(X.sacct C hC j).G_nil P (X.sacct_unit_neg C hC hkj)]
      norm_num

/-! ## The gated traders -/

variable (X)

/-- **The gated stake.**  `s k`: he published at `k`; `q k`: the published price, a rational
constant.  Sign `true`: buy `(q k − price)₊`; sign `false`: sell `(price − q k)₊`. -/
def coef (q : ℕ → ℚ) (s : ℕ → Bool) : Bool → ℕ → EF
  | true, k => EF.mul (EF.const (qi (s k)))
      (EF.max (eSub (EF.const (q k)) (EF.price (X.Z k) (X.d k))) (EF.const 0))
  | false, k => eNeg (EF.mul (EF.const (qi (s k)))
      (EF.max (eSub (EF.price (X.Z k) (X.d k)) (EF.const (q k))) (EF.const 0)))

theorem rank_coef (q : ℕ → ℚ) (s : ℕ → Bool) (up : Bool) (k : ℕ) :
    (X.coef q s up k).rank ≤ X.d k := by
  cases up
  · exact rk_neg (rk_mul (rk_const _ _)
      (rk_max (rk_sub (rk_price _ le_rfl) (rk_const _ _)) (rk_const _ _)))
  · exact rk_mul (rk_const _ _)
      (rk_max (rk_sub (rk_const _ _) (rk_price _ le_rfl)) (rk_const _ _))

/-- **None of the gated traders exploits her market**: both signs, every settlement account,
every stake fraction. -/
def NoExploit (q : ℕ → ℚ) (s : ℕ → Bool) (P : History) (DP : DeductiveProcess) : Prop :=
  ∀ up : Bool, ∀ j, j < X.lag + 1 → ∀ ε : ℚ, 0 < ε → ε ≤ 1 / 6 →
    ¬ ((X.sacct (X.coef q s up) (X.rank_coef q s up) j).trader ε).Exploits P DP

variable (P)

theorem den_coef_up (q : ℕ → ℚ) (s : ℕ → Bool) (k : ℕ) :
    (X.coef q s true k).denote P = ι s k * max ((q k : ℝ) - X.p P k) 0 := by
  show (EF.mul (EF.const (qi (s k)))
    (EF.max (eSub (EF.const (q k)) (EF.price (X.Z k) (X.d k))) (EF.const 0))).denote P = _
  simp only [d_mul, d_max, d_sub, d_const, d_price]
  rw [qi_cast s k]
  simp [p]

theorem den_coef_dn (q : ℕ → ℚ) (s : ℕ → Bool) (k : ℕ) :
    (X.coef q s false k).denote P = -(ι s k * max (X.p P k - (q k : ℝ)) 0) := by
  show (eNeg (EF.mul (EF.const (qi (s k)))
    (EF.max (eSub (EF.price (X.Z k) (X.d k)) (EF.const (q k))) (EF.const 0)))).denote P = _
  rw [d_neg]
  simp only [d_mul, d_max, d_sub, d_const, d_price]
  rw [qi_cast s k]
  simp [p]

/-- The two signs together hold the position `q − p` at the episodes at which he published. -/
theorem coef_sum (q : ℕ → ℚ) (s : ℕ → Bool) (k : ℕ) :
    (X.coef q s true k).denote P + (X.coef q s false k).denote P =
      ι s k * ((q k : ℝ) - X.p P k) := by
  rw [X.den_coef_up, X.den_coef_dn]
  rcases le_total (X.p P k) (q k : ℝ) with h | h
  · rw [max_eq_left (by linarith : (0 : ℝ) ≤ (q k : ℝ) - X.p P k),
      max_eq_right (by linarith : X.p P k - (q k : ℝ) ≤ 0)]
    ring
  · rw [max_eq_right (by linarith : (q k : ℝ) - X.p P k ≤ 0),
      max_eq_left (by linarith : (0 : ℝ) ≤ X.p P k - (q k : ℝ))]
    ring

theorem coef_den_sq {q : ℕ → ℚ} {s : ℕ → Bool}
    (hq : ∀ k, s k = true → 0 ≤ (q k : ℝ) ∧ (q k : ℝ) ≤ 1)
    (hp : ∀ k, 0 ≤ X.p P k ∧ X.p P k ≤ 1) (up : Bool) (k : ℕ) :
    ((X.coef q s up k).denote P) ^ 2 ≤ ι s k := by
  cases hs : s k with
  | false =>
    cases up
    · rw [X.den_coef_dn, ι_of_false hs]
      norm_num
    · rw [X.den_coef_up, ι_of_false hs]
      norm_num
  | true =>
    obtain ⟨hq0, hq1⟩ := hq k hs
    obtain ⟨hp0, hp1⟩ := hp k
    cases up
    · rw [X.den_coef_dn, ι_of_true hs]
      have hm0 : 0 ≤ max (X.p P k - (q k : ℝ)) 0 := le_max_right _ _
      have hm1 : max (X.p P k - (q k : ℝ)) 0 ≤ 1 := max_le (by linarith) (by norm_num)
      nlinarith
    · rw [X.den_coef_up, ι_of_true hs]
      have hm0 : 0 ≤ max ((q k : ℝ) - X.p P k) 0 := le_max_right _ _
      have hm1 : max ((q k : ℝ) - X.p P k) 0 ≤ 1 := max_le (by linarith) (by norm_num)
      nlinarith

theorem coef_bound {q : ℕ → ℚ} {s : ℕ → Bool}
    (hq : ∀ k, s k = true → 0 ≤ (q k : ℝ) ∧ (q k : ℝ) ≤ 1)
    (hp : ∀ k, 0 ≤ X.p P k ∧ X.p P k ≤ 1) (up : Bool) (k : ℕ) :
    -1 ≤ (X.coef q s up k).denote P ∧ (X.coef q s up k).denote P ≤ 1 := by
  have h1 := X.coef_den_sq P hq hp up k
  have h2 := Bet.ι_le_one s k
  constructor <;> nlinarith

theorem coef_gain_sq {q : ℕ → ℚ} {s : ℕ → Bool}
    (hq : ∀ k, s k = true → 0 ≤ (q k : ℝ) ∧ (q k : ℝ) ≤ 1)
    (hp : ∀ k, 0 ≤ X.p P k ∧ X.p P k ≤ 1) (up : Bool) (k : ℕ) :
    ((X.coef q s up k).denote P * (X.zr k - X.p P k)) ^ 2 ≤ ι s k := by
  have h1 := X.coef_den_sq P hq hp up k
  obtain ⟨hz0, hz1⟩ := X.zr_mem k
  obtain ⟨hp0, hp1⟩ := hp k
  have h2 : (X.zr k - X.p P k) ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - (X.zr k - X.p P k))
      (by linarith : (0 : ℝ) ≤ 1 + (X.zr k - X.p P k))]
  have h3 := ι_nonneg s k
  calc ((X.coef q s up k).denote P * (X.zr k - X.p P k)) ^ 2
      = ((X.coef q s up k).denote P) ^ 2 * (X.zr k - X.p P k) ^ 2 := by ring
    _ ≤ ι s k * 1 := mul_le_mul h1 h2 (sq_nonneg _) h3
    _ = ι s k := mul_one _

/-- The gated stake is zero where he did not publish, and where her price is the published
price. -/
theorem coef_zero {q : ℕ → ℚ} {s : ℕ → Bool} {k : ℕ}
    (h : s k = true → (q k : ℝ) = X.p P k) (up : Bool) : (X.coef q s up k).denote P = 0 := by
  cases hs : s k with
  | false =>
    cases up
    · rw [X.den_coef_dn, ι_of_false hs]
      norm_num
    · rw [X.den_coef_up, ι_of_false hs]
      norm_num
  | true =>
    cases up
    · rw [X.den_coef_dn, h hs, sub_self, max_self, mul_zero, neg_zero]
    · rw [X.den_coef_up, h hs, sub_self, max_self, mul_zero]

variable {X P}

/-! ## P1 -/

/-- **P1, in sums.**  If no gated trader exploits her market, the partial sums over the
episodes at which he published of `(q − p)(z − p)` are at most a constant plus any positive
multiple of their number.  No hypothesis on that number, and none on him. -/
theorem Hyp.gain_subLin (h : X.Hyp P DP) {q : ℕ → ℚ} {s : ℕ → Bool}
    (hq : ∀ k, s k = true → 0 ≤ (q k : ℝ) ∧ (q k : ℝ) ≤ 1) (hne : X.NoExploit q s P DP) :
    SubLin (ι s) (fun k => ι s k * (((q k : ℝ) - X.p P k) * (X.zr k - X.p P k))) := by
  have hside : ∀ up : Bool, SubLin (ι s)
      (fun k => (X.coef q s up k).denote P * (X.zr k - X.p P k)) := fun up =>
    SubLin.of_eps (fun n => M_nonneg (ι_nonneg s) n) (fun ε hε hε' =>
      h.stake_sum_le (X.rank_coef q s up) (X.coef_bound P hq h.price_mem up)
        (X.coef_gain_sq P hq h.price_mem up) hε hε' (fun j hj => hne up j hj ε hε hε'))
  refine SubLin.mono (fun k => ?_) ((hside true).add (hside false))
  show ι s k * (((q k : ℝ) - X.p P k) * (X.zr k - X.p P k)) ≤
    (X.coef q s true k).denote P * (X.zr k - X.p P k) +
      (X.coef q s false k).denote P * (X.zr k - X.p P k)
  rw [← add_mul, X.coef_sum P]
  exact le_of_eq (by ring)

/-- **P1: she does at least as well as what he published.**  Over the episodes at which he
published, the average of `(p − z)² − (q − z)² + (q − p)²` has `limsup ≤ 0`. -/
theorem Hyp.P1 (h : X.Hyp P DP) {q : ℕ → ℚ} {s : ℕ → Bool}
    (hq : ∀ k, s k = true → 0 ≤ (q k : ℝ) ∧ (q k : ℝ) ≤ 1) (hne : X.NoExploit q s P DP)
    (hdiv : ∀ C : ℝ, ∃ N₀, ∀ n ≥ N₀, C ≤ cnt s n) :
    LimsupLE (savg s fun k =>
      (X.p P k - X.zr k) ^ 2 - ((q k : ℝ) - X.zr k) ^ 2 + ((q k : ℝ) - X.p P k) ^ 2) 0 := by
  have hg := h.gain_subLin hq hne
  have h2 : SubLin (ι s) (fun k => ι s k *
      ((X.p P k - X.zr k) ^ 2 - ((q k : ℝ) - X.zr k) ^ 2 + ((q k : ℝ) - X.p P k) ^ 2)) :=
    SubLin.mono (fun k => le_of_eq (by ring)) (hg.add hg)
  exact h2.avg hdiv

/-- Her average squared error is in the long run at most that of the published prices. -/
theorem Hyp.brier (h : X.Hyp P DP) {q : ℕ → ℚ} {s : ℕ → Bool}
    (hq : ∀ k, s k = true → 0 ≤ (q k : ℝ) ∧ (q k : ℝ) ≤ 1) (hne : X.NoExploit q s P DP)
    (hdiv : ∀ C : ℝ, ∃ N₀, ∀ n ≥ N₀, C ≤ cnt s n) :
    LimsupLE (savg s fun k => (X.p P k - X.zr k) ^ 2 - ((q k : ℝ) - X.zr k) ^ 2) 0 :=
  LimsupLE.of_le (fun n => savg_mono_on (fun k _ => by
    show (X.p P k - X.zr k) ^ 2 - ((q k : ℝ) - X.zr k) ^ 2 ≤
      (X.p P k - X.zr k) ^ 2 - ((q k : ℝ) - X.zr k) ^ 2 + ((q k : ℝ) - X.p P k) ^ 2
    nlinarith [sq_nonneg ((q k : ℝ) - X.p P k)]) n) (h.P1 hq hne hdiv)

/-- **If the published prices' average squared error tends to zero, so does hers.** -/
theorem Hyp.accurate (h : X.Hyp P DP) {q : ℕ → ℚ} {s : ℕ → Bool}
    (hq : ∀ k, s k = true → 0 ≤ (q k : ℝ) ∧ (q k : ℝ) ≤ 1) (hne : X.NoExploit q s P DP)
    (hdiv : ∀ C : ℝ, ∃ N₀, ∀ n ≥ N₀, C ≤ cnt s n)
    (hacc : LimsupLE (savg s fun k => ((q k : ℝ) - X.zr k) ^ 2) 0) :
    LimsupLE (savg s fun k => (X.p P k - X.zr k) ^ 2) 0 := by
  refine LimsupLE.of_le (fun n => ?_) (limsupLE_add_zero (h.brier hq hne hdiv) hacc)
  have e := savg_sub s (fun k => (X.p P k - X.zr k) ^ 2) (fun k => ((q k : ℝ) - X.zr k) ^ 2) n
  show savg s (fun k => (X.p P k - X.zr k) ^ 2) n ≤
    savg s (fun k => (X.p P k - X.zr k) ^ 2 - ((q k : ℝ) - X.zr k) ^ 2) n +
      savg s (fun k => ((q k : ℝ) - X.zr k) ^ 2) n
  rw [e]
  linarith

/-- With the same hypothesis, the average squared distance between her price and the published
price tends to zero. -/
theorem Hyp.near (h : X.Hyp P DP) {q : ℕ → ℚ} {s : ℕ → Bool}
    (hq : ∀ k, s k = true → 0 ≤ (q k : ℝ) ∧ (q k : ℝ) ≤ 1) (hne : X.NoExploit q s P DP)
    (hdiv : ∀ C : ℝ, ∃ N₀, ∀ n ≥ N₀, C ≤ cnt s n)
    (hacc : LimsupLE (savg s fun k => ((q k : ℝ) - X.zr k) ^ 2) 0) :
    LimsupLE (savg s fun k => ((q k : ℝ) - X.p P k) ^ 2) 0 := by
  refine LimsupLE.of_le (fun n => ?_) (limsupLE_add_zero (h.P1 hq hne hdiv) hacc)
  show savg s (fun k => ((q k : ℝ) - X.p P k) ^ 2) n ≤
    savg s (fun k =>
      (X.p P k - X.zr k) ^ 2 - ((q k : ℝ) - X.zr k) ^ 2 + ((q k : ℝ) - X.p P k) ^ 2) n +
      savg s (fun k => ((q k : ℝ) - X.zr k) ^ 2) n
  rw [← savg_add]
  exact savg_mono_on (fun k _ => by
    show ((q k : ℝ) - X.p P k) ^ 2 ≤
      (X.p P k - X.zr k) ^ 2 - ((q k : ℝ) - X.zr k) ^ 2 + ((q k : ℝ) - X.p P k) ^ 2 +
        ((q k : ℝ) - X.zr k) ^ 2
    nlinarith [sq_nonneg (X.p P k - X.zr k)]) n

/-- **A market that has the answer comes to price it**: where the constant staked against is
the recorded value itself, the average squared error of the market's price tends to zero.  On
his market, with the value read from his own stage, this is "he knows the answer by the
forecast day". -/
theorem Hyp.knows (h : X.Hyp P DP) {q : ℕ → ℚ} {s : ℕ → Bool}
    (hq : ∀ k, s k = true → (q k : ℝ) = X.zr k) (hne : X.NoExploit q s P DP)
    (hdiv : ∀ C : ℝ, ∃ N₀, ∀ n ≥ N₀, C ≤ cnt s n) :
    LimsupLE (savg s fun k => (X.p P k - X.zr k) ^ 2) 0 :=
  h.accurate (fun k hk => by rw [hq k hk]; exact X.zr_mem k) hne hdiv
    (limsupLE_of_nonpos fun n => savg_zero_on (fun k hk => by
      show ((q k : ℝ) - X.zr k) ^ 2 = 0
      rw [hq k hk, sub_self]
      norm_num) n)

/-! ## T2 and P4 from her market -/

/-- **T2, the part about her, from her market.**  `sA`: the episodes at which nothing was
published; `sR`: those at which he published `q`.  If her gated traders with the constant `1/2`
on `sA` and with `q` on `sR` do not exploit her market, the report-orthogonality hypothesis
holds on `sA` for the stake `p − 1/2`, and his published prices are accurate on `sR` in mean
square, then her
average squared error tends to `1/4` on `sA` and to `0` on `sR`, her price on `sA` tends to
`1/2` in mean square, and the difference of the two averages tends to `1/4`. -/
theorem Hyp.T2 (h : X.Hyp P DP) {sA sR : ℕ → Bool} {q : ℕ → ℚ}
    (hq : ∀ k, sR k = true → 0 ≤ (q k : ℝ) ∧ (q k : ℝ) ≤ 1)
    (hHalf : X.NoExploit (fun _ => 1 / 2) sA P DP) (hPub : X.NoExploit q sR P DP)
    (hpr : LimsupLE (savg sA fun k => (X.p P k - 1 / 2) * (X.zr k - 1 / 2)) 0)
    (hK : LimsupLE (savg sR fun k => ((q k : ℝ) - X.zr k) ^ 2) 0)
    (hA : ∀ C : ℝ, ∃ N₀, ∀ n ≥ N₀, C ≤ cnt sA n)
    (hR : ∀ C : ℝ, ∃ N₀, ∀ n ≥ N₀, C ≤ cnt sR n) :
    LimsupLE (savg sA fun k => (X.p P k - X.zr k) ^ 2 - 1 / 4) 0 ∧
    LimsupLE (savg sA fun k => 1 / 4 - (X.p P k - X.zr k) ^ 2) 0 ∧
    LimsupLE (savg sA fun k => (X.p P k - 1 / 2) ^ 2) 0 ∧
    LimsupLE (savg sR fun k => (X.p P k - X.zr k) ^ 2) 0 ∧
    LimsupLE (fun n => savg sA (fun k => (X.p P k - X.zr k) ^ 2) n -
      savg sR (fun k => (X.p P k - X.zr k) ^ 2) n - 1 / 4) 0 ∧
    LimsupLE (fun n => 1 / 4 - (savg sA (fun k => (X.p P k - X.zr k) ^ 2) n -
      savg sR (fun k => (X.p P k - X.zr k) ^ 2) n)) 0 := by
  have hz : ∀ k, sA k = true → X.zr k = 0 ∨ X.zr k = 1 := fun k _ => X.zr_01 k
  have hne : LimsupLE (savg sA fun k =>
      (X.p P k - X.zr k) ^ 2 - ((1 / 2 : ℝ) - X.zr k) ^ 2 + ((1 / 2 : ℝ) - X.p P k) ^ 2) 0 := by
    have h0 := h.P1 (q := fun _ => (1 / 2 : ℚ)) (s := sA) (fun _ _ => by norm_num) hHalf hA
    have e : (((1 / 2 : ℚ)) : ℝ) = 1 / 2 := by norm_num
    simpa only [e] using h0
  have h1 := Sample.loss_silent_le hz hne
  have h2 := Sample.loss_silent_ge hz hpr
  have h3 := Sample.unsure hz hne hpr
  have h4 := h.accurate hq hPub hR hK
  exact ⟨h1, h2, h3, h4, Sample.gap_le h1, Sample.gap_ge h2 h4 hA⟩

/-- **P4: the two samples compared.**  `sK`: the episodes at which he published `q`; `sQ`: episodes at which
nothing was published.  Under the hypotheses of `T2` for the two samples, her average squared
error tends to `0` on `sK`, and the average on `sQ` less the average on `sK` tends to `1/4`: a
comparison of two samples of one history. -/
theorem Hyp.P4 (h : X.Hyp P DP) {sK sQ : ℕ → Bool} {q : ℕ → ℚ}
    (hq : ∀ k, sK k = true → 0 ≤ (q k : ℝ) ∧ (q k : ℝ) ≤ 1)
    (hHalf : X.NoExploit (fun _ => 1 / 2) sQ P DP) (hPub : X.NoExploit q sK P DP)
    (hpr : LimsupLE (savg sQ fun k => (X.p P k - 1 / 2) * (X.zr k - 1 / 2)) 0)
    (hK : LimsupLE (savg sK fun k => ((q k : ℝ) - X.zr k) ^ 2) 0)
    (hQ : ∀ C : ℝ, ∃ N₀, ∀ n ≥ N₀, C ≤ cnt sQ n)
    (hKdiv : ∀ C : ℝ, ∃ N₀, ∀ n ≥ N₀, C ≤ cnt sK n) :
    LimsupLE (savg sK fun k => (X.p P k - X.zr k) ^ 2) 0 ∧
    LimsupLE (fun n => savg sQ (fun k => (X.p P k - X.zr k) ^ 2) n -
      savg sK (fun k => (X.p P k - X.zr k) ^ 2) n - 1 / 4) 0 ∧
    LimsupLE (fun n => 1 / 4 - (savg sQ (fun k => (X.p P k - X.zr k) ^ 2) n -
      savg sK (fun k => (X.p P k - X.zr k) ^ 2) n)) 0 :=
  let t := h.T2 hq hHalf hPub hpr hK hQ hKdiv
  ⟨t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2⟩

end Quest

/-! ## A witness with an early wrong price

Episodes in threes: he publishes, he is silent, neither.  The question of episode `k` is true
exactly when `k` is even.  He publishes the true value.  Her market is, each day, the even
mixture of two worlds that agree with the record except at the silent episodes, where they
differ, and on day `0`, where both have the question of episode `0` false: she prices `Z 0` at
`0` against a value and a published price of `1`.  From day `1` on she prices a published
question at its value and a silent one at `1/2`. -/

namespace PWit

/-- The question of episode `k`. -/
def Zat (k : ℕ) : Sentence := LO.Propositional.Formula.atom k

/-- Its recorded value. -/
def zb (k : ℕ) : Bool := decide (k % 2 = 0)

/-- The questions of the witness: reading day `k`, settlement lag `1`. -/
def X : Quest where
  d := id
  d_strictMono := strictMono_id
  Z := Zat
  zb := zb
  lag := 1

/-- The realised world. -/
def w : PCWorld := fun m => m % 2 = 0

/-- The first world her market mixes on day `n`. -/
def u₁ (n : ℕ) : PCWorld := fun m => m % 3 = 1 ∨ (m % 2 = 0 ∧ ¬ (n = 0 ∧ m = 0))

/-- The second world her market mixes on day `n`. -/
def u₂ (n : ℕ) : PCWorld := fun m => m % 3 ≠ 1 ∧ m % 2 = 0 ∧ ¬ (n = 0 ∧ m = 0)

/-- **Her market.** -/
noncomputable def market : History :=
  fun n χ => 1 / 2 * (u₁ n).payout χ + 1 / 2 * (u₂ n).payout χ

/-- The literal revealed about the question of episode `k`. -/
def litZ (k : ℕ) : Sentence := if zb k = true then Zat k else ∼(Zat k)

/-- **Her deductive process**: by day `n`, the literal of every episode `k` with `k + 2 ≤ n`. -/
def process : DeductiveProcess where
  D := fun n => (Finset.range (n - 1)).image litZ
  mono := fun n => Finset.image_subset_image (Finset.range_mono (by omega))

/-- He published at `k`. -/
def sR (k : ℕ) : Bool := decide (k % 3 = 0)

/-- He was silent at `k`. -/
def sA (k : ℕ) : Bool := decide (k % 3 = 1)

/-- His published price: the true value. -/
def q (k : ℕ) : ℚ := qi (zb k)

theorem pay_true {v : PCWorld} {m : ℕ} (h : v m) : v.payout (Zat m) = 1 := by
  have hh : v.Holds (Zat m) := h
  simp [PCWorld.payout, hh]

theorem pay_false {v : PCWorld} {m : ℕ} (h : ¬ v m) : v.payout (Zat m) = 0 := by
  have hh : ¬ v.Holds (Zat m) := h
  simp [PCWorld.payout, hh]

theorem market_mem (n : ℕ) (χ : Sentence) : 0 ≤ market n χ ∧ market n χ ≤ 1 := by
  obtain ⟨h1, h2⟩ := payout_mem_Icc (u₁ n) χ
  obtain ⟨h3, h4⟩ := payout_mem_Icc (u₂ n) χ
  unfold market
  constructor <;> linarith

theorem zr_even {k : ℕ} (hk : k % 2 = 0) : X.zr k = 1 := by
  show ((qi (zb k) : ℚ) : ℝ) = 1
  simp [qi, zb, hk]

theorem zr_odd {k : ℕ} (hk : k % 2 = 1) : X.zr k = 0 := by
  show ((qi (zb k) : ℚ) : ℝ) = 0
  simp [qi, zb, hk]

/-- At a silent episode she prices the question at `1/2`. -/
theorem p_silent {k : ℕ} (hk : k % 3 = 1) : X.p market k = 1 / 2 := by
  show market k (Zat k) = 1 / 2
  unfold market
  rw [pay_true (v := u₁ k) (show k % 3 = 1 ∨ (k % 2 = 0 ∧ ¬ (k = 0 ∧ k = 0)) from Or.inl hk),
    pay_false (v := u₂ k) (show ¬ (k % 3 ≠ 1 ∧ k % 2 = 0 ∧ ¬ (k = 0 ∧ k = 0)) from
      fun hh => hh.1 hk)]
  norm_num

/-- From day `1` on, at an episode that is not silent, she prices the question at its value. -/
theorem p_right {k : ℕ} (hk : k % 3 ≠ 1) (hk1 : 1 ≤ k) : X.p market k = X.zr k := by
  show market k (Zat k) = X.zr k
  unfold market
  rcases Nat.mod_two_eq_zero_or_one k with he | ho
  · rw [zr_even he,
      pay_true (v := u₁ k) (show k % 3 = 1 ∨ (k % 2 = 0 ∧ ¬ (k = 0 ∧ k = 0)) from
        Or.inr ⟨he, fun hh => by omega⟩),
      pay_true (v := u₂ k) (show k % 3 ≠ 1 ∧ k % 2 = 0 ∧ ¬ (k = 0 ∧ k = 0) from
        ⟨hk, he, fun hh => by omega⟩)]
    norm_num
  · rw [zr_odd ho,
      pay_false (v := u₁ k) (show ¬ (k % 3 = 1 ∨ (k % 2 = 0 ∧ ¬ (k = 0 ∧ k = 0))) from
        fun hh => by omega),
      pay_false (v := u₂ k) (show ¬ (k % 3 ≠ 1 ∧ k % 2 = 0 ∧ ¬ (k = 0 ∧ k = 0)) from
        fun hh => by omega)]
    norm_num

/-- **An early price of hers that is wrong**: on day `0` she prices the question of episode
`0` at `0`; its value is `1` and his published price is `1`. -/
theorem early_wrong : X.p market 0 = 0 ∧ X.zr 0 = 1 ∧ ((q 0 : ℚ) : ℝ) = 1 := by
  refine ⟨?_, zr_even (k := 0) rfl, (zr_even (k := 0) rfl : X.zr 0 = 1)⟩
  show market 0 (Zat 0) = 0
  unfold market
  rw [pay_false (v := u₁ 0) (show ¬ (0 % 3 = 1 ∨ (0 % 2 = 0 ∧ ¬ (0 = 0 ∧ 0 = 0))) from
      fun hh => by omega),
    pay_false (v := u₂ 0) (show ¬ (0 % 3 ≠ 1 ∧ 0 % 2 = 0 ∧ ¬ (0 = 0 ∧ 0 = 0)) from
      fun hh => by omega)]
  norm_num

theorem w_consistent (n : ℕ) : w.ConsistentWith (process.D n) := by
  intro χ hχ
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hχ
  unfold litZ
  by_cases hz : zb k = true
  · rw [if_pos hz]
    have hk : k % 2 = 0 := of_decide_eq_true hz
    exact hk
  · rw [if_neg hz, PCWorld.holds_neg]
    exact fun hh => hz (decide_eq_true (show k % 2 = 0 from hh))

theorem hyp : X.Hyp market process where
  price_mem := fun _ => market_mem _ _
  settled := fun k v hv => by
    have hmem : litZ k ∈ process.D (k + 1 + 1) :=
      Finset.mem_image.2 ⟨k, Finset.mem_range.2 (by omega), rfl⟩
    have hl := hv _ hmem
    show v.payout (Zat k) = ((qi (zb k) : ℚ) : ℝ)
    refine payout_of_iff ?_
    unfold litZ at hl
    by_cases hz : zb k = true
    · rw [if_pos hz] at hl
      exact ⟨fun _ => hz, fun _ => hl⟩
    · rw [if_neg hz, PCWorld.holds_neg] at hl
      exact ⟨fun hh => absurd hh hl, fun hh => absurd hh hz⟩
  consistent := fun n => ⟨w, w_consistent n⟩

theorem hqR : ∀ k, sR k = true → 0 ≤ ((q k : ℚ) : ℝ) ∧ ((q k : ℚ) : ℝ) ≤ 1 :=
  fun _ _ => ⟨qi_nonneg _, qi_le_one _⟩

/-- From day `1` on her price at a publication episode is the published price. -/
theorem q_eq_p {k : ℕ} (hk1 : 1 ≤ k) (hs : sR k = true) : ((q k : ℚ) : ℝ) = X.p market k := by
  have hk : k % 3 = 0 := of_decide_eq_true hs
  rw [p_right (by omega) hk1]
  rfl

/-- **Her gated traders with his published price do not exploit her market.** -/
theorem neR : X.NoExploit q sR market process := fun up _ hj _ hε hε' =>
  hyp.not_exploits_of_flat (X.rank_coef q sR up) (X.coef_bound market hqR hyp.price_mem up) 1
    (fun k hk => by rw [X.coef_zero market (fun hs => q_eq_p hk hs) up, zero_mul]) hj hε hε'

theorem hqA : ∀ k, sA k = true →
    0 ≤ (((fun _ => (1 / 2 : ℚ)) k : ℚ) : ℝ) ∧ (((fun _ => (1 / 2 : ℚ)) k : ℚ) : ℝ) ≤ 1 :=
  fun _ _ => by norm_num

/-- **Her gated traders with the constant `1/2` do not exploit her market.** -/
theorem neA : X.NoExploit (fun _ => 1 / 2) sA market process := fun up _ hj _ hε hε' =>
  hyp.not_exploits_of_flat (X.rank_coef _ sA up) (X.coef_bound market hqA hyp.price_mem up) 0
    (fun k _ => by
      rw [X.coef_zero market (q := fun _ => 1 / 2) (s := sA) (fun hs => by
        rw [p_silent (of_decide_eq_true hs)]
        norm_num) up, zero_mul]) hj hε hε'

theorem divR : ∀ C : ℝ, ∃ N₀, ∀ n ≥ N₀, C ≤ cnt sR n :=
  Wit.div_period (c := 0) (fun m => by
    show sR (3 * m + 0) = true
    simp only [sR, decide_eq_true_eq]
    omega)

theorem divA : ∀ C : ℝ, ∃ N₀, ∀ n ≥ N₀, C ≤ cnt sA n :=
  Wit.div_period (c := 1) (fun m => by
    show sA (3 * m + 1) = true
    simp only [sA, decide_eq_true_eq]
    omega)

/-- **P1 on the witness.** -/
theorem p1 : LimsupLE (savg sR fun k =>
    (X.p market k - X.zr k) ^ 2 - (((q k : ℚ) : ℝ) - X.zr k) ^ 2 +
      (((q k : ℚ) : ℝ) - X.p market k) ^ 2) 0 :=
  hyp.P1 hqR neR divR

/-- The report-orthogonality hypothesis holds on the silent sample for the stake `p − 1/2`,
which is zero there. -/
theorem pr : LimsupLE (savg sA fun k => (X.p market k - 1 / 2) * (X.zr k - 1 / 2)) 0 :=
  limsupLE_of_nonpos fun n => savg_zero_on (fun k hk => by
    show (X.p market k - 1 / 2) * (X.zr k - 1 / 2) = 0
    rw [p_silent (of_decide_eq_true hk), sub_self, zero_mul]) n

/-- His published prices are exact. -/
theorem acc : LimsupLE (savg sR fun k => (((q k : ℚ) : ℝ) - X.zr k) ^ 2) 0 :=
  limsupLE_of_nonpos fun n => savg_zero_on (fun k _ => by
    show (((q k : ℚ) : ℝ) - X.zr k) ^ 2 = 0
    have e : ((q k : ℚ) : ℝ) = X.zr k := rfl
    rw [e, sub_self]
    norm_num) n

/-- **T2 on the witness**: her average squared error tends to `1/4` on the silent episodes and
to `0` on the publication episodes, and the difference to `1/4`. -/
theorem t2 :
    LimsupLE (savg sA fun k => (X.p market k - X.zr k) ^ 2 - 1 / 4) 0 ∧
    LimsupLE (savg sA fun k => 1 / 4 - (X.p market k - X.zr k) ^ 2) 0 ∧
    LimsupLE (savg sA fun k => (X.p market k - 1 / 2) ^ 2) 0 ∧
    LimsupLE (savg sR fun k => (X.p market k - X.zr k) ^ 2) 0 ∧
    LimsupLE (fun n => savg sA (fun k => (X.p market k - X.zr k) ^ 2) n -
      savg sR (fun k => (X.p market k - X.zr k) ^ 2) n - 1 / 4) 0 ∧
    LimsupLE (fun n => 1 / 4 - (savg sA (fun k => (X.p market k - X.zr k) ^ 2) n -
      savg sR (fun k => (X.p market k - X.zr k) ^ 2) n)) 0 :=
  hyp.T2 hqR neA neR pr acc divA divR

/-- **P4 on the witness.** -/
theorem p4 :
    LimsupLE (savg sR fun k => (X.p market k - X.zr k) ^ 2) 0 ∧
    LimsupLE (fun n => savg sA (fun k => (X.p market k - X.zr k) ^ 2) n -
      savg sR (fun k => (X.p market k - X.zr k) ^ 2) n - 1 / 4) 0 ∧
    LimsupLE (fun n => 1 / 4 - (savg sA (fun k => (X.p market k - X.zr k) ^ 2) n -
      savg sR (fun k => (X.p market k - X.zr k) ^ 2) n)) 0 :=
  hyp.P4 hqR neA neR pr acc divA divR

/-- Her loss at a silent episode is exactly `1/4`. -/
theorem loss_silent {k : ℕ} (hk : sA k = true) : (X.p market k - X.zr k) ^ 2 = 1 / 4 := by
  rw [p_silent (of_decide_eq_true hk)]
  rcases X.zr_01 k with h | h <;> rw [h] <;> norm_num

/-- **The charge on the witness.**  With the forecasts `1/4` of her loss under silence and `0`
under the reference plan, which meet both sides of (L2) and (L3) and balance, the charge of
silence is not `≤ 0` at every silent episode from any point on. -/
theorem charge :
    ¬ ∃ K : ℕ, ∀ k, K ≤ k → sA k = true → max ((1 / 4 : ℝ) - 0) 0 ≤ 0 := by
  have hl2 : LimsupLE (savg sA fun k => (X.p market k - X.zr k) ^ 2 - 1 / 4) 0 := t2.1
  have hl3 : LimsupLE (savg sR fun k => (0 : ℝ) - (X.p market k - X.zr k) ^ 2) 0 :=
    limsupLE_of_nonpos fun n => by
      have h0 : savg sR (fun _ => (0 : ℝ)) n ≤ 0 := savg_zero_on (fun _ _ => rfl) n
      exact (savg_mono_on (s := sR) (x := fun k => (0 : ℝ) - (X.p market k - X.zr k) ^ 2)
        (y := fun _ => (0 : ℝ)) (fun k _ => by
          show (0 : ℝ) - (X.p market k - X.zr k) ^ 2 ≤ 0
          nlinarith [sq_nonneg (X.p market k - X.zr k)]) n).trans h0
  have hbal : LimsupLE (fun n => savg sA (fun _ => (0 : ℝ)) n - savg sR (fun _ => (0 : ℝ)) n) 0 :=
    limsupLE_of_nonpos fun n => by
      have h0 : savg sA (fun _ => (0 : ℝ)) n ≤ 0 := savg_zero_on (fun _ _ => rfl) n
      have h1 : 0 ≤ savg sR (fun _ => (0 : ℝ)) n := savg_nonneg (fun _ _ => le_rfl) n
      linarith
  have hw := Sample.worsening_ge (L := fun k => (X.p market k - X.zr k) ^ 2)
    (hs := fun _ => (1 / 4 : ℝ)) (h0 := fun _ => (0 : ℝ)) t2.2.2.2.2.2 hl2 hl3 hbal
  exact Sample.excluded (Sample.charge_ge hw) (fun _ _ => by
    show max ((1 / 4 : ℝ) - 0) 0 ≤ 1
    norm_num) divA

end PWit

end Workspace.Deference.Contrib.TwoInductor

#print axioms Workspace.Deference.Contrib.TwoInductor.sq_identity
#print axioms Workspace.Deference.Contrib.TwoInductor.stake_ge
#print axioms Workspace.Deference.Contrib.TwoInductor.stake_sq
#print axioms Workspace.Deference.Contrib.TwoInductor.sum_residue
#print axioms Workspace.Deference.Contrib.TwoInductor.limsupLE_of_eventually
#print axioms Workspace.Deference.Contrib.TwoInductor.limsupLE_of_nonpos
#print axioms Workspace.Deference.Contrib.TwoInductor.savg_zero_on
#print axioms Workspace.Deference.Contrib.TwoInductor.savg_abs_of_sq
#print axioms Workspace.Deference.Contrib.TwoInductor.Sample.loss_silent_le
#print axioms Workspace.Deference.Contrib.TwoInductor.Sample.loss_silent_ge
#print axioms Workspace.Deference.Contrib.TwoInductor.Sample.unsure
#print axioms Workspace.Deference.Contrib.TwoInductor.Sample.gap_le
#print axioms Workspace.Deference.Contrib.TwoInductor.Sample.gap_ge
#print axioms Workspace.Deference.Contrib.TwoInductor.Sample.proposes
#print axioms Workspace.Deference.Contrib.TwoInductor.Sample.worsening_ge
#print axioms Workspace.Deference.Contrib.TwoInductor.Sample.worsening_le
#print axioms Workspace.Deference.Contrib.TwoInductor.Sample.charge_ge
#print axioms Workspace.Deference.Contrib.TwoInductor.Sample.excluded
#print axioms Workspace.Deference.Contrib.TwoInductor.Sample.no_gain_silent
#print axioms Workspace.Deference.Contrib.TwoInductor.Sample.no_gain_pub
#print axioms Workspace.Deference.Contrib.TwoInductor.Quest
#print axioms Workspace.Deference.Contrib.TwoInductor.Quest.sacct
#print axioms Workspace.Deference.Contrib.TwoInductor.Quest.sacct_unit_pos
#print axioms Workspace.Deference.Contrib.TwoInductor.Quest.sacct_unit_neg
#print axioms Workspace.Deference.Contrib.TwoInductor.Quest.p
#print axioms Workspace.Deference.Contrib.TwoInductor.Quest.zr
#print axioms Workspace.Deference.Contrib.TwoInductor.Quest.zr_mem
#print axioms Workspace.Deference.Contrib.TwoInductor.Quest.zr_01
#print axioms Workspace.Deference.Contrib.TwoInductor.Quest.sacct_rgain
#print axioms Workspace.Deference.Contrib.TwoInductor.Quest.sacct_G
#print axioms Workspace.Deference.Contrib.TwoInductor.Quest.Hyp
#print axioms Workspace.Deference.Contrib.TwoInductor.Quest.Hyp.sacctHyp
#print axioms Workspace.Deference.Contrib.TwoInductor.Quest.Hyp.stake_sum_le
#print axioms Workspace.Deference.Contrib.TwoInductor.Quest.Hyp.not_exploits_of_flat
#print axioms Workspace.Deference.Contrib.TwoInductor.Quest.coef
#print axioms Workspace.Deference.Contrib.TwoInductor.Quest.rank_coef
#print axioms Workspace.Deference.Contrib.TwoInductor.Quest.NoExploit
#print axioms Workspace.Deference.Contrib.TwoInductor.Quest.den_coef_up
#print axioms Workspace.Deference.Contrib.TwoInductor.Quest.den_coef_dn
#print axioms Workspace.Deference.Contrib.TwoInductor.Quest.coef_sum
#print axioms Workspace.Deference.Contrib.TwoInductor.Quest.coef_den_sq
#print axioms Workspace.Deference.Contrib.TwoInductor.Quest.coef_bound
#print axioms Workspace.Deference.Contrib.TwoInductor.Quest.coef_gain_sq
#print axioms Workspace.Deference.Contrib.TwoInductor.Quest.coef_zero
#print axioms Workspace.Deference.Contrib.TwoInductor.Quest.Hyp.gain_subLin
#print axioms Workspace.Deference.Contrib.TwoInductor.Quest.Hyp.P1
#print axioms Workspace.Deference.Contrib.TwoInductor.Quest.Hyp.brier
#print axioms Workspace.Deference.Contrib.TwoInductor.Quest.Hyp.accurate
#print axioms Workspace.Deference.Contrib.TwoInductor.Quest.Hyp.near
#print axioms Workspace.Deference.Contrib.TwoInductor.Quest.Hyp.knows
#print axioms Workspace.Deference.Contrib.TwoInductor.Quest.Hyp.T2
#print axioms Workspace.Deference.Contrib.TwoInductor.Quest.Hyp.P4
#print axioms Workspace.Deference.Contrib.TwoInductor.PWit.Zat
#print axioms Workspace.Deference.Contrib.TwoInductor.PWit.zb
#print axioms Workspace.Deference.Contrib.TwoInductor.PWit.X
#print axioms Workspace.Deference.Contrib.TwoInductor.PWit.w
#print axioms Workspace.Deference.Contrib.TwoInductor.PWit.u₁
#print axioms Workspace.Deference.Contrib.TwoInductor.PWit.u₂
#print axioms Workspace.Deference.Contrib.TwoInductor.PWit.market
#print axioms Workspace.Deference.Contrib.TwoInductor.PWit.litZ
#print axioms Workspace.Deference.Contrib.TwoInductor.PWit.process
#print axioms Workspace.Deference.Contrib.TwoInductor.PWit.sR
#print axioms Workspace.Deference.Contrib.TwoInductor.PWit.sA
#print axioms Workspace.Deference.Contrib.TwoInductor.PWit.q
#print axioms Workspace.Deference.Contrib.TwoInductor.PWit.pay_true
#print axioms Workspace.Deference.Contrib.TwoInductor.PWit.pay_false
#print axioms Workspace.Deference.Contrib.TwoInductor.PWit.market_mem
#print axioms Workspace.Deference.Contrib.TwoInductor.PWit.zr_even
#print axioms Workspace.Deference.Contrib.TwoInductor.PWit.zr_odd
#print axioms Workspace.Deference.Contrib.TwoInductor.PWit.p_silent
#print axioms Workspace.Deference.Contrib.TwoInductor.PWit.p_right
#print axioms Workspace.Deference.Contrib.TwoInductor.PWit.early_wrong
#print axioms Workspace.Deference.Contrib.TwoInductor.PWit.w_consistent
#print axioms Workspace.Deference.Contrib.TwoInductor.PWit.hyp
#print axioms Workspace.Deference.Contrib.TwoInductor.PWit.hqR
#print axioms Workspace.Deference.Contrib.TwoInductor.PWit.q_eq_p
#print axioms Workspace.Deference.Contrib.TwoInductor.PWit.neR
#print axioms Workspace.Deference.Contrib.TwoInductor.PWit.hqA
#print axioms Workspace.Deference.Contrib.TwoInductor.PWit.neA
#print axioms Workspace.Deference.Contrib.TwoInductor.PWit.divR
#print axioms Workspace.Deference.Contrib.TwoInductor.PWit.divA
#print axioms Workspace.Deference.Contrib.TwoInductor.PWit.p1
#print axioms Workspace.Deference.Contrib.TwoInductor.PWit.pr
#print axioms Workspace.Deference.Contrib.TwoInductor.PWit.acc
#print axioms Workspace.Deference.Contrib.TwoInductor.PWit.t2
#print axioms Workspace.Deference.Contrib.TwoInductor.PWit.p4
#print axioms Workspace.Deference.Contrib.TwoInductor.PWit.loss_silent
#print axioms Workspace.Deference.Contrib.TwoInductor.PWit.charge
