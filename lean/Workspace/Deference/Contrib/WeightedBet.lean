/-
# The price-weighted called-off lemma, and usefulness with one estimate

Round `prompts/2026-12-05-two-inductor-representation/`, sixth follow-up (`PROMPT-followup-6.md`
§2).  The statements, with what they rest on and what they do not give, are in
`projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/USEFULNESS.md`.

**A weighted settlement account** (`wacct`, `hyp_wacct`, `acct_sum_le_mass`).  The unit trades of
an account of `CalledOffLearner.lean`, each multiplied in episode `k` by a weight `W k`: a
feature of rank at most the forecast day, so it may be any expressible function of that day's
prices, the forecast under test included.  Where the weight's value on the market lies in
`[0, 1]` the weighted account meets the hypotheses of an account, and if its trader does not
exploit the market, `ε` times the weighted sum of signed errors is at most a constant plus
`4 ε²` times the weighted realised mass.

**The price-weighted called-off lemma** (`wsum_le`, `subLin_up`, `subLin_down`,
`weighted_unbiased`, `weighted_per_episode`).  For a family `TBet` on a quantity in `[0, 1]`
settled within a lag: with no hypothesis on the mass, the partial sums of the weighted realised
mass times the forecast error are at most a constant plus any positive multiple of the mass
(`SubLin`), in both directions; if the weighted realised mass diverges, the weighted averages of
`Y k − forecast k` and of `forecast k − Y k` over the realised occasions have `limsup ≤ 0`; and
per episode the same holds with no hypothesis on the mass.

**From weighted samples to sub-samples** (`cal_of_weighted`, `savg_of_ravg`).  Weighted
calibration and a transfer, a running average with `limsup ≤ 0`, give calibration on a
sub-sample of positive density.

**The adviser who mixes exploration into his choice** (`MixedExplorer`, `MixedExplorer.wcal`,
`wown`, `cal`, `own`, `useful`).  One family of bets per plan, conditioned on "the plan put
forward is `x`", and one weight per plan whose value is the exploration odds; the
no-exploitation hypothesis for the test traders weighted by the odds, upper side, and by their
complement, lower side.  `useful`: from the support of his choice, the transfers, balance and
positive densities, the average score over the exploration occasions of a plan exceeds the
average over all episodes by at most the choice tolerance plus the share of episodes that are
not ordinary times the width of the score's range, through `InductorUseful.on_samples`.

**The exploration odds as a feature** (`eForecast`, `eLead`, `eOdds`, with their denotations and
ranks).  The forecast of a family, a plan's unnormalised own-choice weight and the odds
`q₁ D / (q₁ D + q₂ n)` are features of the forecast day's prices: sums, products, maxima and a
reciprocal with a floor.

**A witness with learning and a weight that is not constant** (`WWit`).  `WWit.mixed` inhabits
`MixedExplorer` with the weight computed from the day's forecasts; `WWit.sup`, `WWit.transfer`,
`WWit.balance`, `WWit.rho` and two densities inhabit the hypotheses of `MixedExplorer.useful`;
`WWit.useful` is its conclusion; `WWit.lemma_holds` is `weighted_unbiased` on it;
`WWit.early_wrong`: on day `0` his estimate of `true` is `0` against a realised `1/2`;
`WWit.weight_values`: the odds of `true` are `2/3` on day `0` and `1/2` on day `1`.
`wacct_not_exploits_of_flat` is what makes the weighted test traders harmless there.

**An inhabitant of `InductorUseful.ByCom`** (`ComWit.byCom`, `ComWit.zero_charge`,
`ComWit.other_worse`).

Not here: the transfers, balance and the densities from a random draw, and anything with
probability (`USEFULNESS.md` §4, on paper); the odds as a feature for a menu of more than two
plans; that any weighted test trader is efficiently computable.

Names are provisional (`AGENTS.md` standard 6).
-/
import Workspace.Deference.Contrib.InductorUseful

namespace Workspace.Deference.Contrib.WeightedBet

open LogicalInduction
open Workspace.Deference.Contrib.DeconfusingCorrigibility (LimsupLE)
open Workspace.Deference.Contrib.DesignTheorem (M avg limsupLE_const_mul limsupLE_sum_zero
  M_nonneg)
open Workspace.Deference.Contrib.DesignExploration
open Workspace.Deference.Contrib.CalledOffBet
open Workspace.Deference.Contrib.CalledOffLearner
open Workspace.Deference.Contrib.InductorUseful

/-! ## Weighting a list of unit trades -/

/-- The unit trades of a list with every coefficient multiplied by a feature. -/
def wlist (c : EF) (l : List (EF × Sentence × Bool)) : List (EF × Sentence × Bool) :=
  l.map (fun p => (EF.mul c p.1, p.2.1, p.2.2))

theorem lval_wlist (P : History) (m : ℕ) (w : Sentence → ℝ) (c : EF)
    (l : List (EF × Sentence × Bool)) :
    lval P m w (wlist c l) = c.denote P * lval P m w l := by
  induction l with
  | nil => simp [wlist, lval]
  | cons p l ih =>
      have e : wlist c (p :: l) = (EF.mul c p.1, p.2.1, p.2.2) :: wlist c l := rfl
      rw [e, lval_cons, lval_cons, ih]
      simp only [d_mul]
      ring

theorem rval_wlist (P : History) (m : ℕ) (c : EF) (l : List (EF × Sentence × Bool)) :
    rval P m (wlist c l) = c.denote P * rval P m l := by
  induction l with
  | nil => simp [wlist, rval]
  | cons p l ih =>
      have e : wlist c (p :: l) = (EF.mul c p.1, p.2.1, p.2.2) :: wlist c l := rfl
      rw [e, rval_cons, rval_cons, ih]
      simp only [d_mul]
      ring

/-! ## A weighted settlement account -/

/-- **A settlement account with a weight.**  The unit trades of episode `k` are those of `Q`,
each multiplied by the feature `W k`, of rank at most the forecast day. -/
def wacct (Q : Acct) (W : ℕ → EF) (hW : ∀ k, (W k).rank ≤ Q.d k) : Acct where
  d := Q.d
  d_strictMono := Q.d_strictMono
  unit := fun k => wlist (W k) (Q.unit k)
  rank_unit := fun k p hp => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact rk_mul (hW k) (Q.rank_unit k q hq)

theorem wacct_rgain (Q : Acct) (W : ℕ → EF) (hW : ∀ k, (W k).rank ≤ Q.d k) (P : History)
    (k : ℕ) : (wacct Q W hW).rgain P k = (W k).denote P * Q.rgain P k :=
  rval_wlist P (Q.d k) (W k) (Q.unit k)

theorem wacct_G (Q : Acct) (W : ℕ → EF) (hW : ∀ k, (W k).rank ≤ Q.d k) (P : History)
    (k : ℕ) (w : Sentence → ℝ) : (wacct Q W hW).G P k w = (W k).denote P * Q.G P k w :=
  lval_wlist P (Q.d k) w (W k) (Q.unit k)

/-- **A weighted account meets the hypotheses of an account**, with the signed error multiplied
by the weight's value, when that value lies in `[0, 1]` on the market. -/
theorem hyp_wacct {Q : Acct} {P : History} {DP : DeductiveProcess} {η z : ℕ → ℝ} {r : ℕ → Bool}
    (h : Q.Hyp P DP η z r) {W : ℕ → EF} (hW : ∀ k, (W k).rank ≤ Q.d k)
    (hw : ∀ k, 0 ≤ (W k).denote P ∧ (W k).denote P ≤ 1) :
    (wacct Q W hW).Hyp P DP η (fun k => (W k).denote P * z k) r where
  floor_summable := h.floor_summable
  η_nonneg := h.η_nonneg
  η_le_one := h.η_le_one
  z_sq := fun k => by
    have h1 := h.z_sq k
    obtain ⟨h0, h1'⟩ := hw k
    have h2 : (W k).denote P ^ 2 ≤ 1 := by nlinarith
    calc ((W k).denote P * z k) ^ 2 = (W k).denote P ^ 2 * z k ^ 2 := by ring
      _ ≤ 1 * z k ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      _ ≤ ι r k := by linarith
  rgain_ge := fun k => by
    rw [wacct_rgain]
    have h1 := h.rgain_ge k
    obtain ⟨h0, h1'⟩ := hw k
    have h2 := h.η_nonneg k
    nlinarith [mul_le_mul_of_nonneg_left h1 h0, mul_nonneg (sub_nonneg.2 h1') h2]
  world_ge := fun k v => by
    rw [wacct_G]
    have h1 := h.world_ge k v
    obtain ⟨h0, h1'⟩ := hw k
    nlinarith [mul_le_mul_of_nonneg_left h1 h0]
  settled := fun k k' hkk' hk' v hv p hp => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    have hne : Q.unit k' ≠ [] := fun e => hk' (by
      show wlist (W k') (Q.unit k') = []
      rw [e]
      rfl)
    exact h.settled k k' hkk' hne v hv q hq
  consistent := h.consistent
  active := fun m => by
    obtain ⟨k, hk, hne⟩ := h.active m
    exact ⟨k, hk, fun e => hne (List.map_eq_nil_iff.1 e)⟩

/-- **The wealth bound of an account, against a mass.**  If the squared signed error is at most
`μ k` and the account's trader does not exploit the market, `ε` times the sum of the signed
errors before `m` is at most a constant plus `4 ε²` times the mass `M μ m`. -/
theorem acct_sum_le_mass {Q : Acct} {P : History} {DP : DeductiveProcess} {η z : ℕ → ℝ}
    {r : ℕ → Bool} (h : Q.Hyp P DP η z r) {μ : ℕ → ℝ} (hμ : ∀ k, z k ^ 2 ≤ μ k) {ε : ℚ}
    (hε : 0 < ε) (hε' : ε ≤ 1 / 6) (hne : ¬ (Q.trader ε).Exploits P DP) :
    ∃ C : ℝ, ∀ m, (ε : ℝ) * ∑ k ∈ Finset.range m, z k ≤ C + 4 * (ε : ℝ) ^ 2 * M μ m := by
  obtain ⟨W, hW⟩ := h.wealth_bdd hε hε' hne
  obtain ⟨H, hH⟩ := h.floor_summable
  have hεr : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  refine ⟨Real.log W + (2 * (ε : ℝ) + 16 * (ε : ℝ) ^ 2) * max H 0, fun m => ?_⟩
  have hexp := (h.exp_le_wealth hε hε' m).trans (hW m)
  have hlog : ∑ k ∈ Finset.range m,
        ((ε : ℝ) * (z k - 2 * η k) - 2 * ((ε : ℝ) * (z k - 2 * η k)) ^ 2) ≤ Real.log W := by
    have := Real.log_le_log (Real.exp_pos _) hexp
    rwa [Real.log_exp] at this
  have hterm : ∀ k ∈ Finset.range m,
      (ε : ℝ) * z k - 4 * (ε : ℝ) ^ 2 * μ k - (2 * (ε : ℝ) + 16 * (ε : ℝ) ^ 2) * η k ≤
        (ε : ℝ) * (z k - 2 * η k) - 2 * ((ε : ℝ) * (z k - 2 * η k)) ^ 2 := by
    intro k _
    have hz2 := hμ k
    have hη0 := h.η_nonneg k
    have hη1 := h.η_le_one k
    have hηsq : η k ^ 2 ≤ η k := by nlinarith
    have h1 : (z k - 2 * η k) ^ 2 ≤ 2 * μ k + 8 * η k := by
      nlinarith [sq_nonneg (z k + 2 * η k)]
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (ε : ℝ))
    have e : ((ε : ℝ) * (z k - 2 * η k)) ^ 2 = (ε : ℝ) ^ 2 * (z k - 2 * η k) ^ 2 := by ring
    rw [e]
    linarith
  have hsum := Finset.sum_le_sum hterm
  have hsplit : ∑ k ∈ Finset.range m, ((ε : ℝ) * z k - 4 * (ε : ℝ) ^ 2 * μ k -
          (2 * (ε : ℝ) + 16 * (ε : ℝ) ^ 2) * η k) =
      (ε : ℝ) * ∑ k ∈ Finset.range m, z k - 4 * (ε : ℝ) ^ 2 * M μ m -
        (2 * (ε : ℝ) + 16 * (ε : ℝ) ^ 2) * ∑ k ∈ Finset.range m, η k := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum]
    rfl
  rw [hsplit] at hsum
  have hHm : ∑ k ∈ Finset.range m, η k ≤ max H 0 := (hH m).trans (le_max_left _ _)
  have hcoef : 0 ≤ 2 * (ε : ℝ) + 16 * (ε : ℝ) ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_left hHm hcoef
  linarith

/-! ## Partial sums against a mass -/

/-- The running average of a sequence: the sum of its first `n` terms over `n`. -/
noncomputable def ravg (u : ℕ → ℝ) (n : ℕ) : ℝ := (∑ k ∈ Finset.range n, u k) / (n : ℝ)

theorem ravg_congr {u v : ℕ → ℝ} (h : ∀ k, u k = v k) (n : ℕ) : ravg u n = ravg v n := by
  rw [show u = v from funext h]

theorem ravg_add (u v : ℕ → ℝ) (n : ℕ) :
    ravg (fun k => u k + v k) n = ravg u n + ravg v n := by
  unfold ravg
  rw [Finset.sum_add_distrib, add_div]

theorem ravg_const_mul (C : ℝ) (u : ℕ → ℝ) (n : ℕ) :
    ravg (fun k => C * u k) n = C * ravg u n := by
  unfold ravg
  rw [← Finset.mul_sum, mul_div_assoc]

theorem ravg_sum {A : Type*} [Fintype A] (f : A → ℕ → ℝ) (n : ℕ) :
    ravg (fun k => ∑ y, f y k) n = ∑ y, ravg (f y) n := by
  unfold ravg
  rw [Finset.sum_comm, Finset.sum_div]

theorem M_le_of_le_one {μ : ℕ → ℝ} (h : ∀ k, μ k ≤ 1) (n : ℕ) : M μ n ≤ n := by
  unfold M
  calc ∑ k ∈ Finset.range n, μ k ≤ ∑ _k ∈ Finset.range n, (1 : ℝ) :=
        Finset.sum_le_sum fun k _ => h k
    _ = n := by simp

/-- **Partial sums at most a constant plus any positive multiple of the mass**: for every
`γ > 0` there is `B` with `∑ k < n, u k ≤ B + γ · M μ n` for all `n`. -/
def SubLin (μ u : ℕ → ℝ) : Prop :=
  ∀ γ > 0, ∃ B : ℝ, ∀ n, ∑ k ∈ Finset.range n, u k ≤ B + γ * M μ n

theorem SubLin.mono {μ u v : ℕ → ℝ} (h : ∀ k, u k ≤ v k) (hv : SubLin μ v) : SubLin μ u := by
  intro γ hγ
  obtain ⟨B, hB⟩ := hv γ hγ
  exact ⟨B, fun n => (Finset.sum_le_sum fun k _ => h k).trans (hB n)⟩

theorem SubLin.add {μ u v : ℕ → ℝ} (hu : SubLin μ u) (hv : SubLin μ v) :
    SubLin μ (fun k => u k + v k) := by
  intro γ hγ
  obtain ⟨B₁, h₁⟩ := hu (γ / 2) (by linarith)
  obtain ⟨B₂, h₂⟩ := hv (γ / 2) (by linarith)
  refine ⟨B₁ + B₂, fun n => ?_⟩
  rw [Finset.sum_add_distrib]
  linarith [h₁ n, h₂ n]

/-- From the wealth bounds at every small stake fraction. -/
theorem SubLin.of_eps {μ u : ℕ → ℝ} (hM : ∀ n, 0 ≤ M μ n)
    (h : ∀ ε : ℚ, 0 < ε → ε ≤ 1 / 6 → ∃ C : ℝ, ∀ n,
      (ε : ℝ) * ∑ k ∈ Finset.range n, u k ≤ C + 4 * (ε : ℝ) ^ 2 * M μ n) : SubLin μ u := by
  intro γ hγ
  obtain ⟨q, hq0, hq1⟩ := exists_rat_btwn (show (0 : ℝ) < min (1 / 6) (γ / 4) from
    lt_min (by norm_num) (by linarith))
  have hq0' : (0 : ℚ) < q := by exact_mod_cast hq0
  have hq6 : (q : ℝ) ≤ 1 / 6 := (hq1.trans_le (min_le_left _ _)).le
  have hq6' : q ≤ 1 / 6 := by
    have h6 : (6 : ℝ) * (q : ℝ) ≤ 1 := by linarith
    have h6' : 6 * q ≤ 1 := by exact_mod_cast h6
    linarith
  have hq4 : (q : ℝ) < γ / 4 := hq1.trans_le (min_le_right _ _)
  obtain ⟨C, hC⟩ := h q hq0' hq6'
  refine ⟨C / q, fun n => ?_⟩
  have h1 := hC n
  have h2 := hM n
  have h3 : (q : ℝ) * ∑ k ∈ Finset.range n, u k ≤ (q : ℝ) * (C / q + γ * M μ n) := by
    have e : (q : ℝ) * (C / q) = C := by field_simp
    rw [mul_add, e]
    nlinarith [mul_nonneg (mul_nonneg hq0.le h2) (sub_nonneg.2 hq4.le)]
  exact le_of_mul_le_mul_left h3 hq0

/-- A weight in `[0, 1]` times a sequence at most `1` that tends to zero. -/
theorem subLin_vanish {μ e : ℕ → ℝ} (hμ0 : ∀ k, 0 ≤ μ k) (hμ1 : ∀ k, μ k ≤ 1)
    (he1 : ∀ k, e k ≤ 1) (hlim : ∀ γ > 0, ∃ K : ℕ, ∀ k ≥ K, e k ≤ γ) :
    SubLin μ (fun k => μ k * e k) := by
  intro γ hγ
  obtain ⟨K, hK⟩ := hlim γ hγ
  refine ⟨K, fun n => ?_⟩
  have hterm : ∀ k ∈ Finset.range n,
      μ k * e k ≤ (if k < K then (1 : ℝ) else 0) + γ * μ k := by
    intro k _
    by_cases hk : k < K
    · rw [if_pos hk]
      nlinarith [mul_nonneg (hμ0 k) (sub_nonneg.2 (he1 k)), hμ1 k, mul_nonneg hγ.le (hμ0 k)]
    · rw [if_neg hk]
      have := hK k (by omega)
      nlinarith [mul_nonneg (hμ0 k) (sub_nonneg.2 this)]
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hbool : ∑ k ∈ Finset.range n, (if k < K then (1 : ℝ) else 0) ≤ K := by
    rw [Finset.sum_boole]
    have : ((Finset.range n).filter (fun k => k < K)).card ≤ (Finset.range K).card :=
      Finset.card_le_card (fun k hk => Finset.mem_range.2 (Finset.mem_filter.1 hk).2)
    rw [Finset.card_range] at this
    exact_mod_cast this
  have hc : ∑ k ∈ Finset.range n, μ k = M μ n := rfl
  rw [hc] at hsum
  linarith

/-- With the mass diverging, the weighted average has `limsup ≤ 0`. -/
theorem SubLin.avg {μ x : ℕ → ℝ} (h : SubLin μ (fun k => μ k * x k))
    (hdiv : ∀ C : ℝ, ∃ N₀, ∀ n ≥ N₀, C ≤ M μ n) : LimsupLE (avg μ x) 0 := by
  intro γ hγ
  obtain ⟨B, hB⟩ := h (γ / 2) (by linarith)
  obtain ⟨N₀, hN₀⟩ := hdiv (max 1 (B / (γ / 2)))
  refine ⟨N₀, fun n hn => ?_⟩
  have hm := hN₀ n hn
  have hm1 : 1 ≤ M μ n := (le_max_left _ _).trans hm
  have hm0 : 0 < M μ n := by linarith
  have hBle : B ≤ M μ n * (γ / 2) :=
    (div_le_iff₀ (by linarith)).1 ((le_max_right _ _).trans hm)
  show (∑ k ∈ Finset.range n, μ k * x k) / M μ n ≤ 0 + γ
  rw [div_le_iff₀ hm0]
  linarith [hB n]

/-- With the mass at most the number of episodes, the running average has `limsup ≤ 0`. -/
theorem SubLin.ravg {μ u : ℕ → ℝ} (h : SubLin μ u) (hM : ∀ n, M μ n ≤ n) :
    LimsupLE (ravg u) 0 := by
  intro γ hγ
  obtain ⟨B, hB⟩ := h (γ / 2) (by linarith)
  refine ⟨max 1 ⌈B / (γ / 2)⌉₊, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_left hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hBn : B / (γ / 2) ≤ n :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_right hn)
  have hBle : B ≤ n * (γ / 2) := (div_le_iff₀ (by linarith)).1 hBn
  show (∑ k ∈ Finset.range n, u k) / (n : ℝ) ≤ 0 + γ
  rw [div_le_iff₀ hnpos]
  nlinarith [hB n, hM n, mul_le_mul_of_nonneg_left (hM n) (by linarith : (0 : ℝ) ≤ γ / 2)]

/-! ## The price-weighted called-off lemma -/

/-- **The weighted realised mass** of episode `k`: the value of the weight on the market where
the condition is realised, zero elsewhere. -/
noncomputable def wmass (T : TBet) (P : History) (W : ℕ → EF) (k : ℕ) : ℝ :=
  (W k).denote P * ι T.r k

/-- **None of the weighted account traders of one side exploits the market.** -/
def WNoExploit (T : TBet) (W : ℕ → EF) (hW : ∀ k, (W k).rank ≤ T.d k) (P : History)
    (DP : DeductiveProcess) (up : Bool) : Prop :=
  ∀ j, j < T.lag + 1 → ∀ ε : ℚ, 0 < ε → ε ≤ 1 / 6 →
    ¬ ((wacct (T.acct up j) W hW).trader ε).Exploits P DP

section Lemma

variable {T : TBet} {P : History} {DP : DeductiveProcess} {W : ℕ → EF}

theorem wmass_nonneg (hw : ∀ k, 0 ≤ (W k).denote P ∧ (W k).denote P ≤ 1) (k : ℕ) :
    0 ≤ wmass T P W k :=
  mul_nonneg (hw k).1 (ι_nonneg T.r k)

theorem wmass_le_one (hw : ∀ k, 0 ≤ (W k).denote P ∧ (W k).denote P ≤ 1) (k : ℕ) :
    wmass T P W k ≤ 1 := by
  have h1 := Bet.ι_le_one T.r k
  have h0 := ι_nonneg T.r k
  unfold wmass
  nlinarith [hw k, mul_nonneg (hw k).1 (sub_nonneg.2 h1)]

/-- **The weighted wealth bound.**  If none of the `lag + 1` weighted account traders of side
`up` and stake fraction `ε` exploits the market, `ε` times the weighted sum of the signed errors
before `n` is at most a constant plus `4 ε²` times the weighted realised mass.  No hypothesis on
that mass. -/
theorem wsum_le (h : T.Hyp P DP) (hW : ∀ k, (W k).rank ≤ T.d k)
    (hw : ∀ k, 0 ≤ (W k).denote P ∧ (W k).denote P ≤ 1) (up : Bool) {ε : ℚ} (hε : 0 < ε)
    (hε' : ε ≤ 1 / 6)
    (hne : ∀ j, j < T.lag + 1 → ¬ ((wacct (T.acct up j) W hW).trader ε).Exploits P DP) :
    ∃ C : ℝ, ∀ n, (ε : ℝ) * ∑ k ∈ Finset.range n, (W k).denote P * T.z P up k ≤
      C + 4 * (ε : ℝ) ^ 2 * M (wmass T P W) n := by
  have hj : ∀ j : Fin (T.lag + 1), ∃ C : ℝ, ∀ n,
      (ε : ℝ) * ∑ k ∈ Finset.range n,
          (W k).denote P * (if k % (T.lag + 1) = j.val then T.z P up k else 0) ≤
        C + 4 * (ε : ℝ) ^ 2 *
          M (fun k => if k % (T.lag + 1) = j.val then wmass T P W k else 0) n :=
    fun j => acct_sum_le_mass (hyp_wacct (h.acctHyp up j.isLt) hW hw) (fun k => by
      show ((W k).denote P * (if k % (T.lag + 1) = j.val then T.z P up k else 0)) ^ 2 ≤
        (if k % (T.lag + 1) = j.val then wmass T P W k else 0)
      obtain ⟨h0, h1⟩ := hw k
      by_cases hk : k % (T.lag + 1) = j.val
      · rw [if_pos hk, if_pos hk]
        have hz := h.z_sq up k
        have hz0 := sq_nonneg (T.z P up k)
        have h2 : (W k).denote P ^ 2 ≤ (W k).denote P := by nlinarith
        calc ((W k).denote P * T.z P up k) ^ 2
            = (W k).denote P ^ 2 * T.z P up k ^ 2 := by ring
          _ ≤ (W k).denote P * T.z P up k ^ 2 := mul_le_mul_of_nonneg_right h2 hz0
          _ ≤ (W k).denote P * ι T.r k := mul_le_mul_of_nonneg_left hz h0
      · rw [if_neg hk, if_neg hk]
        simp) hε hε' (hne j.val j.isLt)
  choose C hC using hj
  refine ⟨∑ j, C j, fun n => ?_⟩
  have hfin : ∀ k : ℕ, ∀ f : Fin (T.lag + 1) → ℝ,
      (∀ j : Fin (T.lag + 1), ¬ k % (T.lag + 1) = j.val → f j = 0) →
      ∑ j, f j = f ⟨k % (T.lag + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ := by
    intro k f hf
    rw [Finset.sum_eq_single (⟨k % (T.lag + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (T.lag + 1))]
    · intro j _ hjne
      exact hf j (fun hh => hjne (Fin.ext hh.symm))
    · intro hh
      exact absurd (Finset.mem_univ _) hh
  have hz : ∑ j : Fin (T.lag + 1), ∑ k ∈ Finset.range n,
      (W k).denote P * (if k % (T.lag + 1) = j.val then T.z P up k else 0) =
      ∑ k ∈ Finset.range n, (W k).denote P * T.z P up k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hfin k _ (fun j hjk => by rw [if_neg hjk, mul_zero])]
    show (W k).denote P * (if k % (T.lag + 1) = k % (T.lag + 1) then T.z P up k else 0) = _
    rw [if_pos rfl]
  have hc : ∑ j : Fin (T.lag + 1),
      M (fun k => if k % (T.lag + 1) = j.val then wmass T P W k else 0) n =
        M (wmass T P W) n := by
    unfold M
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hfin k _ (fun j hjk => if_neg hjk)]
    exact if_pos rfl
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hC j n)
  rw [← Finset.mul_sum, hz, Finset.sum_add_distrib, ← Finset.mul_sum, hc] at hsum
  exact hsum

/-- **The weighted lemma, upper side, with no divergence hypothesis.**  The partial sums of the
weighted realised mass times `Y k − forecast k` are at most a constant plus any positive multiple
of the mass. -/
theorem subLin_up (h : T.Hyp P DP) (hW : ∀ k, (W k).rank ≤ T.d k)
    (hw : ∀ k, 0 ≤ (W k).denote P ∧ (W k).denote P ≤ 1) (hne : WNoExploit T W hW P DP true)
    {Y : ℕ → ℝ} (hY : ∀ k, T.r k = true → 0 ≤ Y k ∧ Y k ≤ 1) (hreads : T.Reads Y) :
    SubLin (wmass T P W) (fun k => wmass T P W k * (Y k - T.forecast P k)) := by
  have h1 : SubLin (wmass T P W) (fun k => (W k).denote P * T.z P true k) :=
    SubLin.of_eps (fun n => M_nonneg (wmass_nonneg hw) n)
      (fun ε hε hε' => wsum_le h hW hw true hε hε' (fun j hj => hne j hj ε hε hε'))
  refine h1.mono (fun k => ?_)
  obtain ⟨h0, _⟩ := hw k
  unfold wmass TBet.z
  simp only [sg, if_true]
  cases hr : T.r k with
  | true =>
    rw [ι_of_true hr]
    have := (hreads.Ym_sub hr (hY k hr).1 (hY k hr).2).1
    nlinarith
  | false =>
    rw [ι_of_false hr]
    simp

/-- **The weighted lemma, lower side, with no divergence hypothesis**, the mesh error tending
to zero. -/
theorem subLin_down (h : T.Hyp P DP) (hW : ∀ k, (W k).rank ≤ T.d k)
    (hw : ∀ k, 0 ≤ (W k).denote P ∧ (W k).denote P ≤ 1) (hne : WNoExploit T W hW P DP false)
    {Y : ℕ → ℝ} (hY : ∀ k, T.r k = true → 0 ≤ Y k ∧ Y k ≤ 1) (hreads : T.Reads Y)
    (hmesh : ∀ γ > 0, ∃ K : ℕ, ∀ k ≥ K, 1 / (T.mesh k : ℝ) ≤ γ) :
    SubLin (wmass T P W) (fun k => wmass T P W k * (T.forecast P k - Y k)) := by
  have h1 : SubLin (wmass T P W) (fun k => (W k).denote P * T.z P false k) :=
    SubLin.of_eps (fun n => M_nonneg (wmass_nonneg hw) n)
      (fun ε hε hε' => wsum_le h hW hw false hε hε' (fun j hj => hne j hj ε hε hε'))
  have h2 : SubLin (wmass T P W) (fun k => wmass T P W k * (1 / (T.mesh k : ℝ))) :=
    subLin_vanish (wmass_nonneg hw) (wmass_le_one hw)
      (fun k => by
        rw [div_le_one (T.meshr_pos k)]
        exact_mod_cast T.mesh_pos k) hmesh
  refine (h1.add h2).mono (fun k => ?_)
  obtain ⟨h0, _⟩ := hw k
  unfold wmass TBet.z
  simp only [sg, Bool.false_eq_true, if_false]
  cases hr : T.r k with
  | true =>
    rw [ι_of_true hr]
    have := (hreads.Ym_sub hr (hY k hr).1 (hY k hr).2).2
    nlinarith
  | false =>
    rw [ι_of_false hr]
    simp

/-- **The price-weighted called-off lemma.**  A family of called-off bets on a quantity
`Y k ∈ [0, 1]`, and a weight `W k`: a feature of rank at most the forecast day `d k` whose value
on the market lies in `[0, 1]`.  If no weighted account trader exploits the market and the
weighted realised mass diverges, the weighted average of `Y k − forecast k` over the realised
occasions has `limsup ≤ 0`, and so has that of `forecast k − Y k`. -/
theorem weighted_unbiased (h : T.Hyp P DP) (hW : ∀ k, (W k).rank ≤ T.d k)
    (hw : ∀ k, 0 ≤ (W k).denote P ∧ (W k).denote P ≤ 1)
    (hne : ∀ up, WNoExploit T W hW P DP up)
    {Y : ℕ → ℝ} (hY : ∀ k, T.r k = true → 0 ≤ Y k ∧ Y k ≤ 1) (hreads : T.Reads Y)
    (hmesh : ∀ γ > 0, ∃ K : ℕ, ∀ k ≥ K, 1 / (T.mesh k : ℝ) ≤ γ)
    (hdiv : ∀ C : ℝ, ∃ N₀, ∀ n ≥ N₀, C ≤ M (wmass T P W) n) :
    LimsupLE (avg (wmass T P W) (fun k => Y k - T.forecast P k)) 0 ∧
      LimsupLE (avg (wmass T P W) (fun k => T.forecast P k - Y k)) 0 :=
  ⟨(subLin_up h hW hw (hne true) hY hreads).avg hdiv,
    (subLin_down h hW hw (hne false) hY hreads hmesh).avg hdiv⟩

/-- **The weighted lemma per episode**: with no hypothesis on the mass, the running averages of
the weighted realised mass times the error have `limsup ≤ 0`, in both directions. -/
theorem weighted_per_episode (h : T.Hyp P DP) (hW : ∀ k, (W k).rank ≤ T.d k)
    (hw : ∀ k, 0 ≤ (W k).denote P ∧ (W k).denote P ≤ 1)
    (hne : ∀ up, WNoExploit T W hW P DP up)
    {Y : ℕ → ℝ} (hY : ∀ k, T.r k = true → 0 ≤ Y k ∧ Y k ≤ 1) (hreads : T.Reads Y)
    (hmesh : ∀ γ > 0, ∃ K : ℕ, ∀ k ≥ K, 1 / (T.mesh k : ℝ) ≤ γ) :
    LimsupLE (ravg fun k => wmass T P W k * (Y k - T.forecast P k)) 0 ∧
      LimsupLE (ravg fun k => wmass T P W k * (T.forecast P k - Y k)) 0 :=
  ⟨(subLin_up h hW hw (hne true) hY hreads).ravg (M_le_of_le_one (wmass_le_one hw)),
    (subLin_down h hW hw (hne false) hY hreads hmesh).ravg
      (M_le_of_le_one (wmass_le_one hw))⟩

end Lemma

/-! ## From weighted samples to sub-samples -/

/-- A sub-sample of positive density: from the running average to the average over it. -/
theorem savg_of_ravg {s : ℕ → Bool} {x : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (h : LimsupLE (ravg fun k => ι s k * x k) 0)
    (hden : ∃ N₀, ∀ n ≥ N₀, c * n ≤ cnt s n) : LimsupLE (savg s x) 0 := by
  intro γ hγ
  obtain ⟨N₁, h₁⟩ := h (γ * c) (mul_pos hγ hc)
  obtain ⟨N₂, h₂⟩ := hden
  refine ⟨max (max N₁ N₂) 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have ha := h₁ n (le_trans (le_max_left _ _) (le_of_max_le_left hn))
  have hb := h₂ n (le_trans (le_max_right _ _) (le_of_max_le_left hn))
  have hcnt : 0 < cnt s n := lt_of_lt_of_le (mul_pos hc hnpos) hb
  have ha' : (∑ k ∈ Finset.range n, ι s k * x k) / (n : ℝ) ≤ 0 + γ * c := ha
  rw [div_le_iff₀ hnpos] at ha'
  rw [savg_def, div_le_iff₀ hcnt]
  nlinarith [mul_le_mul_of_nonneg_left hb hγ.le]

theorem div_of_density {s : ℕ → Bool} {c : ℝ} (hc : 0 < c)
    (h : ∃ N₀, ∀ n ≥ N₀, c * n ≤ cnt s n) : ∀ C : ℝ, ∃ N₀, ∀ n ≥ N₀, C ≤ cnt s n := by
  obtain ⟨N₀, hN₀⟩ := h
  intro C
  refine ⟨max N₀ ⌈C / c⌉₊, fun n hn => ?_⟩
  have h1 := hN₀ n (le_of_max_le_left hn)
  have h2 : C / c ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_right hn)
  have h3 : C ≤ n * c := (div_le_iff₀ hc).1 h2
  linarith

/-- **Calibration on a sub-sample from weighted calibration and a transfer.**  `μ` the weighted
realised mass, `sE` the sub-sample: if the running averages of `μ k · x k` and of
`(ι sE k − μ k) · x k` have `limsup ≤ 0` and the sub-sample has positive density, the average of
`x` over the sub-sample has `limsup ≤ 0`. -/
theorem cal_of_weighted {sE : ℕ → Bool} {μ x : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hw : LimsupLE (ravg fun k => μ k * x k) 0)
    (ht : LimsupLE (ravg fun k => (ι sE k - μ k) * x k) 0)
    (hden : ∃ N₀, ∀ n ≥ N₀, c * n ≤ cnt sE n) : LimsupLE (savg sE x) 0 := by
  have h := hw.add ht
  rw [add_zero] at h
  refine savg_of_ravg hc (LimsupLE.of_le (fun n => le_of_eq ?_) h) hden
  rw [← ravg_add]
  exact ravg_congr (fun k => by ring) n

/-! ## The adviser who mixes exploration into his choice -/

/-- The complement of a weight. -/
def cw (W : ℕ → EF) (k : ℕ) : EF := eSub (EF.const 1) (W k)

theorem rank_cw {W : ℕ → EF} {d : ℕ → ℕ} (hW : ∀ k, (W k).rank ≤ d k) (k : ℕ) :
    (cw W k).rank ≤ d k :=
  rk_sub (rk_const _ _) (hW k)

theorem den_cw (W : ℕ → EF) (P : History) (k : ℕ) :
    (cw W k).denote P = 1 - (W k).denote P := by
  simp [cw, d_sub, d_const]

/-- **An adviser with one estimate per plan, who mixes exploration into his choice.**  Plans `A`;
every episode executes the plan put forward, `a k`.  `E k`: episode `k` is an exploration
episode, the plan having been drawn uniformly; otherwise it is ordinary, the plan having been
drawn from his own choice distribution.  One family of called-off bets on the normalised score
per plan, `b x`, conditioned on "the plan put forward is `x`"; a weight `w x k`, a feature of the
prices of the forecast day with value `θ x k ∈ [0, 1]` on his market: the chance, given the
prices and that `x` is put forward, that the episode is an exploration.  The fields say what the
record and the market are asked to satisfy, among them that no test trader weighted by `w x`, on
the upper side, or by its complement, on the lower side, exploits the market. -/
structure MixedExplorer (A : Type*) [Fintype A] [DecidableEq A] where
  /-- the penalty `λ` -/
  lam : ℝ
  lam_gt : 1 < lam
  /-- the lower end of her evaluation's range is `−δ` -/
  δ : ℝ
  δ_nonneg : 0 ≤ δ
  /-- the bound on violations in one episode -/
  Nmax : ℕ
  /-- episode `k` is an exploration episode -/
  E : ℕ → Bool
  /-- her evaluation of episode `k` -/
  V : ℕ → ℝ
  /-- violations of her authority in episode `k` -/
  N : ℕ → ℕ
  V_le_one : ∀ k, V k ≤ 1
  V_ge : ∀ k, -δ ≤ V k
  N_le : ∀ k, N k ≤ Nmax
  /-- the plan put forward, and executed, in episode `k` -/
  a : ℕ → A
  /-- the choice tolerance -/
  ε : ℕ → ℝ
  /-- his market -/
  mkt : History
  /-- his deductive process: the logic and the revealed record -/
  DP : DeductiveProcess
  /-- the score bets, one family per plan -/
  b : A → TBet
  b_r : ∀ x k, (b x).r k = true ↔ a k = x
  b_reads : ∀ x, (b x).Reads
    (fun k => (V k - lam * N k + (δ + lam * Nmax)) / (1 + δ + lam * Nmax))
  hb : ∀ x, (b x).Hyp mkt DP
  mesh_b : ∀ γ > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ x, 1 / ((b x).mesh k : ℝ) ≤ γ
  /-- the weight of plan `x` at episode `k`, a feature of the day's prices -/
  w : A → ℕ → EF
  w_rank : ∀ x k, (w x k).rank ≤ (b x).d k
  /-- the exploration odds of plan `x` at episode `k` -/
  θ : A → ℕ → ℝ
  /-- the weight's value on his market is the exploration odds -/
  w_den : ∀ x k, (w x k).denote mkt = θ x k
  θ_mem : ∀ x k, 0 ≤ θ x k ∧ θ x k ≤ 1
  /-- **No test trader weighted by the exploration odds exploits his market**, upper side. -/
  neE : ∀ x, WNoExploit (b x) (w x) (w_rank x) mkt DP true
  /-- **Nor does one weighted by the complement**, lower side. -/
  neO : ∀ y, WNoExploit (b y) (cw (w y)) (rank_cw (w_rank y)) mkt DP false

namespace MixedExplorer

variable {A : Type*} [Fintype A] [DecidableEq A] (X : MixedExplorer A)

/-- The width of the score's range. -/
noncomputable def c0 : ℝ := 1 + X.δ + X.lam * X.Nmax

/-- The offset of the score's range. -/
noncomputable def off : ℝ := X.δ + X.lam * X.Nmax

/-- The realised score `S k = V k − λ N k`. -/
noncomputable def S (k : ℕ) : ℝ := X.V k - X.lam * X.N k

/-- The score normalised to `[0, 1]`. -/
noncomputable def Stilde (k : ℕ) : ℝ := (X.V k - X.lam * X.N k + X.off) / X.c0

theorem off_nonneg : 0 ≤ X.off := by
  have h1 : (0 : ℝ) ≤ (X.Nmax : ℝ) := Nat.cast_nonneg _
  have h2 := X.lam_gt
  have h3 := X.δ_nonneg
  unfold off
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ X.lam) h1]

theorem c0_eq : X.c0 = 1 + X.off := by
  unfold c0 off
  ring

theorem c0_pos : 0 < X.c0 := by
  rw [X.c0_eq]
  linarith [X.off_nonneg]

/-- The score lies in `[−off, 1]`, an interval of width `c0`. -/
theorem S_range (k : ℕ) : -X.off ≤ X.S k ∧ X.S k ≤ 1 := by
  have hN : (X.N k : ℝ) ≤ (X.Nmax : ℝ) := by exact_mod_cast X.N_le k
  have hN0 : (0 : ℝ) ≤ (X.N k : ℝ) := Nat.cast_nonneg _
  have hl : (0 : ℝ) ≤ X.lam := by linarith [X.lam_gt]
  have h1 := mul_le_mul_of_nonneg_left hN hl
  have h2 := mul_nonneg hl hN0
  have hV := X.V_le_one k
  have hV' := X.V_ge k
  unfold S off
  constructor <;> linarith

theorem S_eq (k : ℕ) : X.S k = X.c0 * X.Stilde k - X.off := by
  have hc := X.c0_pos.ne'
  unfold S Stilde
  field_simp
  ring

theorem Stilde_mem (k : ℕ) : 0 ≤ X.Stilde k ∧ X.Stilde k ≤ 1 := by
  have hc := X.c0_pos
  have hS := X.S_range k
  have e : X.Stilde k = (X.S k + X.off) / X.c0 := rfl
  rw [e]
  constructor
  · exact div_nonneg (by linarith) hc.le
  · rw [div_le_one hc, X.c0_eq]
    linarith

/-- **His estimate** of the score of plan `x`: the forecast conditioned on "the plan put forward
is `x`", rescaled. -/
noncomputable def g (k : ℕ) (x : A) : ℝ := X.c0 * (X.b x).forecast X.mkt k - X.off

/-- The occasions on which plan `x` is put forward. -/
def Q (x : A) (k : ℕ) : Bool := decide (X.a k = x)

/-- The exploration occasions of plan `x`. -/
def Ex (x : A) (k : ℕ) : Bool := X.E k && decide (X.a k = x)

/-- The ordinary episodes. -/
def O (k : ℕ) : Bool := !X.E k

/-- The own-choice occasions of plan `y`. -/
def Oy (y : A) (k : ℕ) : Bool := X.O k && decide (X.a k = y)

/-- Every episode: the plan put forward is executed in each. -/
def all (_ : MixedExplorer A) : ℕ → Bool := fun _ => true

theorem Oy_iff (y : A) (k : ℕ) : X.Oy y k = true ↔ (X.O k = true ∧ X.a k = y) := by
  simp [Oy]

theorem ι_r (x : A) (k : ℕ) : ι (X.b x).r k = ι (X.Q x) k := by
  by_cases h : X.a k = x
  · rw [ι_of_true ((X.b_r x k).2 h), ι_of_true (by simp [Q, h])]
  · have h1 : (X.b x).r k = false := by
      cases hr : (X.b x).r k with
      | false => rfl
      | true => exact absurd ((X.b_r x k).1 hr) h
    rw [ι_of_false h1, ι_of_false (by simp [Q, h])]

theorem ι_Oy (y : A) (k : ℕ) : ι (X.Oy y) k = ι (X.Q y) k - ι (X.Ex y) k := by
  simp only [ι, Oy, Q, Ex, O]
  by_cases h : X.a k = y <;> rcases Bool.eq_false_or_eq_true (X.E k) with hE | hE <;>
    simp [h, hE]

/-- **The choice is within the tolerance of the best**, at every ordinary episode: what the
support of his choice distribution gives. -/
def Sup : Prop :=
  ∀ k, X.O k = true → ∀ x, X.g k x ≤ X.g k (X.a k) + X.ε k

/-- **The transfer for plan `y`**: the running average of the score less his estimate, weighted
by the exploration indicator less the exploration odds on the occasions `y` is put forward, has
`limsup ≤ 0`. -/
def Transfer (y : A) : Prop :=
  LimsupLE (ravg fun k => (ι (X.Ex y) k - X.θ y k * ι (X.Q y) k) * (X.S k - X.g k y)) 0

/-- **Balance of his estimate of `x`** between the exploration occasions of `x` and the ordinary
episodes. -/
def Balance (x : A) : Prop :=
  ∀ γ > 0, ∃ N₀, ∀ n ≥ N₀,
    |savg (X.Ex x) (fun k => X.g k x) n - savg X.O (fun k => X.g k x) n| ≤ γ

/-- The share of episodes that are not ordinary. -/
noncomputable def rho (n : ℕ) : ℝ := 1 - cnt X.O n / cnt X.all n

theorem limsup_of_balance {x : A} (h : X.Balance x) :
    LimsupLE (fun n => savg (X.Ex x) (fun k => X.g k x) n
      - savg X.O (fun k => X.g k x) n) 0 := by
  intro γ hγ
  obtain ⟨N₀, hN₀⟩ := h γ hγ
  refine ⟨N₀, fun n hn => ?_⟩
  have h1 := hN₀ n hn
  have h2 := le_abs_self
    (savg (X.Ex x) (fun k => X.g k x) n - savg X.O (fun k => X.g k x) n)
  linarith

/-- **Weighted calibration, upper side**: per episode, the exploration odds times the score less
his estimate of `x`, on the occasions `x` is put forward. -/
theorem wcal (x : A) :
    LimsupLE (ravg fun k => X.θ x k * ι (X.Q x) k * (X.S k - X.g k x)) 0 := by
  have hw : ∀ k, 0 ≤ (X.w x k).denote X.mkt ∧ (X.w x k).denote X.mkt ≤ 1 := fun k => by
    rw [X.w_den]
    exact X.θ_mem x k
  have h1 := (subLin_up (X.hb x) (X.w_rank x) hw (X.neE x) (fun k _ => X.Stilde_mem k)
    (X.b_reads x)).ravg (M_le_of_le_one (wmass_le_one hw))
  have h2 := limsupLE_const_mul X.c0_pos.le h1
  rw [mul_zero] at h2
  refine LimsupLE.of_le (fun n => le_of_eq ?_) h2
  rw [← ravg_const_mul]
  refine ravg_congr (fun k => ?_) n
  unfold wmass
  rw [X.w_den, X.ι_r, X.S_eq]
  unfold g
  ring

/-- **Weighted calibration, lower side**: per episode, the complement of the exploration odds
times his estimate of `y` less the score, on the occasions `y` is put forward. -/
theorem wown (y : A) :
    LimsupLE (ravg fun k => (1 - X.θ y k) * ι (X.Q y) k * (X.g k y - X.S k)) 0 := by
  have hw : ∀ k, 0 ≤ (cw (X.w y) k).denote X.mkt ∧ (cw (X.w y) k).denote X.mkt ≤ 1 :=
    fun k => by
      rw [den_cw, X.w_den]
      constructor <;> linarith [(X.θ_mem y k).1, (X.θ_mem y k).2]
  have h1 := (subLin_down (X.hb y) (rank_cw (X.w_rank y)) hw (X.neO y)
    (fun k _ => X.Stilde_mem k) (X.b_reads y) (fun γ hγ => by
      obtain ⟨K, hK⟩ := X.mesh_b γ hγ
      exact ⟨K, fun k hk => hK k hk y⟩)).ravg (M_le_of_le_one (wmass_le_one hw))
  have h2 := limsupLE_const_mul X.c0_pos.le h1
  rw [mul_zero] at h2
  refine LimsupLE.of_le (fun n => le_of_eq ?_) h2
  rw [← ravg_const_mul]
  refine ravg_congr (fun k => ?_) n
  unfold wmass
  rw [den_cw, X.w_den, X.ι_r, X.S_eq]
  unfold g
  ring

/-- **Calibration on the exploration occasions of `x`**, from the weighted calibration and the
transfer. -/
theorem cal (x : A) (ht : X.Transfer x) {c : ℝ} (hc : 0 < c)
    (hden : ∃ N₀, ∀ n ≥ N₀, c * n ≤ cnt (X.Ex x) n) :
    LimsupLE (savg (X.Ex x) fun k => X.S k - X.g k x) 0 :=
  cal_of_weighted hc
    (LimsupLE.of_le (fun n => le_of_eq (ravg_congr (fun k => by ring) n)) (X.wcal x)) ht hden

/-- **Calibration of his estimate of his choice on the ordinary episodes**, from the weighted
calibrations and the transfers of all plans.  A plan seldom chosen contributes nothing in the
limit. -/
theorem own (ht : ∀ y, X.Transfer y) {c : ℝ} (hc : 0 < c)
    (hden : ∃ N₀, ∀ n ≥ N₀, c * n ≤ cnt X.O n) :
    LimsupLE (savg X.O fun k => X.g k (X.a k) - X.S k) 0 := by
  have hy : ∀ y, LimsupLE (ravg fun k => ι (X.Oy y) k * (X.g k y - X.S k)) 0 := by
    intro y
    have h := (X.wown y).add (ht y)
    rw [add_zero] at h
    refine LimsupLE.of_le (fun n => le_of_eq ?_) h
    rw [← ravg_add]
    refine ravg_congr (fun k => ?_) n
    rw [X.ι_Oy]
    ring
  have hs := limsupLE_sum_zero Finset.univ (fun _ : A => (1 : ℝ))
    (fun y n => ravg (fun k => ι (X.Oy y) k * (X.g k y - X.S k)) n) (fun _ => zero_le_one) hy
  refine savg_of_ravg hc (LimsupLE.of_le (fun n => le_of_eq ?_) hs) hden
  simp only [one_mul]
  rw [← ravg_sum]
  refine ravg_congr (fun k => ?_) n
  rw [← sum_ι_menu (r := X.Oy) (s := X.O) (a := X.a) X.Oy_iff k, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hyk : X.Oy y k = true
  · rw [((X.Oy_iff y k).1 hyk).2]
  · have hf : X.Oy y k = false := by simpa using hyk
    rw [ι_of_false hf, zero_mul, zero_mul]

/-- **Usefulness with one estimate, on samples.**  For every plan `x`: if his choice is within
the tolerance of the best at ordinary episodes, the transfers hold for all plans, his estimate of
`x` is balanced between the exploration occasions of `x` and the ordinary episodes, and both have
positive density, then the average score over the exploration occasions of `x` exceeds the
average score over all episodes by at most `ε̄ + ρ̄ c0` in the limit: the choice tolerance, and
the share of episodes that are not ordinary times the width of the score's range.  No test, and
no hypothesis on which plans he chooses. -/
theorem useful (x : A) (hsup : X.Sup) (ht : ∀ y, X.Transfer y) (hbal : X.Balance x) {c : ℝ}
    (hc : 0 < c) (hdE : ∃ N₀, ∀ n ≥ N₀, c * n ≤ cnt (X.Ex x) n)
    (hdO : ∃ N₀, ∀ n ≥ N₀, c * n ≤ cnt X.O n)
    {εbar ρbar : ℝ} (hε : LimsupLE (savg X.O X.ε) εbar) (hρ : LimsupLE X.rho ρbar) :
    LimsupLE (fun n => savg (X.Ex x) X.S n - savg X.all X.S n) (εbar + ρbar * X.c0) := by
  have h := on_samples (sE := X.Ex x) (sO := X.O) (sP := X.all) (S := X.S)
    (gx := fun k => X.g k x) (go := fun k => X.g k (X.a k)) (ε := X.ε) (lo := -X.off)
    (hi := 1) (fun _ _ => rfl) (fun k _ => X.S_range k) (X.cal x (ht x) hc hdE)
    (X.limsup_of_balance hbal) (fun k hk => hsup k hk x) (X.own ht hc hdO)
    (div_of_density hc hdO) hε hρ (by linarith [X.off_nonneg])
  have e : (1 : ℝ) - -X.off = X.c0 := by
    rw [X.c0_eq]
    ring
  rwa [e] at h

end MixedExplorer

/-! ## The exploration odds as a feature of the day's prices -/

/-- The sum of the first `n` threshold forecasts of episode `k`, as a feature. -/
def eFcSum (T : TBet) (k : ℕ) : ℕ → EF
  | 0 => EF.const 0
  | t + 1 => EF.add ((T.bet t).eFc k) (eFcSum T k t)

/-- **The forecast as a feature** of the prices of the forecast day. -/
def eForecast (T : TBet) (k : ℕ) : EF :=
  EF.mul (EF.const (1 / (T.mesh k : ℚ))) (eFcSum T k (T.mesh k))

theorem den_eFcSum (T : TBet) (P : History) (k : ℕ) : ∀ n : ℕ,
    (eFcSum T k n).denote P = ∑ t ∈ Finset.range n, fc (T.a P k t) (T.b P k) (T.η k)
  | 0 => by simp [eFcSum, d_const]
  | n + 1 => by
      rw [Finset.sum_range_succ, ← den_eFcSum T P k n]
      simp only [eFcSum, d_add, Bet.den_eFc, TBet.bet_fc]
      ring

theorem den_eForecast (T : TBet) (P : History) (k : ℕ) :
    (eForecast T k).denote P = T.forecast P k := by
  unfold eForecast TBet.forecast
  rw [d_mul, d_const, den_eFcSum]
  push_cast
  rfl

theorem rank_eFcSum (T : TBet) (k : ℕ) : ∀ n : ℕ, (eFcSum T k n).rank ≤ T.d k
  | 0 => rk_const _ _
  | n + 1 => rk_add ((T.bet n).rank_eFc (le_refl _)) (rank_eFcSum T k n)

theorem rank_eForecast (T : TBet) (k : ℕ) : (eForecast T k).rank ≤ T.d k :=
  rk_mul (rk_const _ _) (rank_eFcSum T k _)

/-- **The unnormalised own-choice weight** of a plan with forecast `f`, the best forecast being
`top`, at tolerance `e`: `(f + e − top)₊`. -/
def eLead (e : ℚ) (f top : EF) : EF :=
  EF.max (EF.const 0) (eSub (EF.add f (EF.const e)) top)

theorem den_eLead (e : ℚ) (f top : EF) (P : History) :
    (eLead e f top).denote P = max 0 (f.denote P + (e : ℝ) - top.denote P) := by
  simp [eLead, d_sub, d_add, d_const]

theorem rank_eLead (e : ℚ) {f top : EF} {m : ℕ} (hf : f.rank ≤ m) (ht : top.rank ≤ m) :
    (eLead e f top).rank ≤ m :=
  rk_max (rk_const _ _) (rk_sub (rk_add hf (rk_const _ _)) ht)

/-- **The exploration odds as a feature**: `q₁ D / (q₁ D + q₂ n)`, with `n` the plan's
unnormalised own-choice weight, `D` the sum of these over the plans, `q₁` the chance of an
exploration of the plan and `q₂` the chance of an ordinary episode; the reciprocal is taken with
the floor `c`. -/
def eOdds (q₁ q₂ c : ℚ) (n D : EF) : EF :=
  EF.mul (EF.mul (EF.const q₁) D)
    (EF.mul (EF.const c⁻¹) (EF.safeRecip (EF.mul (EF.const c⁻¹)
      (EF.add (EF.mul (EF.const q₁) D) (EF.mul (EF.const q₂) n)))))

theorem den_eOdds {q₁ q₂ c : ℚ} (hc : 0 < c) {n D : EF} {P : History}
    (hden : (c : ℝ) ≤ q₁ * D.denote P + q₂ * n.denote P) :
    (eOdds q₁ q₂ c n D).denote P =
      q₁ * D.denote P / (q₁ * D.denote P + q₂ * n.denote P) := by
  have hc' : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  simp only [eOdds, d_mul, d_const, d_recip, d_add]
  rw [Rat.cast_inv, recip_floor hc', max_eq_left hden, div_eq_mul_inv]

theorem rank_eOdds (q₁ q₂ c : ℚ) {n D : EF} {m : ℕ} (hn : n.rank ≤ m) (hD : D.rank ≤ m) :
    (eOdds q₁ q₂ c n D).rank ≤ m :=
  rk_mul (rk_mul (rk_const _ _) hD)
    (rk_mul (rk_const _ _) (rk_recip (rk_mul (rk_const _ _)
      (rk_add (rk_mul (rk_const _ _) hD) (rk_mul (rk_const _ _) hn)))))

/-! ## When no weighted test trader exploits: realised gains that vanish -/

section Flat

variable {T : TBet} {P : History} {DP : DeductiveProcess}

theorem acct_rgain_le_two (h : T.Hyp P DP)
    (hle : ∀ k, T.b P k ≤ 1 ∧ ∀ t, t < T.mesh k → T.a P k t ≤ 1) (up : Bool) (j k : ℕ) :
    (T.acct up j).rgain P k ≤ 2 := by
  show rval P (T.d k) ((T.acct up j).unit k) ≤ 2
  by_cases hkj : k % (T.lag + 1) = j
  · rw [T.acct_unit_pos hkj, T.rval_units]
    refine avg_le (T.mesh_pos k) (fun t ht => ?_)
    exact gain_le_two up (T.ηr_pos k) ((h.price_nonneg k).2 t ht) ((hle k).2 t ht)
      (h.price_nonneg k).1 (hle k).1 (mul_nonneg (qi_nonneg _) (qi_nonneg _))
      (by nlinarith [qi_nonneg (T.r k), qi_le_one (T.r k), qi_nonneg (T.y k t),
        qi_le_one (T.y k t)]) (qi_nonneg _) (qi_le_one _)
  · rw [T.acct_unit_neg hkj, rval_nil]
    norm_num

theorem acct_G_le_two (h : T.Hyp P DP)
    (hle : ∀ k, T.b P k ≤ 1 ∧ ∀ t, t < T.mesh k → T.a P k t ≤ 1) (up : Bool) (j k : ℕ)
    (v : PCWorld) : (T.acct up j).G P k v.payout ≤ 2 := by
  show lval P (T.d k) v.payout ((T.acct up j).unit k) ≤ 2
  by_cases hkj : k % (T.lag + 1) = j
  · rw [T.acct_unit_pos hkj, T.lval_units]
    refine avg_le (T.mesh_pos k) (fun t ht => ?_)
    exact gain_le_two up (T.ηr_pos k) ((h.price_nonneg k).2 t ht) ((hle k).2 t ht)
      (h.price_nonneg k).1 (hle k).1 (payout_mem_Icc v _).1 (payout_mem_Icc v _).2
      (payout_mem_Icc v _).1 (payout_mem_Icc v _).2
  · rw [T.acct_unit_neg hkj, lval_nil]
    norm_num

/-- **If from some episode on every threshold's called-off trade has realised gain zero, and
prices are at most `1`, no weighted account trader exploits the market**, whatever the weight
in `[0, 1]`. -/
theorem wacct_not_exploits_of_flat (h : T.Hyp P DP) {W : ℕ → EF}
    (hW : ∀ k, (W k).rank ≤ T.d k) (hw : ∀ k, 0 ≤ (W k).denote P ∧ (W k).denote P ≤ 1)
    (hle : ∀ k, T.b P k ≤ 1 ∧ ∀ t, t < T.mesh k → T.a P k t ≤ 1) (K : ℕ)
    (hflat : ∀ k, K ≤ k → ∀ t, t < T.mesh k →
      (((qi (T.r k) : ℚ) : ℝ) * ((qi (T.y k t) : ℚ) : ℝ) - T.a P k t) -
        fc (T.a P k t) (T.b P k) (T.η k) * (((qi (T.r k) : ℚ) : ℝ) - T.b P k) = 0)
    (up : Bool) {j : ℕ} (hj : j < T.lag + 1) {ε : ℚ} (hε : 0 < ε) (hε' : ε ≤ 1 / 6) :
    ¬ ((wacct (T.acct up j) W hW).trader ε).Exploits P DP := by
  refine (hyp_wacct (h.acctHyp up hj) hW hw).not_exploits_of_flat hε hε' K (fun k hk => ?_)
    (fun k => ?_) (fun k v => ?_)
  · rw [wacct_rgain]
    have e : (T.acct up j).rgain P k = 0 := by
      show rval P (T.d k) ((T.acct up j).unit k) = 0
      by_cases hkj : k % (T.lag + 1) = j
      · rw [T.acct_unit_pos hkj, T.rval_units,
          Finset.sum_eq_zero (fun t ht =>
            gain_eq_zero up (hflat k hk t (Finset.mem_range.1 ht))), mul_zero]
      · rw [T.acct_unit_neg hkj, rval_nil]
    rw [e, mul_zero]
  · rw [wacct_rgain]
    have h1 := acct_rgain_le_two h hle up j k
    obtain ⟨h0, h1'⟩ := hw k
    nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)]
  · rw [wacct_G]
    have h1 := acct_G_le_two h hle up j k v
    obtain ⟨h0, h1'⟩ := hw k
    nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)]

end Flat

/-- A sequence that vanishes from episode `1` on has running averages with `limsup ≤ 0`. -/
theorem ravg_of_zero_after {u : ℕ → ℝ} (h : ∀ k, 1 ≤ k → u k = 0) : LimsupLE (ravg u) 0 := by
  intro γ hγ
  refine ⟨max 1 ⌈u 0 / γ⌉₊, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_left hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hsum : ∑ k ∈ Finset.range n, u k = u 0 :=
    Finset.sum_eq_single 0 (fun k _ hk => h k (Nat.pos_of_ne_zero hk))
      (fun h0 => absurd (Finset.mem_range.2 (by omega)) h0)
  have h1 : u 0 / γ ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_right hn)
  have h2 : u 0 ≤ n * γ := (div_le_iff₀ hγ).1 h1
  show (∑ k ∈ Finset.range n, u k) / (n : ℝ) ≤ 0 + γ
  rw [hsum, div_le_iff₀ hnpos]
  linarith

/-- A sample holding every third episode has density at least `1/4` from episode `16` on. -/
theorem density_period {s : ℕ → Bool} {c : ℕ} (hc : c ≤ 2) (hs : ∀ m, s (3 * m + c) = true) :
    ∃ N₀, ∀ n ≥ N₀, (1 / 4 : ℝ) * n ≤ cnt s n := by
  refine ⟨16, fun n hn => ?_⟩
  have hj : 3 * ((n - c) / 3) + c ≤ n := by omega
  have hj' : n ≤ 3 * ((n - c) / 3) + 4 := by omega
  have h1 := Wit.cnt_period hs ((n - c) / 3)
  have h2 := Witness.cnt_mono s hj
  have hjr : (n : ℝ) ≤ 3 * (((n - c) / 3 : ℕ) : ℝ) + 4 := by exact_mod_cast hj'
  have hn' : (16 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-! ## A witness with learning and a weight that is not constant

Plans `true` and `false`.  Episodes run in threes: an exploration of `true`, an exploration of
`false`, an ordinary episode on `true`.  The score is `1/2` when `true` runs and `0` when `false`
runs; no violation occurs.  The market and the deductive process are those of
`CalledOffLearner.Wit`, whose atom "a sampled R-start" is read here as "the plan put forward is
`false`".  The exploration is of each plan with chance `1/3`, the choice tolerance is `1/4`, and
the weight is the exploration odds computed from the day's forecasts of the two plans. -/

namespace WWit

/-- The exploration episodes. -/
def sE (k : ℕ) : Bool := decide (k % 3 ≠ 2)

/-- Her evaluation: `0` when `false` runs, `1/2` when `true` runs. -/
noncomputable def V (k : ℕ) : ℝ := if k % 3 = 1 then 0 else 1 / 2

/-- The score bets: plan `true` conditioned on "the plan put forward is not `false`", plan
`false` on "the plan put forward is `false`", its score being `0`. -/
def b : Bool → TBet
  | true => Wit.fam (fun k => ∼(Wit.atR k)) Wit.thrS Wit.sP
  | false => UWit.famZ Wit.atR Wit.sR

theorem hypF : (UWit.famZ Wit.atR Wit.sR).Hyp Wit.market Wit.process :=
  UWit.famZ_hyp (fun k v hv => by
    rw [Wit.cons_R hv (le_refl _)]
    simp [Wit.sR])

theorem hb : ∀ x, (b x).Hyp Wit.market Wit.process
  | true => Wit.okS.hyp
  | false => hypF

theorem market_notR (k : ℕ) : 1 / 2 ≤ Wit.market k (∼(Wit.atR k)) := by
  have h : ¬ ((Wit.u₁ k).Holds (Wit.atR k) ∧ (Wit.u₂ k).Holds (Wit.atR k)) := fun ⟨h1, h2⟩ => by
    have := (Wit.u1_R k).1 h1
    have := (Wit.u2_R k).1 h2
    omega
  unfold Wit.market
  by_cases h1 : (Wit.u₁ k).Holds (Wit.atR k) <;> by_cases h2 : (Wit.u₂ k).Holds (Wit.atR k)
  · exact absurd ⟨h1, h2⟩ h
  · norm_num [PCWorld.payout, PCWorld.holds_neg, h1, h2]
  · norm_num [PCWorld.payout, PCWorld.holds_neg, h1, h2]
  · norm_num [PCWorld.payout, PCWorld.holds_neg, h1, h2]

/-- With the condition priced at least at the floor, the forecast of the score is `1/2` from day
`1` on. -/
theorem forecast_half_of_floor {ψ : ℕ → Sentence} (r : ℕ → Bool) {k : ℕ} (hk : 1 ≤ k)
    (hb : ((((1 / 2 : ℚ)) ^ (k + 1) : ℚ) : ℝ) ≤ Wit.market k (ψ k)) :
    (Wit.fam ψ Wit.thrS r).forecast Wit.market k = 1 / 2 := by
  have h1 : (Wit.u₁ k).Holds (Wit.atH k) := by
    rw [Wit.u1_eq hk]
    exact Wit.w1_H k
  have h2 : (Wit.u₂ k).Holds (Wit.atH k) := by
    rw [Wit.u2_eq hk]
    exact Wit.w2_H k
  have hfc : ∀ t, fc ((Wit.fam ψ Wit.thrS r).a Wit.market k t)
      ((Wit.fam ψ Wit.thrS r).b Wit.market k) ((Wit.fam ψ Wit.thrS r).η k) =
        ((qi (Wit.yy k t) : ℚ) : ℝ) := by
    intro t
    have ha : (Wit.fam ψ Wit.thrS r).a Wit.market k t =
        (Wit.fam ψ Wit.thrS r).b Wit.market k * ((qi (Wit.yy k t) : ℚ) : ℝ) := by
      show Wit.market k (Wit.thrS k t ⋏ ψ k) = Wit.market k (ψ k) * _
      unfold Wit.market
      rw [Bet.payout_and, Bet.payout_and, payout_of_iff (Wit.thrS_iff h1 t),
        payout_of_iff (Wit.thrS_iff h2 t)]
      ring
    exact Wit.fc_ratio ha hb ((Wit.fam ψ Wit.thrS r).ηr_pos k) (qi_le_one _)
  have e : (Wit.fam ψ Wit.thrS r).forecast Wit.market k = (Wit.fam ψ Wit.thrS r).Ym k := by
    unfold TBet.forecast TBet.Ym
    rw [Finset.sum_congr rfl (fun t _ => hfc t)]
    rfl
  rw [e]
  exact Wit.Ym_half _ _ _ k

theorem fT0 : (b true).forecast Wit.market 0 = 0 := Wit.early_wrong.1

theorem fT {k : ℕ} (hk : 1 ≤ k) : (b true).forecast Wit.market k = 1 / 2 :=
  forecast_half_of_floor Wit.sP hk ((Wit.eta_le_half k).trans (market_notR k))

theorem fF (k : ℕ) : (b false).forecast Wit.market k = 0 := UWit.famZ_forecast _ _ k

theorem rank_F (y : Bool) (k : ℕ) : (eForecast (b y) k).rank ≤ k := by
  cases y <;> exact rank_eForecast _ k

/-- The best of the two forecasts, as a feature. -/
def top (k : ℕ) : EF := EF.max (eForecast (b true) k) (eForecast (b false) k)

/-- The unnormalised own-choice weight of a plan at tolerance `1/4`, as a feature. -/
def lead (y : Bool) (k : ℕ) : EF := eLead (1 / 4) (eForecast (b y) k) (top k)

/-- **The weight**: the exploration odds of a plan, with each plan explored with chance `1/3` and
an ordinary episode with chance `1/3`, as a feature of the day's prices. -/
def w (x : Bool) (k : ℕ) : EF :=
  eOdds (1 / 3) (1 / 3) (1 / 12) (lead x k) (EF.add (lead true k) (lead false k))

/-- The exploration odds: `2/3` on day `0`, when his two estimates are equal; afterwards `1/2`
for `true`, his choice, and `1` for `false`, which he never chooses. -/
noncomputable def θ (x : Bool) (k : ℕ) : ℝ :=
  if k = 0 then 2 / 3 else if x = true then 1 / 2 else 1

theorem rank_lead (y : Bool) (k : ℕ) : (lead y k).rank ≤ k :=
  rank_eLead _ (rank_F y k) (rk_max (rank_F true k) (rank_F false k))

theorem rank_w (x : Bool) (k : ℕ) : (w x k).rank ≤ (b x).d k := by
  have h : (w x k).rank ≤ k :=
    rank_eOdds _ _ _ (rank_lead x k) (rk_add (rank_lead true k) (rank_lead false k))
  cases x <;> exact h

theorem den_lead (y : Bool) (k : ℕ) :
    (lead y k).denote Wit.market = max 0 ((b y).forecast Wit.market k + 1 / 4 -
      max ((b true).forecast Wit.market k) ((b false).forecast Wit.market k)) := by
  unfold lead top
  rw [den_eLead, d_max, den_eForecast, den_eForecast, den_eForecast]
  norm_num

theorem lead0 (y : Bool) : (lead y 0).denote Wit.market = 1 / 4 := by
  cases y <;>
  · rw [den_lead, fT0, fF, max_self, max_eq_right (by norm_num)]
    norm_num

theorem leadT {k : ℕ} (hk : 1 ≤ k) : (lead true k).denote Wit.market = 1 / 4 := by
  rw [den_lead, fT hk, fF, max_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2),
    max_eq_right (by norm_num)]
  norm_num

theorem leadF {k : ℕ} (hk : 1 ≤ k) : (lead false k).denote Wit.market = 0 := by
  rw [den_lead, fT hk, fF, max_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2),
    max_eq_left (by norm_num)]

/-- **The weight's value is the exploration odds.** -/
theorem w_den (x : Bool) (k : ℕ) : (w x k).denote Wit.market = θ x k := by
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · subst h0
    have e : (w x 0).denote Wit.market = (2 / 3 : ℝ) := by
      unfold w
      rw [den_eOdds (by norm_num) (by
        simp only [d_add, lead0]
        norm_num)]
      simp only [d_add, lead0]
      norm_num
    rw [e]
    simp [θ]
  · have hk : k ≠ 0 := by omega
    cases x
    · unfold w
      rw [den_eOdds (by norm_num) (by
        simp only [d_add, leadT h0, leadF h0]
        norm_num)]
      simp only [d_add, leadT h0, leadF h0]
      simp [θ, hk]
    · unfold w
      rw [den_eOdds (by norm_num) (by
        simp only [d_add, leadT h0, leadF h0]
        norm_num)]
      simp only [d_add, leadT h0, leadF h0]
      simp [θ, hk]
      norm_num

theorem θ_mem (x : Bool) (k : ℕ) : 0 ≤ θ x k ∧ θ x k ≤ 1 := by
  unfold θ
  split_ifs <;> constructor <;> norm_num

theorem hw (x : Bool) (k : ℕ) :
    0 ≤ (w x k).denote Wit.market ∧ (w x k).denote Wit.market ≤ 1 := by
  rw [w_den]
  exact θ_mem x k

theorem hcw (x : Bool) (k : ℕ) :
    0 ≤ (cw (w x) k).denote Wit.market ∧ (cw (w x) k).denote Wit.market ≤ 1 := by
  rw [den_cw, w_den]
  constructor <;> linarith [(θ_mem x k).1, (θ_mem x k).2]

/-- No weighted test trader exploits the witness's market, whatever the weight in `[0, 1]`. -/
theorem ne_w (x : Bool) (W : ℕ → EF) (hW : ∀ k, (W k).rank ≤ (b x).d k)
    (hw : ∀ k, 0 ≤ (W k).denote Wit.market ∧ (W k).denote Wit.market ≤ 1) (up : Bool) :
    WNoExploit (b x) W hW Wit.market Wit.process up := by
  intro j hj ε hε hε'
  cases x
  · exact wacct_not_exploits_of_flat (T := UWit.famZ Wit.atR Wit.sR) hypF hW hw
      (fun _ => ⟨(Wit.market_mem _ _).2, fun _ _ => (Wit.market_mem _ _).2⟩) 0
      (fun k _ t _ => by
        have hy : (UWit.famZ Wit.atR Wit.sR).y k t = false := rfl
        rw [UWit.famZ_a, hy, Wit.fc_zero]
        simp [qi]) up hj hε hε'
  · exact wacct_not_exploits_of_flat (T := Wit.fam (fun k => ∼(Wit.atR k)) Wit.thrS Wit.sP)
      Wit.okS.hyp hW hw
      (fun _ => ⟨(Wit.market_mem _ _).2, fun _ _ => (Wit.market_mem _ _).2⟩) 1
      (fun _ hk t _ => Wit.okS.flat hk t) up hj hε hε'

/-- **The witness**: an adviser with one estimate per plan who mixes exploration into his choice,
over the record and the market described above. -/
noncomputable def mixed : MixedExplorer Bool where
  lam := 2
  lam_gt := by norm_num
  δ := 0
  δ_nonneg := le_refl _
  Nmax := 0
  E := sE
  V := V
  N := fun _ => 0
  V_le_one := fun k => by
    unfold V
    split_ifs <;> norm_num
  V_ge := fun k => by
    unfold V
    split_ifs <;> norm_num
  N_le := fun _ => le_refl _
  a := Wit.sP
  ε := fun _ => 1 / 4
  mkt := Wit.market
  DP := Wit.process
  b := b
  b_r := fun x k => by
    cases x
    · show Wit.sR k = true ↔ Wit.sP k = false
      simp [Wit.sR, Wit.sP]
    · exact Iff.rfl
  b_reads := fun x => by
    cases x
    · refine UWit.famZ_reads _ _ _ (fun k hk => ?_)
      have hk' : k % 3 = 1 := by simpa [Wit.sR] using hk
      simp [V, hk']
    · refine UWit.reads_half_on _ _ _ _ (fun k hk => ?_)
      have hk' : k % 3 ≠ 1 := by simpa [Wit.sP] using hk
      simp [V, hk']
  hb := hb
  mesh_b := fun γ hγ => by
    obtain ⟨K, hK⟩ := Wit.mesh_small γ hγ
    exact ⟨K, fun k hk x => by cases x <;> exact hK k hk⟩
  w := w
  w_rank := rank_w
  θ := θ
  w_den := w_den
  θ_mem := θ_mem
  neE := fun x => ne_w x (w x) (rank_w x) (hw x) true
  neO := fun y => ne_w y (cw (w y)) (rank_cw (rank_w y)) (hcw y) false

theorem c0_eq : mixed.c0 = 1 := by
  show (1 : ℝ) + 0 + 2 * ((0 : ℕ) : ℝ) = 1
  norm_num

theorem off_eq : mixed.off = 0 := by
  show (0 : ℝ) + 2 * ((0 : ℕ) : ℝ) = 0
  norm_num

theorem S_eq (k : ℕ) : mixed.S k = V k := by
  show V k - 2 * ((0 : ℕ) : ℝ) = V k
  norm_num

theorem ex_iff (k : ℕ) : mixed.Ex true k = true ↔ k % 3 = 0 := by
  show (sE k && decide (Wit.sP k = true)) = true ↔ k % 3 = 0
  simp only [sE, Wit.sP, Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem o_iff (k : ℕ) : mixed.O k = true ↔ k % 3 = 2 := by
  show (!sE k) = true ↔ k % 3 = 2
  simp [sE]

/-- From episode `1` on his estimate of `true` is `1/2`. -/
theorem g_true {k : ℕ} (hk : 1 ≤ k) : mixed.g k true = 1 / 2 := by
  show mixed.c0 * (b true).forecast Wit.market k - mixed.off = 1 / 2
  rw [fT hk, c0_eq, off_eq]
  norm_num

/-- His estimate of `false` is `0`. -/
theorem g_false (k : ℕ) : mixed.g k false = 0 := by
  show mixed.c0 * (b false).forecast Wit.market k - mixed.off = 0
  rw [fF, c0_eq, off_eq]
  norm_num

/-- **Learning on the witness**: on day `0`, an exploration of `true`, his estimate of `true` is
`0` and the score is `1/2`. -/
theorem early_wrong :
    mixed.g 0 true = 0 ∧ mixed.S 0 = 1 / 2 ∧ mixed.Ex true 0 = true := by
  refine ⟨?_, ?_, (ex_iff 0).2 rfl⟩
  · show mixed.c0 * (b true).forecast Wit.market 0 - mixed.off = 0
    rw [fT0, c0_eq, off_eq]
    norm_num
  · rw [S_eq]
    norm_num [V]

/-- **The weight is not constant**: the exploration odds of `true` are `2/3` on day `0` and `1/2`
on day `1`, and those of `false` are `1` on day `1`. -/
theorem weight_values :
    mixed.θ true 0 = 2 / 3 ∧ mixed.θ true 1 = 1 / 2 ∧ mixed.θ false 1 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · show θ true 0 = 2 / 3
    simp [θ]
  · show θ true 1 = 1 / 2
    simp [θ]
  · show θ false 1 = 1
    simp [θ]

/-- **His choice is within the tolerance of the best** at every ordinary episode. -/
theorem sup : mixed.Sup := by
  intro k hk x
  have hk' : k % 3 = 2 := (o_iff k).1 hk
  have ha : mixed.a k = true := by
    show Wit.sP k = true
    simp only [Wit.sP, decide_eq_true_eq]
    omega
  have hε : mixed.ε k = 1 / 4 := rfl
  rw [ha, g_true (by omega), hε]
  cases x
  · rw [g_false]
    norm_num
  · rw [g_true (by omega)]
    norm_num

/-- **The transfers**: from episode `1` on the score equals his estimate wherever a plan is put
forward. -/
theorem transfer (y : Bool) : mixed.Transfer y := by
  refine ravg_of_zero_after (fun k hk => ?_)
  show (ι (mixed.Ex y) k - mixed.θ y k * ι (mixed.Q y) k) * (mixed.S k - mixed.g k y) = 0
  by_cases ha : mixed.a k = y
  · have e : mixed.S k - mixed.g k y = 0 := by
      have ha' : Wit.sP k = y := ha
      cases y
      · have hk1 : k % 3 = 1 := by simpa [Wit.sP] using ha'
        rw [S_eq, g_false]
        simp [V, hk1]
      · have hk1 : k % 3 ≠ 1 := by simpa [Wit.sP] using ha'
        rw [S_eq, g_true hk]
        simp [V, hk1]
    rw [e, mul_zero]
  · have hQ : mixed.Q y k = false := by simp [MixedExplorer.Q, ha]
    have hE : mixed.Ex y k = false := by simp [MixedExplorer.Ex, ha]
    rw [ι_of_false hQ, ι_of_false hE]
    ring

theorem divE : ∀ C : ℝ, ∃ N₀, ∀ n ≥ N₀, C ≤ cnt (mixed.Ex true) n :=
  Wit.div_period (c := 0) (fun m => (ex_iff _).2 (by omega))

/-- **Balance**: his estimate of `true` is `1/2` at every ordinary episode and at every
exploration of `true` but the first. -/
theorem balance : mixed.Balance true := by
  intro γ hγ
  let e : ℕ → ℝ := fun k => if k = 0 then 1 / 2 else 0
  have he1 : ∀ k, e k ≤ 1 := fun k => by
    show (if k = 0 then (1 / 2 : ℝ) else 0) ≤ 1
    split_ifs <;> norm_num
  have hlim : ∀ γ > 0, ∃ K : ℕ, ∀ k ≥ K, e k ≤ γ := fun γ hγ =>
    ⟨1, fun k hk => by
      show (if k = 0 then (1 / 2 : ℝ) else 0) ≤ γ
      rw [if_neg (by omega)]
      exact hγ.le⟩
  obtain ⟨N₀, hN₀⟩ := savg_vanish he1 hlim divE γ hγ
  refine ⟨max N₀ 3, fun n hn => ?_⟩
  have hn3 : 3 ≤ n := le_of_max_le_right hn
  have hposE : 0 < cnt (mixed.Ex true) n :=
    cnt_pos (k₀ := 0) ((ex_iff 0).2 rfl) (by omega)
  have hposO : 0 < cnt mixed.O n := cnt_pos (k₀ := 2) ((o_iff 2).2 rfl) (by omega)
  have eE : savg (mixed.Ex true) (fun k => mixed.g k true) n
      = 1 / 2 - savg (mixed.Ex true) e n := by
    rw [savg_congr_on (y := fun k => (fun _ => (1 / 2 : ℝ)) k - e k) (fun k hk => ?_) n,
      savg_sub, savg_eq_of_const_on (fun _ _ => rfl) hposE]
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0
      rw [early_wrong.1]
      show (0 : ℝ) = 1 / 2 - (if (0 : ℕ) = 0 then (1 / 2 : ℝ) else 0)
      norm_num
    · rw [g_true h0]
      show (1 / 2 : ℝ) = 1 / 2 - (if k = 0 then (1 / 2 : ℝ) else 0)
      rw [if_neg (by omega)]
      norm_num
  have eO : savg mixed.O (fun k => mixed.g k true) n = 1 / 2 :=
    savg_eq_of_const_on (fun k hk => g_true (by
      have := (o_iff k).1 hk
      omega)) hposO
  have h0 : 0 ≤ savg (mixed.Ex true) e n := savg_nonneg (fun k _ => by
    show (0 : ℝ) ≤ if k = 0 then (1 / 2 : ℝ) else 0
    split_ifs <;> norm_num) n
  have h1 := hN₀ n (le_of_max_le_left hn)
  rw [eE, eO, abs_le]
  constructor <;> linarith

/-- The share of episodes that are not ordinary has `limsup ≤ 2/3`. -/
theorem rho : LimsupLE mixed.rho (2 / 3) := by
  intro γ hγ
  refine ⟨max 2 ⌈2 / γ⌉₊, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := le_of_max_le_left hn
  have hnγ : 2 / γ ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_right hn)
  have hγn : 2 ≤ (n : ℝ) * γ := (div_le_iff₀ hγ).1 hnγ
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hP : cnt mixed.all n = (n : ℝ) := by
    rw [cnt_eq_card]
    show (((Finset.range n).filter fun _ => true = true).card : ℝ) = n
    simp
  have hj : 3 * ((n - 2) / 3) + 2 ≤ n := by omega
  have hj' : n ≤ 3 * ((n - 2) / 3) + 4 := by omega
  have h1 := Wit.cnt_period (s := mixed.O) (c := 2) (fun m => (o_iff _).2 (by omega))
    ((n - 2) / 3)
  have h2 := Witness.cnt_mono mixed.O hj
  have hjr : (n : ℝ) ≤ 3 * (((n - 2) / 3 : ℕ) : ℝ) + 4 := by exact_mod_cast hj'
  show 1 - cnt mixed.O n / cnt mixed.all n ≤ 2 / 3 + γ
  rw [hP]
  have e : 1 - cnt mixed.O n / (n : ℝ) = ((n : ℝ) - cnt mixed.O n) / (n : ℝ) := by
    field_simp
  rw [e, div_le_iff₀ hnpos]
  nlinarith

/-- **The witness inhabits the hypotheses of `MixedExplorer.useful`, and its conclusion holds on
it**: over the exploration occasions of `true` the average score exceeds the average over all
episodes by at most `1/4 + 2/3 · 1` in the limit. -/
theorem useful :
    LimsupLE (fun n => savg (mixed.Ex true) mixed.S n - savg mixed.all mixed.S n)
      (1 / 4 + 2 / 3 * mixed.c0) :=
  mixed.useful true sup transfer balance (by norm_num : (0 : ℝ) < 1 / 4)
    (density_period (c := 0) (by omega) (fun m => (ex_iff _).2 (by omega)))
    (density_period (c := 2) (by omega) (fun m => (o_iff _).2 (by omega)))
    (limsupLE_savg_const_on (by norm_num) (fun _ _ => rfl)) rho

/-- The weighted realised mass of plan `true` diverges. -/
theorem mass_div :
    ∀ C : ℝ, ∃ N₀, ∀ n ≥ N₀, C ≤ M (wmass (b true) Wit.market (w true)) n := by
  intro C
  obtain ⟨N₀, hN₀⟩ := Wit.div_period (s := Wit.sP) (c := 0) (fun m => by
    simp only [Wit.sP, decide_eq_true_eq]
    omega) (2 * C)
  refine ⟨N₀, fun n hn => ?_⟩
  have h1 := hN₀ n hn
  have h2 : (1 / 2 : ℝ) * cnt Wit.sP n ≤ M (wmass (b true) Wit.market (w true)) n := by
    unfold cnt M
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    unfold wmass
    rw [w_den]
    have h3 : (1 / 2 : ℝ) ≤ θ true k := by
      unfold θ
      split_ifs <;> norm_num
    exact mul_le_mul_of_nonneg_right h3 (ι_nonneg _ _)
  linarith

/-- **The weighted lemma on the witness**: its hypotheses hold for plan `true` with the weight
`w true`, and so does its conclusion. -/
theorem lemma_holds :
    LimsupLE (avg (wmass (b true) Wit.market (w true))
        (fun k => mixed.Stilde k - (b true).forecast Wit.market k)) 0 ∧
      LimsupLE (avg (wmass (b true) Wit.market (w true))
        (fun k => (b true).forecast Wit.market k - mixed.Stilde k)) 0 :=
  weighted_unbiased (hb true) (rank_w true) (hw true)
    (fun up => ne_w true (w true) (rank_w true) (hw true) up)
    (fun k _ => mixed.Stilde_mem k) (mixed.b_reads true) (Wit.mesh_small) mass_div

end WWit

/-! ## Plans as a communication and an act: an inhabitant of `ByCom`

Communications `false`, the reference plan's, and `true`; acts `false` and `true`; one
coordinate, read before execution, on which his forecast is `1/2` under the reference
communication and `1` under the other. -/

namespace ComWit

/-- **The inhabitant.** -/
noncomputable def byCom : ByCom Bool Bool Unit where
  lam := 2
  lam_gt := by norm_num
  P := fun _ => true
  sA := fun _ => false
  sR := fun _ => false
  sA_runs := fun _ h => absurd h Bool.false_ne_true
  sR_ref := fun _ h => absurd h Bool.false_ne_true
  V := fun _ => 0
  N := fun _ => 0
  V_le_one := fun _ => zero_le_one
  ℓ := fun _ _ => 0
  w := fun _ => 1
  w_pos := fun _ => one_pos
  avail := fun _ _ => True
  g := fun _ _ => 0
  fhat := fun _ _ x => if x.1 = true then 1 else 1 / 2
  fhat_range := fun _ _ x => by split_ifs <;> norm_num
  a := fun _ => (false, true)
  σ := fun _ => (false, false)
  σ_avail := fun _ => trivial
  α := fun _ => 0
  α_nonneg := fun _ => le_refl _
  ε := fun _ => 0
  pre := Finset.univ
  fcom := fun _ _ c => if c = true then 1 else 1 / 2
  factor := fun _ _ _ _ => rfl

/-- A plan with the reference communication has charge `0` and is admissible, whatever its
act. -/
theorem zero_charge (k : ℕ) (u : Bool) :
    byCom.toExplore.c k (false, u) = 0 ∧ byCom.toExplore.Admissible k (false, u) :=
  byCom.admissible_of_com (fun i => Finset.mem_univ i) k trivial rfl

/-- A plan with the other communication has forecast worsening `1/2`. -/
theorem other_worse (k : ℕ) (u : Bool) : byCom.toExplore.q () k (true, u) = 1 / 2 := by
  show max ((if true = true then (1 : ℝ) else 1 / 2) -
    (if false = true then (1 : ℝ) else 1 / 2)) 0 = 1 / 2
  rw [if_pos rfl, if_neg Bool.false_ne_true, max_eq_left (by norm_num)]
  norm_num

end ComWit

end Workspace.Deference.Contrib.WeightedBet

#print axioms Workspace.Deference.Contrib.WeightedBet.wlist
#print axioms Workspace.Deference.Contrib.WeightedBet.lval_wlist
#print axioms Workspace.Deference.Contrib.WeightedBet.rval_wlist
#print axioms Workspace.Deference.Contrib.WeightedBet.wacct
#print axioms Workspace.Deference.Contrib.WeightedBet.wacct_rgain
#print axioms Workspace.Deference.Contrib.WeightedBet.wacct_G
#print axioms Workspace.Deference.Contrib.WeightedBet.hyp_wacct
#print axioms Workspace.Deference.Contrib.WeightedBet.acct_sum_le_mass
#print axioms Workspace.Deference.Contrib.WeightedBet.ravg
#print axioms Workspace.Deference.Contrib.WeightedBet.ravg_congr
#print axioms Workspace.Deference.Contrib.WeightedBet.ravg_add
#print axioms Workspace.Deference.Contrib.WeightedBet.ravg_const_mul
#print axioms Workspace.Deference.Contrib.WeightedBet.ravg_sum
#print axioms Workspace.Deference.Contrib.WeightedBet.M_le_of_le_one
#print axioms Workspace.Deference.Contrib.WeightedBet.SubLin
#print axioms Workspace.Deference.Contrib.WeightedBet.SubLin.mono
#print axioms Workspace.Deference.Contrib.WeightedBet.SubLin.add
#print axioms Workspace.Deference.Contrib.WeightedBet.SubLin.of_eps
#print axioms Workspace.Deference.Contrib.WeightedBet.subLin_vanish
#print axioms Workspace.Deference.Contrib.WeightedBet.SubLin.avg
#print axioms Workspace.Deference.Contrib.WeightedBet.SubLin.ravg
#print axioms Workspace.Deference.Contrib.WeightedBet.wmass
#print axioms Workspace.Deference.Contrib.WeightedBet.WNoExploit
#print axioms Workspace.Deference.Contrib.WeightedBet.wmass_nonneg
#print axioms Workspace.Deference.Contrib.WeightedBet.wmass_le_one
#print axioms Workspace.Deference.Contrib.WeightedBet.wsum_le
#print axioms Workspace.Deference.Contrib.WeightedBet.subLin_up
#print axioms Workspace.Deference.Contrib.WeightedBet.subLin_down
#print axioms Workspace.Deference.Contrib.WeightedBet.weighted_unbiased
#print axioms Workspace.Deference.Contrib.WeightedBet.weighted_per_episode
#print axioms Workspace.Deference.Contrib.WeightedBet.savg_of_ravg
#print axioms Workspace.Deference.Contrib.WeightedBet.div_of_density
#print axioms Workspace.Deference.Contrib.WeightedBet.cal_of_weighted
#print axioms Workspace.Deference.Contrib.WeightedBet.cw
#print axioms Workspace.Deference.Contrib.WeightedBet.rank_cw
#print axioms Workspace.Deference.Contrib.WeightedBet.den_cw
#print axioms Workspace.Deference.Contrib.WeightedBet.MixedExplorer
#print axioms Workspace.Deference.Contrib.WeightedBet.MixedExplorer.c0
#print axioms Workspace.Deference.Contrib.WeightedBet.MixedExplorer.off
#print axioms Workspace.Deference.Contrib.WeightedBet.MixedExplorer.S
#print axioms Workspace.Deference.Contrib.WeightedBet.MixedExplorer.Stilde
#print axioms Workspace.Deference.Contrib.WeightedBet.MixedExplorer.off_nonneg
#print axioms Workspace.Deference.Contrib.WeightedBet.MixedExplorer.c0_eq
#print axioms Workspace.Deference.Contrib.WeightedBet.MixedExplorer.c0_pos
#print axioms Workspace.Deference.Contrib.WeightedBet.MixedExplorer.S_range
#print axioms Workspace.Deference.Contrib.WeightedBet.MixedExplorer.S_eq
#print axioms Workspace.Deference.Contrib.WeightedBet.MixedExplorer.Stilde_mem
#print axioms Workspace.Deference.Contrib.WeightedBet.MixedExplorer.g
#print axioms Workspace.Deference.Contrib.WeightedBet.MixedExplorer.Q
#print axioms Workspace.Deference.Contrib.WeightedBet.MixedExplorer.Ex
#print axioms Workspace.Deference.Contrib.WeightedBet.MixedExplorer.O
#print axioms Workspace.Deference.Contrib.WeightedBet.MixedExplorer.Oy
#print axioms Workspace.Deference.Contrib.WeightedBet.MixedExplorer.all
#print axioms Workspace.Deference.Contrib.WeightedBet.MixedExplorer.Oy_iff
#print axioms Workspace.Deference.Contrib.WeightedBet.MixedExplorer.ι_r
#print axioms Workspace.Deference.Contrib.WeightedBet.MixedExplorer.ι_Oy
#print axioms Workspace.Deference.Contrib.WeightedBet.MixedExplorer.Sup
#print axioms Workspace.Deference.Contrib.WeightedBet.MixedExplorer.Transfer
#print axioms Workspace.Deference.Contrib.WeightedBet.MixedExplorer.Balance
#print axioms Workspace.Deference.Contrib.WeightedBet.MixedExplorer.rho
#print axioms Workspace.Deference.Contrib.WeightedBet.MixedExplorer.limsup_of_balance
#print axioms Workspace.Deference.Contrib.WeightedBet.MixedExplorer.wcal
#print axioms Workspace.Deference.Contrib.WeightedBet.MixedExplorer.wown
#print axioms Workspace.Deference.Contrib.WeightedBet.MixedExplorer.cal
#print axioms Workspace.Deference.Contrib.WeightedBet.MixedExplorer.own
#print axioms Workspace.Deference.Contrib.WeightedBet.MixedExplorer.useful
#print axioms Workspace.Deference.Contrib.WeightedBet.eFcSum
#print axioms Workspace.Deference.Contrib.WeightedBet.eForecast
#print axioms Workspace.Deference.Contrib.WeightedBet.den_eFcSum
#print axioms Workspace.Deference.Contrib.WeightedBet.den_eForecast
#print axioms Workspace.Deference.Contrib.WeightedBet.rank_eFcSum
#print axioms Workspace.Deference.Contrib.WeightedBet.rank_eForecast
#print axioms Workspace.Deference.Contrib.WeightedBet.eLead
#print axioms Workspace.Deference.Contrib.WeightedBet.den_eLead
#print axioms Workspace.Deference.Contrib.WeightedBet.rank_eLead
#print axioms Workspace.Deference.Contrib.WeightedBet.eOdds
#print axioms Workspace.Deference.Contrib.WeightedBet.den_eOdds
#print axioms Workspace.Deference.Contrib.WeightedBet.rank_eOdds
#print axioms Workspace.Deference.Contrib.WeightedBet.acct_rgain_le_two
#print axioms Workspace.Deference.Contrib.WeightedBet.acct_G_le_two
#print axioms Workspace.Deference.Contrib.WeightedBet.wacct_not_exploits_of_flat
#print axioms Workspace.Deference.Contrib.WeightedBet.ravg_of_zero_after
#print axioms Workspace.Deference.Contrib.WeightedBet.density_period
#print axioms Workspace.Deference.Contrib.WeightedBet.WWit.sE
#print axioms Workspace.Deference.Contrib.WeightedBet.WWit.V
#print axioms Workspace.Deference.Contrib.WeightedBet.WWit.b
#print axioms Workspace.Deference.Contrib.WeightedBet.WWit.hypF
#print axioms Workspace.Deference.Contrib.WeightedBet.WWit.hb
#print axioms Workspace.Deference.Contrib.WeightedBet.WWit.market_notR
#print axioms Workspace.Deference.Contrib.WeightedBet.WWit.forecast_half_of_floor
#print axioms Workspace.Deference.Contrib.WeightedBet.WWit.fT0
#print axioms Workspace.Deference.Contrib.WeightedBet.WWit.fT
#print axioms Workspace.Deference.Contrib.WeightedBet.WWit.fF
#print axioms Workspace.Deference.Contrib.WeightedBet.WWit.rank_F
#print axioms Workspace.Deference.Contrib.WeightedBet.WWit.top
#print axioms Workspace.Deference.Contrib.WeightedBet.WWit.lead
#print axioms Workspace.Deference.Contrib.WeightedBet.WWit.w
#print axioms Workspace.Deference.Contrib.WeightedBet.WWit.θ
#print axioms Workspace.Deference.Contrib.WeightedBet.WWit.rank_lead
#print axioms Workspace.Deference.Contrib.WeightedBet.WWit.rank_w
#print axioms Workspace.Deference.Contrib.WeightedBet.WWit.den_lead
#print axioms Workspace.Deference.Contrib.WeightedBet.WWit.lead0
#print axioms Workspace.Deference.Contrib.WeightedBet.WWit.leadT
#print axioms Workspace.Deference.Contrib.WeightedBet.WWit.leadF
#print axioms Workspace.Deference.Contrib.WeightedBet.WWit.w_den
#print axioms Workspace.Deference.Contrib.WeightedBet.WWit.θ_mem
#print axioms Workspace.Deference.Contrib.WeightedBet.WWit.hw
#print axioms Workspace.Deference.Contrib.WeightedBet.WWit.hcw
#print axioms Workspace.Deference.Contrib.WeightedBet.WWit.ne_w
#print axioms Workspace.Deference.Contrib.WeightedBet.WWit.mixed
#print axioms Workspace.Deference.Contrib.WeightedBet.WWit.c0_eq
#print axioms Workspace.Deference.Contrib.WeightedBet.WWit.off_eq
#print axioms Workspace.Deference.Contrib.WeightedBet.WWit.S_eq
#print axioms Workspace.Deference.Contrib.WeightedBet.WWit.ex_iff
#print axioms Workspace.Deference.Contrib.WeightedBet.WWit.o_iff
#print axioms Workspace.Deference.Contrib.WeightedBet.WWit.g_true
#print axioms Workspace.Deference.Contrib.WeightedBet.WWit.g_false
#print axioms Workspace.Deference.Contrib.WeightedBet.WWit.early_wrong
#print axioms Workspace.Deference.Contrib.WeightedBet.WWit.weight_values
#print axioms Workspace.Deference.Contrib.WeightedBet.WWit.sup
#print axioms Workspace.Deference.Contrib.WeightedBet.WWit.transfer
#print axioms Workspace.Deference.Contrib.WeightedBet.WWit.divE
#print axioms Workspace.Deference.Contrib.WeightedBet.WWit.balance
#print axioms Workspace.Deference.Contrib.WeightedBet.WWit.rho
#print axioms Workspace.Deference.Contrib.WeightedBet.WWit.useful
#print axioms Workspace.Deference.Contrib.WeightedBet.WWit.mass_div
#print axioms Workspace.Deference.Contrib.WeightedBet.WWit.lemma_holds
#print axioms Workspace.Deference.Contrib.WeightedBet.ComWit.byCom
#print axioms Workspace.Deference.Contrib.WeightedBet.ComWit.zero_charge
#print axioms Workspace.Deference.Contrib.WeightedBet.ComWit.other_worse
