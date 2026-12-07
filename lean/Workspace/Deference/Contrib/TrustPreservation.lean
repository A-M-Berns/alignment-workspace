/-
# Trust preservation: the deterministic core

Round `projects/normativity/legitimacy/rounds/2026-12-07-composition/`
(`prompts/2026-12-07-composition/PROMPT-followup.md`, §2 B 6); the page proofs are `TRUST.md`
§2 of that directory.

**The setting.**  A binary question; her judgment is a report on the grid `0, 1/G, …, 1`,
written as its index `k ≤ G`; the outcome is a `Bool`.  A loss is a function
`L : ℕ → Bool → ℝ` of the report's index and the outcome.  The **cell bet** `(i, t)`, for a
cell `i < G` and a price `t`, is taken exactly when the report exceeds `i/G`; its hindsight
regret is `cellLoss i t k y`: `1 - t` when the outcome is true and the bet was not taken
(`k ≤ i`), `t` when the outcome is false and the bet was taken (`i < k`), `0` otherwise.
`ProperOn G L`: reporting the grid point `i/G` minimises, among grid reports, the expected
loss under the probability `i/G`.

**The results.**  `mixture`: a loss proper on the grid is its value at the certain correct
report plus a non-negative combination of cell-bet regrets, one per cell, with weight `wt L i`
and a price `pr G L i` inside the cell (`cell_facts`); `wt_sum`: the weights sum to
`(L 0 true - L G true) + (L G false - L 0 false)`.  `cell_sub`: moving the price of a cell bet
moves its regret by at most the move.  `near_grid`: a proper loss is within (total weight)/`G`,
at every report and outcome, of the same combination of the cell bets priced at the grid points.
`inherit`: for two weighted samples of (report, outcome) pairs, if each grid-priced cell bet's
average regret under the first exceeds that under the second by at most `d i`, then every loss
proper on the grid and zero at the certain correct reports has average under the first at most
its average under the second plus `∑ wt L i * d i` plus twice the total weight over `G`.

**What this does not establish.**  That any two samples satisfy the hypothesis on the cell
bets: for the sampled stretches of the composed rule that is the round's conclusion C4, which
is not in this file.  Anything about a judgment that is not a grid report on a binary question
that resolves, about expectation under a prior, or about any one occasion.  Names are
provisional (`AGENTS.md` standard 6).
-/
import Workspace.Deference.Contrib.ThinLegitimacy

namespace Workspace.Deference.Contrib.TrustPreservation

open Finset

/-- The hindsight regret of the cell bet `(i, t)` at the report of index `k`. -/
noncomputable def cellLoss (i : ℕ) (t : ℝ) (k : ℕ) : Bool → ℝ
  | true => if k ≤ i then 1 - t else 0
  | false => if i < k then t else 0

theorem cellLoss_true (i : ℕ) (t : ℝ) (k : ℕ) :
    cellLoss i t k true = if k ≤ i then 1 - t else 0 := rfl

theorem cellLoss_false (i : ℕ) (t : ℝ) (k : ℕ) :
    cellLoss i t k false = if i < k then t else 0 := rfl

/-- A loss is proper on the grid `0, 1/G, …, 1`. -/
def ProperOn (G : ℕ) (L : ℕ → Bool → ℝ) : Prop :=
  ∀ i ≤ G, ∀ k ≤ G,
    (i : ℝ) / G * L i true + (1 - (i : ℝ) / G) * L i false
      ≤ (i : ℝ) / G * L k true + (1 - (i : ℝ) / G) * L k false

/-- The weight of cell `i`. -/
def wt (L : ℕ → Bool → ℝ) (i : ℕ) : ℝ :=
  (L i true - L (i + 1) true) + (L (i + 1) false - L i false)

/-- The price of cell `i`. -/
noncomputable def pr (G : ℕ) (L : ℕ → Bool → ℝ) (i : ℕ) : ℝ :=
  if wt L i = 0 then (i : ℝ) / G else (L (i + 1) false - L i false) / wt L i

theorem tele_up (f : ℕ → ℝ) : ∀ G k, k ≤ G →
    ∑ i ∈ range G, (if k ≤ i then f i - f (i + 1) else 0) = f k - f G := by
  intro G
  induction G with
  | zero =>
    intro k hk
    obtain rfl := Nat.le_zero.mp hk
    simp
  | succ G ih =>
    intro k hk
    rw [sum_range_succ]
    by_cases h : k ≤ G
    · rw [ih k h, if_pos h]
      ring
    · have hk' : k = G + 1 := by omega
      subst hk'
      have h0 : ∑ i ∈ range G, (if G + 1 ≤ i then f i - f (i + 1) else 0) = 0 :=
        sum_eq_zero fun i hi => by
          have := mem_range.mp hi
          rw [if_neg (by omega)]
      rw [h0, if_neg (by omega)]
      ring

theorem tele_down (f : ℕ → ℝ) : ∀ G k, k ≤ G →
    ∑ i ∈ range G, (if i < k then f (i + 1) - f i else 0) = f k - f 0 := by
  intro G
  induction G with
  | zero =>
    intro k hk
    obtain rfl := Nat.le_zero.mp hk
    simp
  | succ G ih =>
    intro k hk
    rw [sum_range_succ]
    by_cases h : k ≤ G
    · rw [ih k h, if_neg (by omega)]
      ring
    · have hk' : k = G + 1 := by omega
      subst hk'
      have e : ∑ i ∈ range G, (if i < G + 1 then f (i + 1) - f i else 0)
          = ∑ i ∈ range G, (if i < G then f (i + 1) - f i else 0) :=
        sum_congr rfl fun i hi => by
          have := mem_range.mp hi
          rw [if_pos (by omega), if_pos this]
      rw [e, ih G le_rfl, if_pos (Nat.lt_succ_self G)]
      ring

/-- The weights sum to the loss's two ranges. -/
theorem wt_sum (L : ℕ → Bool → ℝ) (G : ℕ) :
    ∑ i ∈ range G, wt L i = (L 0 true - L G true) + (L G false - L 0 false) := by
  induction G with
  | zero => simp
  | succ G ih =>
    rw [sum_range_succ, ih]
    unfold wt
    ring

/-- **The cell facts.**  For a loss proper on the grid, cell `i < G` has a non-negative
weight and a price inside the cell, and weight and price reproduce the loss's two increments
across the cell. -/
theorem cell_facts {G : ℕ} (hG : 0 < G) {L : ℕ → Bool → ℝ} (h : ProperOn G L) {i : ℕ}
    (hi : i < G) :
    0 ≤ wt L i ∧ (i : ℝ) / G ≤ pr G L i ∧ pr G L i ≤ ((i : ℝ) + 1) / G ∧
      wt L i * (1 - pr G L i) = L i true - L (i + 1) true ∧
      wt L i * pr G L i = L (i + 1) false - L i false := by
  have hGr : (0 : ℝ) < G := by exact_mod_cast hG
  have hg : (0 : ℝ) < 1 / G := by positivity
  have h1 := h i hi.le (i + 1) hi
  have h2 := h (i + 1) hi i hi.le
  have hx' : (((i + 1 : ℕ) : ℝ)) / G = (i : ℝ) / G + 1 / G := by
    push_cast
    ring
  have hx'' : ((i : ℝ) + 1) / G = (i : ℝ) / G + 1 / G := by ring
  rw [hx'] at h2
  rw [hx'']
  set x : ℝ := (i : ℝ) / G with hx
  set g : ℝ := 1 / G with hgdef
  set a : ℝ := L i true - L (i + 1) true with ha
  set b : ℝ := L (i + 1) false - L i false with hb
  have hwt : wt L i = a + b := rfl
  have e1 : x * a ≤ (1 - x) * b := by
    have : x * a - (1 - x) * b
        = (x * L i true + (1 - x) * L i false)
          - (x * L (i + 1) true + (1 - x) * L (i + 1) false) := by
      rw [ha, hb]
      ring
    linarith
  have e2 : (1 - (x + g)) * b ≤ (x + g) * a := by
    have : (1 - (x + g)) * b - (x + g) * a
        = ((x + g) * L (i + 1) true + (1 - (x + g)) * L (i + 1) false)
          - ((x + g) * L i true + (1 - (x + g)) * L i false) := by
      rw [ha, hb]
      ring
    linarith
  have hgc : 0 ≤ g * (a + b) := by
    have : g * (a + b) = ((x + g) * a - (1 - (x + g)) * b) + ((1 - x) * b - x * a) := by ring
    linarith
  have hc : 0 ≤ a + b := by
    by_contra hneg
    have := mul_neg_of_pos_of_neg hg (not_le.mp hneg)
    linarith
  have hprdef : pr G L i = if a + b = 0 then x else b / (a + b) := rfl
  by_cases hc0 : a + b = 0
  · have hb' : b = -a := by linarith
    have ha0 : a = 0 := by
      have l1 : a ≤ 0 := by
        have : x * a - (1 - x) * b = a := by rw [hb']; ring
        linarith
      have l2 : 0 ≤ a := by
        have : (x + g) * a - (1 - (x + g)) * b = a := by rw [hb']; ring
        linarith
      linarith
    have hb0 : b = 0 := by linarith
    rw [hprdef, if_pos hc0, hwt, hc0]
    refine ⟨le_refl 0, le_refl x, by linarith, by linarith, by linarith⟩
  · have hcpos : 0 < a + b := lt_of_le_of_ne hc (Ne.symm hc0)
    have hmul : b / (a + b) * (a + b) = b := div_mul_cancel₀ b hc0
    rw [hprdef, if_neg hc0, hwt]
    refine ⟨hc, ?_, ?_, ?_, ?_⟩
    · have : b / (a + b) - x = (b - x * (a + b)) / (a + b) := by
        field_simp
      have hn : 0 ≤ (b - x * (a + b)) / (a + b) :=
        div_nonneg (by nlinarith) hcpos.le
      linarith
    · have : x + g - b / (a + b) = ((x + g) * (a + b) - b) / (a + b) := by
        field_simp
      have hn : 0 ≤ ((x + g) * (a + b) - b) / (a + b) :=
        div_nonneg (by nlinarith) hcpos.le
      linarith
    · have : (a + b) * (1 - b / (a + b)) = (a + b) - b / (a + b) * (a + b) := by ring
      rw [this, hmul]
      ring
    · rw [mul_comm]
      exact hmul

/-- **The mixture.**  A loss proper on the grid is, at every grid report, its value at the
certain correct report plus the weighted sum of the cell-bet regrets at the cell prices. -/
theorem mixture {G : ℕ} (hG : 0 < G) {L : ℕ → Bool → ℝ} (h : ProperOn G L) {k : ℕ}
    (hk : k ≤ G) :
    L k true = L G true + ∑ i ∈ range G, wt L i * cellLoss i (pr G L i) k true ∧
      L k false = L 0 false + ∑ i ∈ range G, wt L i * cellLoss i (pr G L i) k false := by
  constructor
  · have e : ∑ i ∈ range G, wt L i * cellLoss i (pr G L i) k true
        = ∑ i ∈ range G, (if k ≤ i then L i true - L (i + 1) true else 0) :=
      sum_congr rfl fun i hi => by
        have hf := cell_facts hG h (mem_range.mp hi)
        rw [cellLoss_true]
        by_cases hki : k ≤ i
        · rw [if_pos hki, if_pos hki, hf.2.2.2.1]
        · rw [if_neg hki, if_neg hki, mul_zero]
    rw [e, tele_up (fun i => L i true) G k hk]
    ring
  · have e : ∑ i ∈ range G, wt L i * cellLoss i (pr G L i) k false
        = ∑ i ∈ range G, (if i < k then L (i + 1) false - L i false else 0) :=
      sum_congr rfl fun i hi => by
        have hf := cell_facts hG h (mem_range.mp hi)
        rw [cellLoss_false]
        by_cases hki : i < k
        · rw [if_pos hki, if_pos hki, hf.2.2.2.2]
        · rw [if_neg hki, if_neg hki, mul_zero]
    rw [e, tele_down (fun i => L i false) G k hk]
    ring

/-- Moving the price of a cell bet from `s` up to `t` moves its regret by at most `t - s`. -/
theorem cell_sub (i k : ℕ) (y : Bool) {s t : ℝ} (hst : s ≤ t) :
    |cellLoss i t k y - cellLoss i s k y| ≤ t - s := by
  rw [abs_le]
  cases y
  · rw [cellLoss_false, cellLoss_false]
    split_ifs <;> constructor <;> linarith
  · rw [cellLoss_true, cellLoss_true]
    split_ifs <;> constructor <;> linarith

/-- The value of the loss at the certain correct report. -/
def base (G : ℕ) (L : ℕ → Bool → ℝ) : Bool → ℝ
  | true => L G true
  | false => L 0 false

/-- The combination of the cell bets priced at the grid points. -/
noncomputable def gridMix (G : ℕ) (L : ℕ → Bool → ℝ) (k : ℕ) (y : Bool) : ℝ :=
  ∑ i ∈ range G, wt L i * cellLoss i ((i : ℝ) / G) k y

/-- **A proper loss is near the grid-priced combination**: within the total weight over `G`,
at every grid report and outcome. -/
theorem near_grid {G : ℕ} (hG : 0 < G) {L : ℕ → Bool → ℝ} (h : ProperOn G L) {k : ℕ}
    (hk : k ≤ G) (y : Bool) :
    |L k y - base G L y - gridMix G L k y| ≤ (∑ i ∈ range G, wt L i) / G := by
  have hmix := mixture hG h hk
  have key : L k y - base G L y - gridMix G L k y
      = ∑ i ∈ range G, wt L i * (cellLoss i (pr G L i) k y - cellLoss i ((i : ℝ) / G) k y) := by
    have hsub : ∑ i ∈ range G, wt L i * (cellLoss i (pr G L i) k y - cellLoss i ((i : ℝ) / G) k y)
        = ∑ i ∈ range G, wt L i * cellLoss i (pr G L i) k y - gridMix G L k y := by
      unfold gridMix
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [hsub]
    cases y
    · show L k false - L 0 false - gridMix G L k false = _
      rw [hmix.2]
      ring
    · show L k true - L G true - gridMix G L k true = _
      rw [hmix.1]
      ring
  rw [key]
  calc |∑ i ∈ range G, wt L i * (cellLoss i (pr G L i) k y - cellLoss i ((i : ℝ) / G) k y)|
      ≤ ∑ i ∈ range G, |wt L i * (cellLoss i (pr G L i) k y - cellLoss i ((i : ℝ) / G) k y)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range G, wt L i * (1 / G) := by
        refine sum_le_sum fun i hi => ?_
        have hf := cell_facts hG h (mem_range.mp hi)
        rw [abs_mul, abs_of_nonneg hf.1]
        refine mul_le_mul_of_nonneg_left ?_ hf.1
        have hb := cell_sub i k y hf.2.1
        have hcell : ((i : ℝ) + 1) / G = (i : ℝ) / G + 1 / G := by ring
        linarith [hf.2.2.1]
    _ = (∑ i ∈ range G, wt L i) / G := by
        rw [← sum_mul]
        ring

/-- The average of a function of (report, outcome) under a weighted sample on the grid. -/
noncomputable def av (G : ℕ) (μ f : ℕ → Bool → ℝ) : ℝ :=
  ∑ k ∈ range (G + 1), (μ k true * f k true + μ k false * f k false)

theorem av_le {G : ℕ} {μ f g : ℕ → Bool → ℝ} (hμ : ∀ k y, 0 ≤ μ k y)
    (hfg : ∀ k ≤ G, ∀ y, f k y ≤ g k y) : av G μ f ≤ av G μ g :=
  sum_le_sum fun k hk => by
    have hk' : k ≤ G := Nat.lt_succ_iff.mp (mem_range.mp hk)
    exact add_le_add (mul_le_mul_of_nonneg_left (hfg k hk' true) (hμ k true))
      (mul_le_mul_of_nonneg_left (hfg k hk' false) (hμ k false))

theorem av_add_const (G : ℕ) (μ f : ℕ → Bool → ℝ) (c : ℝ) :
    av G μ (fun k y => f k y + c) = av G μ f + c * av G μ (fun _ _ => 1) := by
  unfold av
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun k _ => by ring

theorem av_lin (G : ℕ) (μ : ℕ → Bool → ℝ) (w : ℕ → ℝ) (c : ℕ → ℕ → Bool → ℝ) (s : Finset ℕ) :
    av G μ (fun k y => ∑ i ∈ s, w i * c i k y) = ∑ i ∈ s, w i * av G μ (c i) := by
  unfold av
  have hl : ∀ k, μ k true * ∑ i ∈ s, w i * c i k true + μ k false * ∑ i ∈ s, w i * c i k false
      = ∑ i ∈ s, w i * (μ k true * c i k true + μ k false * c i k false) := by
    intro k
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [sum_congr rfl fun k _ => hl k, sum_comm]
  exact sum_congr rfl fun i _ => by rw [mul_sum]

/-- **The inheritance inequality.**  Two weighted samples `A`, `R` of (report, outcome) pairs
on the grid, each of total weight one.  If the average regret of each grid-priced cell bet
under `A` exceeds that under `R` by at most `d i`, then every loss proper on the grid and zero
at the certain correct reports has average under `A` at most its average under `R`, plus the
weighted sum of the `d i`, plus twice the total weight over `G`. -/
theorem inherit {G : ℕ} (hG : 0 < G) {A R : ℕ → Bool → ℝ}
    (hA0 : ∀ k y, 0 ≤ A k y) (hA1 : av G A (fun _ _ => 1) = 1)
    (hR0 : ∀ k y, 0 ≤ R k y) (hR1 : av G R (fun _ _ => 1) = 1)
    {L : ℕ → Bool → ℝ} (h : ProperOn G L) (hL1 : L G true = 0) (hL0 : L 0 false = 0)
    {d : ℕ → ℝ}
    (hd : ∀ i < G, av G A (cellLoss i ((i : ℝ) / G)) - av G R (cellLoss i ((i : ℝ) / G)) ≤ d i) :
    av G A L - av G R L
      ≤ ∑ i ∈ range G, wt L i * d i + 2 * (∑ i ∈ range G, wt L i) / G := by
  set C : ℝ := ∑ i ∈ range G, wt L i with hC
  have hbase : ∀ y, base G L y = 0 := by
    intro y
    cases y
    · exact hL0
    · exact hL1
  have hnear : ∀ k ≤ G, ∀ y, |L k y - gridMix G L k y| ≤ C / G := by
    intro k hk y
    have := near_grid hG h hk y
    rwa [hbase y, sub_zero] at this
  have up : ∀ k ≤ G, ∀ y, L k y ≤ gridMix G L k y + C / G := by
    intro k hk y
    have := (abs_le.mp (hnear k hk y)).2
    linarith
  have lo : ∀ k ≤ G, ∀ y, gridMix G L k y + -(C / G) ≤ L k y := by
    intro k hk y
    have := (abs_le.mp (hnear k hk y)).1
    linarith
  have hAu : av G A L ≤ av G A (gridMix G L) + C / G := by
    have h1 := av_le hA0 up
    rw [av_add_const, hA1] at h1
    linarith
  have hRl : av G R (gridMix G L) - C / G ≤ av G R L := by
    have h1 := av_le hR0 lo
    rw [av_add_const, hR1] at h1
    linarith
  have hS : ∀ μ : ℕ → Bool → ℝ, av G μ (gridMix G L)
      = ∑ i ∈ range G, wt L i * av G μ (cellLoss i ((i : ℝ) / G)) := by
    intro μ
    exact av_lin G μ (wt L) (fun i => cellLoss i ((i : ℝ) / G)) (range G)
  have hsum : av G A (gridMix G L) - av G R (gridMix G L) ≤ ∑ i ∈ range G, wt L i * d i := by
    rw [hS A, hS R, ← sum_sub_distrib]
    refine sum_le_sum fun i hi => ?_
    have hw := (cell_facts hG h (mem_range.mp hi)).1
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (hd i (mem_range.mp hi)) hw
  have h2 : 2 * C / G = C / G + C / G := by ring
  linarith

/-! ## A witness: the hypotheses of `inherit` are inhabited -/

namespace Witness

/-- The squared loss on the grid `0, 1/2, 1`. -/
noncomputable def brier (k : ℕ) : Bool → ℝ
  | true => ((k : ℝ) / 2 - 1) ^ 2
  | false => ((k : ℝ) / 2) ^ 2

theorem brier_proper : ProperOn 2 brier := by
  intro i hi k hk
  interval_cases i <;> interval_cases k <;> norm_num [brier]

/-- One occasion: the report `1/2`, the outcome true. -/
noncomputable def sample (k : ℕ) : Bool → ℝ
  | true => if k = 1 then 1 else 0
  | false => 0

theorem sample_nonneg : ∀ k y, 0 ≤ sample k y := by
  intro k y
  cases y
  · exact le_refl 0
  · show 0 ≤ (if k = 1 then (1 : ℝ) else 0)
    split_ifs <;> norm_num

theorem sample_mass : av 2 sample (fun _ _ => 1) = 1 := by
  simp [av, sample]

/-- The hypothesis package of `inherit` is inhabited: the squared loss on a three-point grid,
one sample against itself, `d = 0`. -/
theorem inhabited :
    av 2 sample brier - av 2 sample brier
      ≤ ∑ i ∈ range 2, wt brier i * (0 : ℝ) + 2 * (∑ i ∈ range 2, wt brier i) / (2 : ℕ) :=
  inherit (G := 2) (by norm_num) sample_nonneg sample_mass sample_nonneg sample_mass
    brier_proper (by norm_num [brier]) (by norm_num [brier]) (d := fun _ => 0)
    (fun i _ => by simp)

/-- The weights of the squared loss on that grid are `1` and `1`: its total weight is `2`. -/
theorem brier_weight : ∑ i ∈ range 2, wt brier i = 2 := by
  rw [wt_sum]
  norm_num [brier]

end Witness

end Workspace.Deference.Contrib.TrustPreservation

#print axioms Workspace.Deference.Contrib.TrustPreservation.tele_up
#print axioms Workspace.Deference.Contrib.TrustPreservation.tele_down
#print axioms Workspace.Deference.Contrib.TrustPreservation.wt_sum
#print axioms Workspace.Deference.Contrib.TrustPreservation.cell_facts
#print axioms Workspace.Deference.Contrib.TrustPreservation.mixture
#print axioms Workspace.Deference.Contrib.TrustPreservation.cell_sub
#print axioms Workspace.Deference.Contrib.TrustPreservation.near_grid
#print axioms Workspace.Deference.Contrib.TrustPreservation.av_le
#print axioms Workspace.Deference.Contrib.TrustPreservation.av_add_const
#print axioms Workspace.Deference.Contrib.TrustPreservation.av_lin
#print axioms Workspace.Deference.Contrib.TrustPreservation.inherit
#print axioms Workspace.Deference.Contrib.TrustPreservation.Witness.brier_proper
#print axioms Workspace.Deference.Contrib.TrustPreservation.Witness.sample_nonneg
#print axioms Workspace.Deference.Contrib.TrustPreservation.Witness.sample_mass
#print axioms Workspace.Deference.Contrib.TrustPreservation.Witness.inhabited
#print axioms Workspace.Deference.Contrib.TrustPreservation.Witness.brier_weight
