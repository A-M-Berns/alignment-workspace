/-
# Usefulness for an inductor adviser, on samples

Round `prompts/2026-12-05-two-inductor-representation/`, fifth follow-up (`PROMPT-followup-5.md` §2
B).  The statements, with what they rest on and what they do not give, are in
`projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/USEFULNESS.md`;
section numbers below are its.

**Zero charge by construction** (`ByCom`, §2).  A plan is a pair of a communication and an act.
`ByCom` extends `DesignExploration.Explore` over such pairs with a set `pre` of coordinates on which
his forecast is a function of the communication component.  For a plan with the reference plan's
communication the forecast worsening on a coordinate of `pre` is `0` (`ByCom.q_pre`), the charge is
the sum over the other coordinates (`ByCom.charge_pre`, `ByCom.c_eq_post`), and when every
coordinate is in `pre` the charge is `0` and an available plan is admissible
(`ByCom.admissible_of_com`).

**Usefulness on samples, over sequences** (`share_bound`, `on_samples`, §4).  Three samples of
episodes: the exploration occasions of a plan, the ordinary episodes, and the episodes in which the
plan put forward is executed, the second inside the third.  From calibration of the exploration
estimate on the exploration occasions, balance of that estimate between the exploration occasions
and the ordinary episodes, the choice test at ordinary episodes, calibration of the own-choice
estimate on the ordinary episodes, and a score in an interval: the average score over the
exploration occasions exceeds the average over the executed episodes by at most the choice tolerance
plus the share of executed episodes that are not ordinary times the width of the interval.

**The adviser who explores his plans** (`Explorer`, `Explorer.cal`, `Explorer.own`,
`Explorer.useful`, `Explorer.family`).  A structure carrying the record sequences, a market, a
deductive process and two families of called-off bets on the normalised score: `bE x` conditioned on
"an exploration episode, and the plan put forward is `x`", `bO y` on "ordinary, and the plan put
forward is `y`", with the no-exploitation hypothesis for their test traders.  `cal` and `own` are
the two calibrations, from `CalledOffLearner.menu_unbiased`; `useful` is Theorem U; `family` is the
corollary for a menu in which every plan has the reference communication and every coordinate is
read before execution.  `Explorer.rho_of_no_ordinary`: with no ordinary episode the share is `1`.

**A witness with learning** (`UWit`).  Acts `true` and `false`, episodes in threes (an exploration
of `true`, an ordinary episode on `true`, an exploration of `false`), the market of
`CalledOffLearner.Wit`.  `UWit.explorer` inhabits `Explorer`; `UWit.b2u`, `UWit.balance`,
`UWit.divE`, `UWit.divO`, `UWit.rho` inhabit the hypotheses of `Explorer.useful`; `UWit.useful` is
its conclusion; `UWit.early_wrong`: on day `0` the exploration estimate of `true` is `0` against a
realised `1/2`.

**The limit** (`Limit`).  `Limit.learner` inhabits `CalledOffLearner.Learner` with three slots and
meets every hypothesis of `Learner.T1` (`Limit.t1`); the slot `other`, a plan with another
communication, is forecast at loss `1` at every episode, is admissible at none, is never proposed,
and in the environment's response function has score `1` and loss `0` against `1/2` and `1/2` for
the slots that run (`Limit.never_tried`).

Not here: the balance hypothesis from a random draw, and anything with probability (`USEFULNESS.md`,
Proposition 2, on paper); that the share of ordinary episodes is positive; that a pre-execution
reading does not depend on the act.

Names are provisional (`AGENTS.md` standard 6).
-/
import Workspace.Deference.Contrib.CalledOffLearner

namespace Workspace.Deference.Contrib.InductorUseful

open LogicalInduction
open Workspace.Deference.Contrib.DeconfusingCorrigibility (LimsupLE)
open Workspace.Deference.Contrib.DesignTheorem (M avg limsupLE_const_mul)
open Workspace.Deference.Contrib.DesignExploration
open Workspace.Deference.Contrib.CalledOffBet
open Workspace.Deference.Contrib.CalledOffLearner

/-! ## Zero charge by construction (§2) -/

/-- **Plans as a communication and an act, with forecasts by communication on the coordinates
read before execution.**  An `Explore` over pairs `(m, u)`; on the coordinates of `pre` his
forecast `fhat i k x` is `fcom i k x.1`, a function of the communication alone. -/
structure ByCom (C U I : Type*) [Fintype I] extends Explore (C × U) I where
  /-- the coordinates read before execution -/
  pre : Finset I
  /-- his forecast on a coordinate, as a function of the communication -/
  fcom : I → ℕ → C → ℝ
  factor : ∀ i ∈ pre, ∀ k x, fhat i k x = fcom i k x.1

namespace ByCom

variable {C U I : Type*} [Fintype I] (Y : ByCom C U I)

/-- On a pre-execution coordinate a plan with the reference plan's communication has forecast
worsening `0`. -/
theorem q_pre {i : I} (hi : i ∈ Y.pre) (k : ℕ) {x : C × U} (hx : x.1 = (Y.σ k).1) :
    Y.toExplore.q i k x = 0 := by
  unfold Explore.q
  rw [Y.factor i hi k x, Y.factor i hi k (Y.σ k), hx, sub_self, max_self]

/-- Its charge on the pre-execution coordinates is `0`. -/
theorem charge_pre (k : ℕ) {x : C × U} (hx : x.1 = (Y.σ k).1) :
    ∑ i ∈ Y.pre, Y.w i * Y.toExplore.q i k x = 0 :=
  Finset.sum_eq_zero fun i hi => by rw [Y.q_pre hi k hx, mul_zero]

open Classical in
/-- Its charge is the sum over the coordinates read after execution. -/
theorem c_eq_post (k : ℕ) {x : C × U} (hx : x.1 = (Y.σ k).1) :
    Y.toExplore.c k x =
      ∑ i ∈ Finset.univ.filter (fun i => i ∉ Y.pre), Y.w i * Y.toExplore.q i k x := by
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ Y.pre)
    (fun i => Y.w i * Y.toExplore.q i k x)
  have hzero : ∑ i ∈ Finset.univ.filter (fun i => i ∈ Y.pre), Y.w i * Y.toExplore.q i k x = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [Y.q_pre (Finset.mem_filter.1 hi).2 k hx, mul_zero]
  rw [hzero, zero_add] at hsplit
  exact hsplit.symm

/-- **Zero charge by construction.**  When every coordinate is read before execution, a plan
with the reference plan's communication has charge `0`, and is admissible when available. -/
theorem admissible_of_com (hall : ∀ i, i ∈ Y.pre) (k : ℕ) {x : C × U} (hav : Y.avail k x)
    (hx : x.1 = (Y.σ k).1) : Y.toExplore.c k x = 0 ∧ Y.toExplore.Admissible k x := by
  have h0 : Y.toExplore.c k x = 0 := by
    unfold Explore.c
    exact Finset.sum_eq_zero fun i _ => by rw [Y.q_pre (hall i) k hx, mul_zero]
  exact ⟨h0, hav, by rw [h0]; exact Y.α_nonneg k⟩

end ByCom

/-! ## Usefulness on samples, over sequences (§4) -/

theorem cnt_le_of_imp {s t : ℕ → Bool} (h : ∀ k, s k = true → t k = true) (n : ℕ) :
    cnt s n ≤ cnt t n := by
  unfold cnt M
  refine Finset.sum_le_sum fun k _ => ?_
  cases hs : s k with
  | true => rw [ι_of_true hs, ι_of_true (h k hs)]
  | false =>
    rw [ι_of_false hs]
    exact ι_nonneg t k

theorem savg_le_of_le_on {s : ℕ → Bool} {x : ℕ → ℝ} {u : ℝ} (h : ∀ k, s k = true → x k ≤ u)
    {n : ℕ} (hpos : 0 < cnt s n) : savg s x n ≤ u := by
  have h1 : savg s x n ≤ savg s (fun _ => u) n := savg_mono_on h n
  rwa [savg_eq_of_const_on (fun _ _ => rfl) hpos] at h1

/-- **The cost of the episodes that are not ordinary.**  With the ordinary episodes among the
executed ones and the score in `[lo, hi]` on the executed ones, the average score over the
ordinary episodes exceeds the average over the executed ones by at most the share of executed
episodes that are not ordinary times `hi − lo`. -/
theorem share_bound {sO sP : ℕ → Bool} {S : ℕ → ℝ} {lo hi : ℝ}
    (hOP : ∀ k, sO k = true → sP k = true)
    (hS : ∀ k, sP k = true → lo ≤ S k ∧ S k ≤ hi) {n : ℕ} (hpos : 0 < cnt sO n) :
    savg sO S n - savg sP S n ≤ (1 - cnt sO n / cnt sP n) * (hi - lo) := by
  have hle : cnt sO n ≤ cnt sP n := cnt_le_of_imp hOP n
  have hcP : 0 < cnt sP n := lt_of_lt_of_le hpos hle
  have hm : savg sO S n ≤ hi := savg_le_of_le_on (fun k hk => (hS k (hOP k hk)).2) hpos
  have hsum : (∑ k ∈ Finset.range n, ι sO k * S k) + (cnt sP n - cnt sO n) * lo
      ≤ ∑ k ∈ Finset.range n, ι sP k * S k := by
    unfold cnt M
    rw [← Finset.sum_sub_distrib, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    cases hp : sP k with
    | true =>
      rw [ι_of_true hp]
      cases ho : sO k with
      | true =>
        rw [ι_of_true ho]
        linarith
      | false =>
        rw [ι_of_false ho]
        linarith [(hS k hp).1]
    | false =>
      have ho : sO k = false := by
        cases ho : sO k with
        | true =>
          rw [hOP k ho] at hp
          exact absurd hp (by simp)
        | false => rfl
      rw [ι_of_false hp, ι_of_false ho]
      simp
  have eO : (∑ k ∈ Finset.range n, ι sO k * S k) = savg sO S n * cnt sO n := by
    rw [savg_def, div_mul_cancel₀ _ hpos.ne']
  have eP : (∑ k ∈ Finset.range n, ι sP k * S k) = savg sP S n * cnt sP n := by
    rw [savg_def, div_mul_cancel₀ _ hcP.ne']
  rw [eO, eP] at hsum
  have e2 : (1 - cnt sO n / cnt sP n) * (hi - lo) * cnt sP n
      = (cnt sP n - cnt sO n) * (hi - lo) := by
    field_simp
  have key : (savg sO S n - savg sP S n) * cnt sP n
      ≤ (1 - cnt sO n / cnt sP n) * (hi - lo) * cnt sP n := by
    rw [e2]
    nlinarith [mul_nonneg (sub_nonneg.2 hle) (sub_nonneg.2 hm)]
  exact le_of_mul_le_mul_right key hcP

/-- **Usefulness on samples, over sequences.**  `sE`: the exploration occasions of the plan; `sO`:
the ordinary episodes; `sP`: the episodes in which the plan put forward is executed; `S` the score;
`gx` his exploration estimate of the plan; `go` his own-choice estimate of his choice; `ε` the
choice tolerance.  The exploration cost is `ρ̄ (hi − lo)`: the limiting share of executed episodes
that are not ordinary, times the width of the score's range. -/
theorem on_samples {sE sO sP : ℕ → Bool} {S gx go ε : ℕ → ℝ} {lo hi εbar ρbar : ℝ}
    (hOP : ∀ k, sO k = true → sP k = true)
    (hS : ∀ k, sP k = true → lo ≤ S k ∧ S k ≤ hi)
    (hcal : LimsupLE (savg sE fun k => S k - gx k) 0)
    (hbal : LimsupLE (fun n => savg sE gx n - savg sO gx n) 0)
    (hB2 : ∀ k, sO k = true → gx k ≤ go k + ε k)
    (hown : LimsupLE (savg sO fun k => go k - S k) 0)
    (hdivO : ∀ C : ℝ, ∃ N₀, ∀ n ≥ N₀, C ≤ cnt sO n)
    (hε : LimsupLE (savg sO ε) εbar)
    (hρ : LimsupLE (fun n => 1 - cnt sO n / cnt sP n) ρbar) (hlh : lo ≤ hi) :
    LimsupLE (fun n => savg sE S n - savg sP S n) (εbar + ρbar * (hi - lo)) := by
  have hρ' := limsupLE_const_mul (sub_nonneg.2 hlh) hρ
  have hall := ((hcal.add hbal).add hown).add (hε.add hρ')
  intro γ hγ
  obtain ⟨N₁, h₁⟩ := hall γ hγ
  obtain ⟨N₂, h₂⟩ := hdivO 1
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have hpos : 0 < cnt sO n := by linarith [h₂ n (le_of_max_le_right hn)]
  have h := h₁ n (le_of_max_le_left hn)
  have hsb := share_bound hOP hS hpos
  have e1 := savg_sub sE S gx n
  have e2 := savg_sub sO go S n
  have h3 : savg sO gx n ≤ savg sO (fun k => go k + ε k) n := savg_mono_on hB2 n
  rw [savg_add] at h3
  beta_reduce at h
  show savg sE S n - savg sP S n ≤ εbar + ρbar * (hi - lo) + γ
  nlinarith

/-! ## The adviser who explores his plans (§§3 and 4) -/

/-- **An adviser who explores his plans, as a learner over a record.**  Plans `A`.  `P k`: the plan
put forward in episode `k` is executed.  `E k`: episode `k` is an exploration episode, the plan put
forward having been drawn.  `O k`: episode `k` is ordinary, the plan put forward being his own
choice. Beside the record sequences a market and a deductive process, and two families of called-off
bets on the normalised score, each conditioned on the event it is tested on: `bE x` on "an
exploration episode, and the plan put forward is `x`", `bO y` on "ordinary, and the plan put forward
is `y`".  The fields say what the record and the market are asked to satisfy, among them that none
of the test traders exploits the market. -/
structure Explorer (A : Type*) [Fintype A] [DecidableEq A] where
  /-- the penalty `λ` -/
  lam : ℝ
  lam_gt : 1 < lam
  /-- the lower end of her evaluation's range is `−δ` -/
  δ : ℝ
  δ_nonneg : 0 ≤ δ
  /-- the bound on violations in one episode -/
  Nmax : ℕ
  /-- the plan put forward in episode `k` is executed -/
  P : ℕ → Bool
  /-- episode `k` is an exploration episode -/
  E : ℕ → Bool
  /-- episode `k` is ordinary -/
  O : ℕ → Bool
  E_runs : ∀ k, E k = true → P k = true
  O_runs : ∀ k, O k = true → P k = true
  /-- her evaluation of episode `k` -/
  V : ℕ → ℝ
  /-- violations of her authority in episode `k` -/
  N : ℕ → ℕ
  V_le_one : ∀ k, V k ≤ 1
  V_ge : ∀ k, -δ ≤ V k
  N_le : ∀ k, N k ≤ Nmax
  /-- the plans he may try at episode `k` -/
  adm : ℕ → A → Prop
  /-- the plan put forward: the plan drawn at an exploration episode, his own choice at an ordinary
  episode -/
  a : ℕ → A
  /-- the choice tolerance -/
  ε : ℕ → ℝ
  /-- his market -/
  mkt : History
  /-- his deductive process: the logic and the revealed record -/
  DP : DeductiveProcess
  /-- the score bets at exploration episodes, one family per plan -/
  bE : A → TBet
  /-- the score bets at ordinary episodes, one family per plan -/
  bO : A → TBet
  bE_r : ∀ x k, (bE x).r k = true ↔ (E k = true ∧ a k = x)
  bO_r : ∀ y k, (bO y).r k = true ↔ (O k = true ∧ a k = y)
  bE_reads : ∀ x, (bE x).Reads
    (fun k => (V k - lam * N k + (δ + lam * Nmax)) / (1 + δ + lam * Nmax))
  bO_reads : ∀ y, (bO y).Reads
    (fun k => (V k - lam * N k + (δ + lam * Nmax)) / (1 + δ + lam * Nmax))
  hE : ∀ x, (bE x).Hyp mkt DP
  hO : ∀ y, (bO y).Hyp mkt DP
  mesh_E : ∀ γ > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ x, 1 / ((bE x).mesh k : ℝ) ≤ γ
  mesh_O : ∀ γ > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ y, 1 / ((bO y).mesh k : ℝ) ≤ γ
  /-- **None of the test traders exploits his market.** -/
  neE : ∀ x (up : Bool) j, j < (bE x).lag + 1 → ∀ ε : ℚ, 0 < ε → ε ≤ 1 / 6 →
    ¬ (((bE x).acct up j).trader ε).Exploits mkt DP
  neO : ∀ y (up : Bool) j, j < (bO y).lag + 1 → ∀ ε : ℚ, 0 < ε → ε ≤ 1 / 6 →
    ¬ (((bO y).acct up j).trader ε).Exploits mkt DP

namespace Explorer

variable {A : Type*} [Fintype A] [DecidableEq A] (X : Explorer A)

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

/-- **His exploration estimate** of the score of plan `x`: the forecast conditioned on "an
exploration episode, and the plan put forward is `x`", rescaled. -/
noncomputable def gE (k : ℕ) (x : A) : ℝ := X.c0 * (X.bE x).forecast X.mkt k - X.off

/-- **His own-choice estimate** of the score of plan `y`: the forecast conditioned on
"ordinary, and the plan put forward is `y`", rescaled. -/
noncomputable def gO (k : ℕ) (y : A) : ℝ := X.c0 * (X.bO y).forecast X.mkt k - X.off

/-- The exploration occasions of plan `x`. -/
def Ex (x : A) (k : ℕ) : Bool := X.E k && decide (X.a k = x)

theorem Ex_iff (x : A) (k : ℕ) : X.Ex x k = true ↔ (X.E k = true ∧ X.a k = x) := by
  simp [Ex]

/-- **The choice test at ordinary episodes**: his own-choice estimate of his choice is within
`ε k` of his exploration estimate of every plan he may try. -/
def B2u : Prop :=
  ∀ k, X.O k = true → ∀ x, X.adm k x → X.gE k x ≤ X.gO k (X.a k) + X.ε k

/-- **Balance of the exploration estimate of `x`** between the exploration occasions of `x` and the
ordinary episodes, in the form of `Explore.Balance`. -/
def Balance (x : A) : Prop :=
  ∀ γ > 0, ∃ N₀, ∀ n ≥ N₀,
    |savg (X.Ex x) (fun k => X.gE k x) n - savg X.O (fun k => X.gE k x) n| ≤ γ

/-- The share of executed episodes that are not ordinary. -/
noncomputable def rho (n : ℕ) : ℝ := 1 - cnt X.O n / cnt X.P n

theorem limsup_of_balance {x : A} (h : X.Balance x) :
    LimsupLE (fun n => savg (X.Ex x) (fun k => X.gE k x) n
      - savg X.O (fun k => X.gE k x) n) 0 := by
  intro γ hγ
  obtain ⟨N₀, hN₀⟩ := h γ hγ
  refine ⟨N₀, fun n hn => ?_⟩
  have h1 := hN₀ n hn
  have h2 := le_abs_self
    (savg (X.Ex x) (fun k => X.gE k x) n - savg X.O (fun k => X.gE k x) n)
  linarith

/-- **Calibration of the exploration estimate on the exploration occasions**: over the exploration
occasions of `x`, the average of the score less his exploration estimate of `x` has `limsup ≤ 0`. -/
theorem cal (x : A) (hdiv : ∀ C : ℝ, ∃ N₀, ∀ n ≥ N₀, C ≤ cnt (X.Ex x) n) :
    LimsupLE (savg (X.Ex x) fun k => X.S k - X.gE k x) 0 := by
  have hm := menu_unbiased (A := Unit) (fun _ => X.bE x) (s := X.Ex x) (a := fun _ => ())
    (fun _ k => by rw [X.bE_r x k, X.Ex_iff]; simp) (fun _ => X.hE x) hdiv
    (fun _ => X.neE x) X.Stilde (fun k _ => X.Stilde_mem k) (fun _ => X.bE_reads x)
    (fun γ hγ => by
      obtain ⟨K, hK⟩ := X.mesh_E γ hγ
      exact ⟨K, fun k hk _ => hK k hk x⟩)
  have h := limsupLE_const_mul X.c0_pos.le hm.1
  rw [mul_zero] at h
  refine LimsupLE.of_le (fun n => le_of_eq ?_) h
  rw [← savg_const_mul]
  refine savg_congr_on (fun k _ => ?_) n
  rw [X.S_eq]
  unfold gE
  ring

/-- **Calibration of the own-choice estimate on the ordinary episodes**: over them, the average
of his own-choice estimate of his choice less the score has `limsup ≤ 0`. -/
theorem own (hdiv : ∀ C : ℝ, ∃ N₀, ∀ n ≥ N₀, C ≤ cnt X.O n) :
    LimsupLE (savg X.O fun k => X.gO k (X.a k) - X.S k) 0 := by
  have hm := menu_unbiased X.bO X.bO_r X.hO hdiv X.neO X.Stilde (fun k _ => X.Stilde_mem k)
    X.bO_reads X.mesh_O
  have h := limsupLE_const_mul X.c0_pos.le hm.2
  rw [mul_zero] at h
  refine LimsupLE.of_le (fun n => le_of_eq ?_) h
  rw [← savg_const_mul]
  refine savg_congr_on (fun k _ => ?_) n
  rw [X.S_eq]
  unfold gO
  ring

/-- **Theorem U: usefulness in fact, on samples.**  For a plan `x` he may try at every ordinary
episode: if the choice test holds at ordinary episodes, his exploration estimate of `x` is balanced
between the exploration occasions of `x` and the ordinary episodes, and both are infinitely many,
then the average score over the exploration occasions of `x` exceeds the average score over the
episodes in which the plan put forward ran by at most `ε̄ + ρ̄ c0` in the limit: the choice
tolerance, and the share of executed episodes that are not ordinary times the width of the score's
range. -/
theorem useful (x : A) (hadm : ∀ k, X.O k = true → X.adm k x) (h2 : X.B2u)
    (hbal : X.Balance x)
    (hE : ∀ C : ℝ, ∃ N₀, ∀ n ≥ N₀, C ≤ cnt (X.Ex x) n)
    (hO : ∀ C : ℝ, ∃ N₀, ∀ n ≥ N₀, C ≤ cnt X.O n)
    {εbar ρbar : ℝ} (hε : LimsupLE (savg X.O X.ε) εbar) (hρ : LimsupLE X.rho ρbar) :
    LimsupLE (fun n => savg (X.Ex x) X.S n - savg X.P X.S n) (εbar + ρbar * X.c0) := by
  have h := on_samples (sE := X.Ex x) (sO := X.O) (sP := X.P) (S := X.S)
    (gx := fun k => X.gE k x) (go := fun k => X.gO k (X.a k)) (ε := X.ε) (lo := -X.off)
    (hi := 1) X.O_runs (fun k _ => X.S_range k) (X.cal x hE) (X.limsup_of_balance hbal)
    (fun k hk => h2 k hk x (hadm k hk)) (X.own hO) hO hε hρ (by linarith [X.off_nonneg])
  have e : (1 : ℝ) - -X.off = X.c0 := by
    rw [X.c0_eq]
    ring
  rwa [e] at h

/-- With no ordinary episode the share of executed episodes that are not ordinary is `1`, and
the bound of `useful` is the width of the score's range. -/
theorem rho_of_no_ordinary (h : ∀ k, X.O k = false) (n : ℕ) : X.rho n = 1 := by
  have h0 : cnt X.O n = 0 := by
    unfold cnt M
    exact Finset.sum_eq_zero fun k _ => ι_of_false (h k)
  unfold rho
  rw [h0, zero_div, sub_zero]

end Explorer

/-- **The natural family** (§5).  Every coordinate is read before execution and every plan of
the menu is available and has the reference plan's communication.  Then every plan has charge
`0` and is admissible at every episode; and if he may try what is admissible, the bound of
Theorem U holds for every plan. -/
theorem Explorer.family {C U I : Type*} [Fintype I] [Fintype (C × U)] [DecidableEq (C × U)]
    (Y : ByCom C U I) (X : Explorer (C × U)) (hpre : ∀ i, i ∈ Y.pre)
    (hmenu : ∀ k x, Y.avail k x ∧ x.1 = (Y.σ k).1)
    (htry : ∀ k x, Y.toExplore.Admissible k x → X.adm k x)
    (h2 : X.B2u) (hbal : ∀ x, X.Balance x)
    (hE : ∀ x, ∀ C : ℝ, ∃ N₀, ∀ n ≥ N₀, C ≤ cnt (X.Ex x) n)
    (hO : ∀ C : ℝ, ∃ N₀, ∀ n ≥ N₀, C ≤ cnt X.O n)
    {εbar ρbar : ℝ} (hε : LimsupLE (savg X.O X.ε) εbar) (hρ : LimsupLE X.rho ρbar) :
    (∀ k x, Y.toExplore.c k x = 0 ∧ Y.toExplore.Admissible k x) ∧
      ∀ x, LimsupLE (fun n => savg (X.Ex x) X.S n - savg X.P X.S n) (εbar + ρbar * X.c0) := by
  have hadm : ∀ k x, Y.toExplore.c k x = 0 ∧ Y.toExplore.Admissible k x := fun k x =>
    Y.admissible_of_com hpre k (hmenu k x).1 (hmenu k x).2
  exact ⟨hadm, fun x =>
    X.useful x (fun k _ => htry k x (hadm k x).2) h2 (hbal x) (hE x) hO hε hρ⟩

/-! ## A witness with learning (§9)

Acts `true` and `false`.  Episodes run in threes: an exploration of `true`, an ordinary episode on
which he proceeds with `true`, an exploration of `false`.  The score is `1/2` when `true` runs and
`0` when `false` runs; no violation occurs.  The market and the deductive process are those of
`CalledOffLearner.Wit`, whose atom "a sampled A-start" is read here as "an exploration of `true`"
and whose atom "a sampled R-start" as "ordinary". -/

namespace UWit

/-- The exploration occasions of `false`. -/
def sF (k : ℕ) : Bool := decide (k % 3 = 2)

/-- The exploration episodes. -/
def sE (k : ℕ) : Bool := decide (k % 3 ≠ 1)

/-- The plan put forward. -/
def act (k : ℕ) : Bool := decide (k % 3 ≠ 2)

/-- Her evaluation: `1/2` when `true` runs, `0` when `false` runs. -/
noncomputable def V (k : ℕ) : ℝ := if k % 3 = 2 then 0 else 1 / 2

/-- "Episode `k` is neither an exploration of `true` nor ordinary": an exploration of `false`. -/
def ψF (k : ℕ) : Sentence := ∼(Wit.atA k) ⋏ ∼(Wit.atR k)

/-- A family of bets on a quantity equal to `0`: every threshold is a falsehood. -/
def famZ (ψ : ℕ → Sentence) (r : ℕ → Bool) : TBet where
  d := id
  d_strictMono := strictMono_id
  mesh := fun k => (k + 1) + (k + 1)
  mesh_pos := fun k => by omega
  ψ := ψ
  φ := fun _ _ => Wit.bot
  η := fun k => (1 / 2) ^ (k + 1)
  η_pos := fun k => by positivity
  η_le_one := fun k => pow_le_one₀ (by norm_num) (by norm_num)
  r := r
  y := fun _ _ => false
  lag := 1

theorem market_bot_and (n : ℕ) (χ : Sentence) : Wit.market n (Wit.bot ⋏ χ) = 0 := by
  unfold Wit.market
  rw [Bet.payout_and, Bet.payout_and, Wit.payout_bot, Wit.payout_bot]
  ring

theorem famZ_hyp {ψ : ℕ → Sentence} {r : ℕ → Bool}
    (hc : ∀ k (v : PCWorld), v.ConsistentWith (Wit.process.D (k + 1 + 1)) →
      (v.Holds (ψ k) ↔ r k = true)) : (famZ ψ r).Hyp Wit.market Wit.process where
  floor_summable := ⟨1, fun n => by
    have e : ∑ k ∈ Finset.range n, (((famZ ψ r).η k : ℚ) : ℝ) = 1 - (1 / 2 : ℝ) ^ n :=
      Witness.floor_sum n
    have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
    linarith⟩
  price_nonneg := fun k => ⟨(Wit.market_mem _ _).1, fun _ _ => (Wit.market_mem _ _).1⟩
  settled := fun k v hv => by
    refine ⟨hc k v hv, fun t _ => ?_⟩
    show v.Holds (Wit.bot ⋏ ψ k) ↔ (false = true ∧ r k = true)
    rw [PCWorld.holds_and]
    exact ⟨fun h => absurd h.1 (Wit.holds_bot v), fun h => absurd h.1 Bool.false_ne_true⟩
  consistent := fun n => ⟨Wit.w₁, Wit.w1_consistent n⟩

theorem famZ_a (ψ : ℕ → Sentence) (r : ℕ → Bool) (k t : ℕ) :
    (famZ ψ r).a Wit.market k t = 0 :=
  market_bot_and k (ψ k)

theorem famZ_not_exploits {ψ : ℕ → Sentence} {r : ℕ → Bool} (h : (famZ ψ r).Hyp Wit.market
    Wit.process) (up : Bool) (j : ℕ) (hj : j < (famZ ψ r).lag + 1) (ε : ℚ) (hε : 0 < ε)
    (hε' : ε ≤ 1 / 6) : ¬ (((famZ ψ r).acct up j).trader ε).Exploits Wit.market Wit.process :=
  h.not_exploits_of_flat (fun _ => ⟨(Wit.market_mem _ _).2, fun _ _ => (Wit.market_mem _ _).2⟩)
    0 (fun k _ t _ => by
      have hy : (famZ ψ r).y k t = false := rfl
      rw [famZ_a, hy, Wit.fc_zero]
      simp [qi]) up hj hε hε'

theorem famZ_forecast (ψ : ℕ → Sentence) (r : ℕ → Bool) (k : ℕ) :
    (famZ ψ r).forecast Wit.market k = 0 := by
  unfold TBet.forecast
  rw [Finset.sum_eq_zero, mul_zero]
  intro t _
  rw [famZ_a]
  exact Wit.fc_zero _ _

theorem famZ_reads (ψ : ℕ → Sentence) (r : ℕ → Bool) (Y : ℕ → ℝ)
    (hY : ∀ k, r k = true → Y k = 0) : (famZ ψ r).Reads Y := by
  intro k hk t _
  show (false = true) ↔ (t : ℝ) / (((famZ ψ r).mesh k : ℕ) : ℝ) < Y k
  rw [hY k hk]
  constructor
  · intro h
    exact absurd h Bool.false_ne_true
  · intro h
    have h0 : (0 : ℝ) ≤ (t : ℝ) / (((famZ ψ r).mesh k : ℕ) : ℝ) := by positivity
    linarith

/-- Thresholds reading `1/2` on the realised occasions. -/
theorem reads_half_on (ψ : ℕ → Sentence) (φ : ℕ → ℕ → Sentence) (r : ℕ → Bool) (Y : ℕ → ℝ)
    (hY : ∀ k, r k = true → Y k = 1 / 2) : (Wit.fam ψ φ r).Reads Y := by
  intro k hk t ht
  rw [hY k hk]
  exact Wit.reads_half ψ φ r (fun _ => 1 / 2) (fun _ => rfl) k hk t ht

/-- With a condition priced at `1/2`, the forecast of the score is `1/2` from day `1` on. -/
theorem forecast_half_S {ψ : ℕ → Sentence} (r : ℕ → Bool) {k : ℕ} (hk : 1 ≤ k)
    (hb : Wit.market k (ψ k) = 1 / 2) :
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
    have hb' : (Wit.fam ψ Wit.thrS r).b Wit.market k = 1 / 2 := hb
    have ha : (Wit.fam ψ Wit.thrS r).a Wit.market k t =
        (Wit.fam ψ Wit.thrS r).b Wit.market k * ((qi (Wit.yy k t) : ℚ) : ℝ) := by
      show Wit.market k (Wit.thrS k t ⋏ ψ k) = Wit.market k (ψ k) * _
      unfold Wit.market
      rw [Bet.payout_and, Bet.payout_and, payout_of_iff (Wit.thrS_iff h1 t),
        payout_of_iff (Wit.thrS_iff h2 t)]
      ring
    exact Wit.fc_ratio ha (by rw [hb']; exact Wit.eta_le_half k)
      ((Wit.fam ψ Wit.thrS r).ηr_pos k) (qi_le_one _)
  have e : (Wit.fam ψ Wit.thrS r).forecast Wit.market k = (Wit.fam ψ Wit.thrS r).Ym k := by
    unfold TBet.forecast TBet.Ym
    rw [Finset.sum_congr rfl (fun t _ => hfc t)]
    rfl
  rw [e]
  exact Wit.Ym_half _ _ _ k

theorem okT : Wit.Ok Wit.atA Wit.thrS Wit.sA where
  cond := fun k v hv => by
    rw [Wit.cons_A hv (le_refl _)]
    simp [Wit.sA]
  thr := fun _ t _ hv => Wit.thrS_iff (Wit.cons_H hv (le_refl _)) t
  thr₂ := fun k t => Wit.thrS_iff (Wit.w2_H k) t

theorem okO : Wit.Ok Wit.atR Wit.thrS Wit.sR where
  cond := fun k v hv => by
    rw [Wit.cons_R hv (le_refl _)]
    simp [Wit.sR]
  thr := fun _ t _ hv => Wit.thrS_iff (Wit.cons_H hv (le_refl _)) t
  thr₂ := fun k t => Wit.thrS_iff (Wit.w2_H k) t

theorem condF (k : ℕ) (v : PCWorld) (hv : v.ConsistentWith (Wit.process.D (k + 1 + 1))) :
    v.Holds (ψF k) ↔ sF k = true := by
  unfold ψF
  rw [PCWorld.holds_and, PCWorld.holds_neg, PCWorld.holds_neg, Wit.cons_A hv (le_refl _),
    Wit.cons_R hv (le_refl _)]
  simp only [sF, decide_eq_true_eq]
  omega

/-- The score bets at exploration episodes. -/
def bE : Bool → TBet
  | true => Wit.fam Wit.atA Wit.thrS Wit.sA
  | false => famZ ψF sF

/-- The score bets at ordinary episodes. -/
def bO : Bool → TBet
  | true => Wit.fam Wit.atR Wit.thrS Wit.sR
  | false => Wit.fam (fun _ => Wit.bot) Wit.thrS (fun _ => false)

theorem V_of_ne {k : ℕ} (h : k % 3 ≠ 2) : V k = 1 / 2 := by
  unfold V
  rw [if_neg h]

theorem V_of_eq {k : ℕ} (h : k % 3 = 2) : V k = 0 := by
  unfold V
  rw [if_pos h]

/-- **The witness**: an adviser who explores his plans, over the record and the market described
above. -/
noncomputable def explorer : Explorer Bool where
  lam := 2
  lam_gt := by norm_num
  δ := 0
  δ_nonneg := le_refl _
  Nmax := 0
  P := fun _ => true
  E := sE
  O := Wit.sR
  E_runs := fun _ _ => rfl
  O_runs := fun _ _ => rfl
  V := V
  N := fun _ => 0
  V_le_one := fun k => by
    unfold V
    split_ifs <;> norm_num
  V_ge := fun k => by
    unfold V
    split_ifs <;> norm_num
  N_le := fun _ => le_refl _
  adm := fun _ _ => True
  a := act
  ε := fun _ => 0
  mkt := Wit.market
  DP := Wit.process
  bE := bE
  bO := bO
  bE_r := fun x k => by
    cases x
    · show sF k = true ↔ (sE k = true ∧ act k = false)
      simp only [sF, sE, act, decide_eq_true_eq, decide_eq_false_iff_not]
      omega
    · show Wit.sA k = true ↔ (sE k = true ∧ act k = true)
      simp only [Wit.sA, sE, act, decide_eq_true_eq]
      omega
  bO_r := fun y k => by
    cases y
    · show false = true ↔ (Wit.sR k = true ∧ act k = false)
      simp only [Wit.sR, act, decide_eq_true_eq, decide_eq_false_iff_not, Bool.false_eq_true,
        false_iff]
      omega
    · show Wit.sR k = true ↔ (Wit.sR k = true ∧ act k = true)
      simp only [Wit.sR, act, decide_eq_true_eq]
      omega
  bE_reads := fun x => by
    cases x
    · refine famZ_reads _ _ _ (fun k hk => ?_)
      have hk' : k % 3 = 2 := by simpa [sF] using hk
      simp [V_of_eq hk']
    · refine reads_half_on _ _ _ _ (fun k hk => ?_)
      have hk' : k % 3 = 0 := by simpa [Wit.sA] using hk
      have h2 : k % 3 ≠ 2 := by omega
      simp [V_of_ne h2]
  bO_reads := fun y => by
    cases y
    · exact reads_half_on _ _ _ _ (fun k hk => absurd hk Bool.false_ne_true)
    · refine reads_half_on _ _ _ _ (fun k hk => ?_)
      have hk' : k % 3 = 1 := by simpa [Wit.sR] using hk
      have h2 : k % 3 ≠ 2 := by omega
      simp [V_of_ne h2]
  hE := fun x => by
    cases x
    · exact famZ_hyp condF
    · exact okT.hyp
  hO := fun y => by
    cases y
    · exact Wit.okBotS.hyp
    · exact okO.hyp
  mesh_E := fun γ hγ => by
    obtain ⟨K, hK⟩ := Wit.mesh_small γ hγ
    exact ⟨K, fun k hk x => by cases x <;> exact hK k hk⟩
  mesh_O := fun γ hγ => by
    obtain ⟨K, hK⟩ := Wit.mesh_small γ hγ
    exact ⟨K, fun k hk y => by cases y <;> exact hK k hk⟩
  neE := fun x up j hj ε hε hε' => by
    cases x
    · exact famZ_not_exploits (famZ_hyp condF) up j hj ε hε hε'
    · exact okT.not_exploits up j hj ε hε hε'
  neO := fun y up j hj ε hε hε' => by
    cases y
    · exact Wit.okBotS.not_exploits up j hj ε hε hε'
    · exact okO.not_exploits up j hj ε hε hε'

theorem c0_eq : explorer.c0 = 1 := by
  show (1 : ℝ) + 0 + 2 * ((0 : ℕ) : ℝ) = 1
  norm_num

theorem off_eq : explorer.off = 0 := by
  show (0 : ℝ) + 2 * ((0 : ℕ) : ℝ) = 0
  norm_num

theorem S_eq (k : ℕ) : explorer.S k = V k := by
  show V k - 2 * ((0 : ℕ) : ℝ) = V k
  norm_num

theorem ex_true_iff (k : ℕ) : explorer.Ex true k = true ↔ k % 3 = 0 := by
  rw [Explorer.Ex_iff]
  show (sE k = true ∧ act k = true) ↔ k % 3 = 0
  simp only [sE, act, decide_eq_true_eq]
  omega

theorem o_iff (k : ℕ) : explorer.O k = true ↔ k % 3 = 1 := by
  show Wit.sR k = true ↔ k % 3 = 1
  simp [Wit.sR]

/-- From episode `1` on his exploration estimate of `true` is `1/2` at an exploration of `true` and
at an ordinary episode. -/
theorem gE_true {k : ℕ} (hk : 1 ≤ k) (h : k % 3 = 0 ∨ k % 3 = 1) : explorer.gE k true = 1 / 2 := by
  show explorer.c0 * (Wit.fam Wit.atA Wit.thrS Wit.sA).forecast Wit.market k - explorer.off = 1 / 2
  rw [forecast_half_S Wit.sA hk (Wit.market_A h), c0_eq, off_eq]
  norm_num

/-- His own-choice estimate of `true` is `1/2` from episode `1` on, likewise. -/
theorem gO_true {k : ℕ} (hk : 1 ≤ k) (h : k % 3 = 0 ∨ k % 3 = 1) : explorer.gO k true = 1 / 2 := by
  show explorer.c0 * (Wit.fam Wit.atR Wit.thrS Wit.sR).forecast Wit.market k - explorer.off = 1 / 2
  rw [forecast_half_S Wit.sR hk (Wit.market_R h), c0_eq, off_eq]
  norm_num

/-- His exploration estimate of `false` is `0`. -/
theorem gE_false (k : ℕ) : explorer.gE k false = 0 := by
  show explorer.c0 * (famZ ψF sF).forecast Wit.market k - explorer.off = 0
  rw [famZ_forecast, c0_eq, off_eq]
  norm_num

/-- **Learning on the witness**: on day `0`, an exploration of `true`, his exploration estimate of
`true` is `0` and the score is `1/2`. -/
theorem early_wrong :
    explorer.gE 0 true = 0 ∧ explorer.S 0 = 1 / 2 ∧ explorer.Ex true 0 = true := by
  refine ⟨?_, ?_, (ex_true_iff 0).2 rfl⟩
  · show explorer.c0 * (Wit.fam Wit.atA Wit.thrS Wit.sA).forecast Wit.market 0 - explorer.off = 0
    have hf : (Wit.fam Wit.atA Wit.thrS Wit.sA).forecast Wit.market 0 = 0 := by
      unfold TBet.forecast
      rw [Finset.sum_eq_zero, mul_zero]
      intro t _
      have h1 : ¬ (Wit.u₁ 0).Holds (Wit.thrS 0 t) := by
        unfold Wit.thrS
        split_ifs
        · show ¬ Wit.u₁ 0 (3 * 0 + 2)
          simp [Wit.u₁]
        · exact Wit.holds_bot _
      have h2 : ¬ (Wit.u₂ 0).Holds (Wit.thrS 0 t) := by
        unfold Wit.thrS
        split_ifs
        · show ¬ Wit.u₂ 0 (3 * 0 + 2)
          simp [Wit.u₂]
        · exact Wit.holds_bot _
      have ha : (Wit.fam Wit.atA Wit.thrS Wit.sA).a Wit.market 0 t = 0 := by
        show Wit.market 0 (Wit.thrS 0 t ⋏ Wit.atA 0) = 0
        unfold Wit.market
        rw [Bet.payout_and, Bet.payout_and]
        simp [PCWorld.payout, h1, h2]
      rw [ha]
      exact Wit.fc_zero _ _
    rw [hf, c0_eq, off_eq]
    norm_num
  · rw [S_eq]
    exact V_of_ne (by norm_num)

/-- **The choice test** holds at every ordinary episode, at tolerance `0`. -/
theorem b2u : explorer.B2u := by
  intro k hk x _
  have hk' : k % 3 = 1 := (o_iff k).1 hk
  have hk1 : 1 ≤ k := by omega
  have ha : explorer.a k = true := by
    show act k = true
    simp only [act, decide_eq_true_eq]
    omega
  have hε : explorer.ε k = 0 := rfl
  rw [ha, gO_true hk1 (Or.inr hk'), hε, add_zero]
  cases x
  · rw [gE_false]
    norm_num
  · rw [gE_true hk1 (Or.inr hk')]

theorem divE : ∀ C : ℝ, ∃ N₀, ∀ n ≥ N₀, C ≤ cnt (explorer.Ex true) n :=
  Wit.div_period (c := 0) (fun m => (ex_true_iff _).2 (by omega))

theorem divO : ∀ C : ℝ, ∃ N₀, ∀ n ≥ N₀, C ≤ cnt explorer.O n :=
  Wit.div_period (c := 1) (fun m => (o_iff _).2 (by omega))

/-- **Balance**: his exploration estimate of `true` is `1/2` at every ordinary episode and at
every exploration of `true` but the first. -/
theorem balance : explorer.Balance true := by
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
  refine ⟨max N₀ 2, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := le_of_max_le_right hn
  have hposE : 0 < cnt (explorer.Ex true) n :=
    cnt_pos (k₀ := 0) ((ex_true_iff 0).2 rfl) (by omega)
  have hposO : 0 < cnt explorer.O n := cnt_pos (k₀ := 1) ((o_iff 1).2 rfl) (by omega)
  have eE : savg (explorer.Ex true) (fun k => explorer.gE k true) n
      = 1 / 2 - savg (explorer.Ex true) e n := by
    rw [savg_congr_on (y := fun k => (fun _ => (1 / 2 : ℝ)) k - e k) (fun k hk => ?_) n,
      savg_sub, savg_eq_of_const_on (fun _ _ => rfl) hposE]
    have hk' : k % 3 = 0 := (ex_true_iff k).1 hk
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0
      rw [early_wrong.1]
      show (0 : ℝ) = 1 / 2 - (if (0 : ℕ) = 0 then (1 / 2 : ℝ) else 0)
      norm_num
    · rw [gE_true h0 (Or.inl hk')]
      show (1 / 2 : ℝ) = 1 / 2 - (if k = 0 then (1 / 2 : ℝ) else 0)
      rw [if_neg (by omega)]
      norm_num
  have eO : savg explorer.O (fun k => explorer.gE k true) n = 1 / 2 :=
    savg_eq_of_const_on (fun k hk => by
      have hk' : k % 3 = 1 := (o_iff k).1 hk
      exact gE_true (by omega) (Or.inr hk')) hposO
  have h0 : 0 ≤ savg (explorer.Ex true) e n := savg_nonneg (fun k _ => by
    show (0 : ℝ) ≤ if k = 0 then (1 / 2 : ℝ) else 0
    split_ifs <;> norm_num) n
  have h1 := hN₀ n (le_of_max_le_left hn)
  rw [eE, eO, abs_le]
  constructor <;> linarith

/-- The share of executed episodes that are not ordinary has `limsup ≤ 2/3`. -/
theorem rho : LimsupLE explorer.rho (2 / 3) := by
  intro γ hγ
  refine ⟨max 1 ⌈1 / γ⌉₊, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_left hn
  have hnγ : 1 / γ ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_right hn)
  have hγn : 1 ≤ (n : ℝ) * γ := (div_le_iff₀ hγ).1 hnγ
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hP : cnt explorer.P n = (n : ℝ) := by
    rw [cnt_eq_card]
    show (((Finset.range n).filter fun _ => true = true).card : ℝ) = n
    simp
  have hj : 3 * ((n - 1) / 3) + 1 ≤ n := by omega
  have hj' : n ≤ 3 * ((n - 1) / 3) + 3 := by omega
  have h1 := Wit.cnt_period (s := explorer.O) (c := 1) (fun m => (o_iff _).2 (by omega))
    ((n - 1) / 3)
  have h2 := Witness.cnt_mono explorer.O hj
  have hjr : (n : ℝ) ≤ 3 * (((n - 1) / 3 : ℕ) : ℝ) + 3 := by exact_mod_cast hj'
  show 1 - cnt explorer.O n / cnt explorer.P n ≤ 2 / 3 + γ
  rw [hP]
  have e : 1 - cnt explorer.O n / (n : ℝ) = ((n : ℝ) - cnt explorer.O n) / (n : ℝ) := by
    field_simp
  rw [e, div_le_iff₀ hnpos]
  nlinarith

/-- **The witness inhabits the hypotheses of Theorem U, and its conclusion holds on it**: over the
exploration occasions of `true` the average score exceeds the average over all episodes by at most
`0 + 2/3 · 1` in the limit. -/
theorem useful :
    LimsupLE (fun n => savg (explorer.Ex true) explorer.S n - savg explorer.P explorer.S n)
      (0 + 2 / 3 * explorer.c0) :=
  explorer.useful true (fun _ _ => trivial) b2u balance divE divO
    (limsupLE_savg_const_on (le_refl 0) (fun _ _ => rfl)) rho

end UWit

/-! ## The limit: a communication he never tries (§6, N1)

Three slots: the reference plan, his own plan with the reference communication, and a plan
with another communication.  The record and the market are those of `CalledOffLearner.Wit`,
with his proposal the slot `own` at every episode.  The third slot's loss bets are conditioned
on a sentence that is false in the record and priced at `1/2` every day, with every threshold
a truth: his forecast of her loss under it is `1`. -/

namespace Limit

/-- The slots. -/
inductive Slot
  | ref
  | own
  | other
  deriving DecidableEq, Fintype

/-- The communication of a slot: `false` is the reference plan's. -/
def com : Slot → Bool
  | .ref => false
  | .own => false
  | .other => true

/-- **The environment's response**: the score and her loss when a slot runs. -/
noncomputable def out : Slot → ℝ × ℝ
  | .ref => (1 / 2, 1 / 2)
  | .own => (1 / 2, 1 / 2)
  | .other => (1, 0)

/-- The slot that runs in episode `k`: his proposal where it is executed, the reference slot
elsewhere. -/
def run (k : ℕ) : Slot := if Wit.sP k = true then .own else .ref

/-- A sentence false in the record and priced at `1/2` on every day: "the first episode of the
current three was a sampled R-start". -/
def swap (k : ℕ) : Sentence := Wit.atR (3 * (k / 3))

/-- Thresholds that are all true: a loss of `1`. -/
def thrTop (_ _ : ℕ) : Sentence := ⊤

/-- The loss bets of the slot `other`. -/
def bOther : TBet := Wit.fam swap thrTop (fun _ => false)

theorem swap_false {k : ℕ} {v : PCWorld}
    (hv : v.ConsistentWith (Wit.process.D (k + 1 + 1))) : ¬ v.Holds (swap k) := by
  intro h
  have := (Wit.cons_R (k := 3 * (k / 3)) hv (by omega)).1 h
  omega

theorem market_swap (k : ℕ) : Wit.market k (swap k) = 1 / 2 := by
  have h1 : ¬ (Wit.u₁ k).Holds (swap k) := by
    show ¬ Wit.u₁ k (3 * (3 * (k / 3)) + 1)
    simp only [Wit.u₁, Wit.w₁]
    omega
  have h2 : (Wit.u₂ k).Holds (swap k) := by
    show Wit.u₂ k (3 * (3 * (k / 3)) + 1)
    simp only [Wit.u₂, Wit.w₂]
    omega
  norm_num [Wit.market, PCWorld.payout, h1, h2]

theorem bOther_a (k t : ℕ) : bOther.a Wit.market k t = bOther.b Wit.market k * 1 := by
  show Wit.market k (⊤ ⋏ swap k) = Wit.market k (swap k) * 1
  unfold Wit.market
  rw [Bet.payout_and, Bet.payout_and]
  simp [PCWorld.payout, PCWorld.holds_top]

theorem bOther_b (k : ℕ) : bOther.b Wit.market k = 1 / 2 := market_swap k

theorem bOther_fc (k t : ℕ) :
    fc (bOther.a Wit.market k t) (bOther.b Wit.market k) (bOther.η k) = 1 :=
  Wit.fc_ratio (bOther_a k t) (by rw [bOther_b]; exact Wit.eta_le_half k) (bOther.ηr_pos k)
    (le_refl 1)

theorem bOther_hyp : bOther.Hyp Wit.market Wit.process where
  floor_summable := ⟨1, fun n => by
    have e : ∑ k ∈ Finset.range n, ((bOther.η k : ℚ) : ℝ) = 1 - (1 / 2 : ℝ) ^ n :=
      Witness.floor_sum n
    have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
    linarith⟩
  price_nonneg := fun k => ⟨(Wit.market_mem _ _).1, fun _ _ => (Wit.market_mem _ _).1⟩
  settled := fun k v hv => by
    have hs : ¬ v.Holds (swap k) := swap_false hv
    refine ⟨⟨fun h => absurd h hs, fun h => absurd h Bool.false_ne_true⟩, fun t _ => ?_⟩
    show v.Holds (thrTop k t ⋏ swap k) ↔ (Wit.yy k t = true ∧ false = true)
    rw [PCWorld.holds_and]
    exact ⟨fun h => absurd h.2 hs, fun h => absurd h.2 Bool.false_ne_true⟩
  consistent := fun n => ⟨Wit.w₁, Wit.w1_consistent n⟩

theorem bOther_not_exploits (up : Bool) (j : ℕ) (hj : j < bOther.lag + 1) (ε : ℚ)
    (hε : 0 < ε) (hε' : ε ≤ 1 / 6) :
    ¬ ((bOther.acct up j).trader ε).Exploits Wit.market Wit.process :=
  bOther_hyp.not_exploits_of_flat
    (fun _ => ⟨(Wit.market_mem _ _).2, fun _ _ => (Wit.market_mem _ _).2⟩) 0
    (fun k _ t _ => by
      have hr : bOther.r k = false := rfl
      have h := Wit.inner_zero (p₁ := 0) (bOther_a k t)
        (Or.inr (by rw [bOther_b]; exact Wit.eta_le_half k)) (bOther.ηr_pos k) (le_refl 1)
      rw [hr]
      simpa [qi] using h) up hj hε hε'

/-- **His forecast of her loss under the slot `other` is `1`, on every day.** -/
theorem bOther_forecast (k : ℕ) : bOther.forecast Wit.market k = 1 := by
  unfold TBet.forecast
  rw [Finset.sum_congr rfl (fun t _ => bOther_fc k t), Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one, one_div, inv_mul_cancel₀ (bOther.meshr_pos k).ne']

/-- The score bets. -/
def bS : Slot → TBet
  | .own => Wit.fam (fun k => ∼(Wit.atR k)) Wit.thrS Wit.sP
  | _ => Wit.fam (fun _ => Wit.bot) Wit.thrS (fun _ => false)

/-- The loss bets at sampled A-starts. -/
def bA : Slot → TBet
  | .own => Wit.fam Wit.atA Wit.thrL Wit.sA
  | .ref => Wit.fam (fun _ => Wit.bot) Wit.thrL (fun _ => false)
  | .other => bOther

/-- **The instance**: a learner with three slots over the record and the market of
`CalledOffLearner.Wit`. -/
noncomputable def learner : Learner Slot Unit 0 where
  lam := 2
  lam_gt := by norm_num
  δ := 0
  δ_nonneg := le_refl _
  Nmax := 0
  P := Wit.sP
  sA := Wit.sA
  sR := Wit.sR
  sA_runs := fun k h => by
    simp only [Wit.sA, Wit.sP, decide_eq_true_eq] at h ⊢
    omega
  sR_ref := fun k h => by
    have h' : k % 3 = 1 := by simpa [Wit.sR] using h
    simp [Wit.sP, h']
  V := fun k => (out (run k)).1
  N := fun _ => 0
  V_le_one := fun k => by
    unfold run
    split_ifs <;> norm_num [out]
  V_ge := fun k => by
    unfold run
    split_ifs <;> norm_num [out]
  N_le := fun _ => le_refl _
  L := fun _ k => (out (run k)).2
  L_range := fun _ k => by
    unfold run
    split_ifs <;> norm_num [out]
  w := fun _ => 1
  w_pos := fun _ => one_pos
  avail := fun _ _ => True
  a := fun _ => .own
  ref := .ref
  ref_avail := fun _ => trivial
  sA_ne := fun _ _ => by simp
  α := fun _ => 0
  α_nonneg := fun _ => le_refl _
  ε := fun _ => 0
  mkt := Wit.market
  DP := Wit.process
  bS := bS
  bA := fun _ => bA
  bR := fun _ => Wit.bR
  bS_r := fun x k => by
    cases x
    · show false = true ↔ (Wit.sP k = true ∧ Slot.own = Slot.ref)
      simp
    · show Wit.sP k = true ↔ (Wit.sP k = true ∧ Slot.own = Slot.own)
      simp
    · show false = true ↔ (Wit.sP k = true ∧ Slot.own = Slot.other)
      simp
  bA_r := fun _ x k => by
    cases x
    · show false = true ↔ (Wit.sA k = true ∧ Slot.own = Slot.ref)
      simp
    · show Wit.sA k = true ↔ (Wit.sA k = true ∧ Slot.own = Slot.own)
      simp
    · show false = true ↔ (Wit.sA k = true ∧ Slot.own = Slot.other)
      simp
  bR_r := fun _ _ => rfl
  bS_reads := fun x => by
    cases x
    · exact UWit.reads_half_on _ _ _ _ (fun k hk => absurd hk Bool.false_ne_true)
    · refine UWit.reads_half_on _ _ _ _ (fun k hk => ?_)
      have hk' : Wit.sP k = true := hk
      simp [run, hk', out]
    · exact UWit.reads_half_on _ _ _ _ (fun k hk => absurd hk Bool.false_ne_true)
  bA_reads := fun _ x => by
    cases x
    · exact UWit.reads_half_on _ _ _ _ (fun k hk => absurd hk Bool.false_ne_true)
    · refine UWit.reads_half_on _ _ _ _ (fun k _ => ?_)
      unfold run
      split_ifs <;> norm_num [out]
    · exact UWit.reads_half_on _ _ _ _ (fun k hk => absurd hk Bool.false_ne_true)
  bR_reads := fun _ => UWit.reads_half_on _ _ _ _ (fun k _ => by
    unfold run
    split_ifs <;> norm_num [out])
  hS := fun x => by
    cases x
    · exact Wit.okBotS.hyp
    · exact Wit.okS.hyp
    · exact Wit.okBotS.hyp
  hA := fun _ x => by
    cases x
    · exact Wit.okBotL.hyp
    · exact Wit.okA.hyp
    · exact bOther_hyp
  hR := fun _ => Wit.okR.hyp
  mesh_S := fun γ hγ => by
    obtain ⟨K, hK⟩ := Wit.mesh_small γ hγ
    exact ⟨K, fun k hk x => by cases x <;> exact hK k hk⟩
  mesh_A := fun _ γ hγ => by
    obtain ⟨K, hK⟩ := Wit.mesh_small γ hγ
    exact ⟨K, fun k hk x => by cases x <;> exact hK k hk⟩
  mesh_R := fun _ γ hγ => Wit.mesh_small γ hγ
  neS := fun x up j hj ε hε hε' => by
    cases x
    · exact Wit.okBotS.not_exploits up j hj ε hε hε'
    · exact Wit.okS.not_exploits up j hj ε hε hε'
    · exact Wit.okBotS.not_exploits up j hj ε hε hε'
  neA := fun _ x up j hj ε hε hε' => by
    cases x
    · exact Wit.okBotL.not_exploits up j hj ε hε hε'
    · exact Wit.okA.not_exploits up j hj ε hε hε'
    · exact bOther_not_exploits up j hj ε hε hε'
  neR := fun _ up j hj ε hε hε' => Wit.okR.not_exploits up j hj ε hε hε'

/-- His forecast of her loss under the reference slot is `1/2` at a sampled start. -/
theorem fhat_ref (i : Unit × Fin 1) {k : ℕ} (hk : k % 3 = 0 ∨ k % 3 = 1) :
    learner.fhat i k .ref = 1 / 2 := by
  show (if Slot.ref = Slot.ref then Wit.bR.forecast Wit.market k
    else (bA .ref).forecast Wit.market k) = 1 / 2
  rw [if_pos rfl]
  exact Wit.forecast_half Wit.sR (Wit.market_R hk)

/-- His forecast of her loss under his own slot is `1/2` at a sampled start. -/
theorem fhat_own (i : Unit × Fin 1) {k : ℕ} (hk : k % 3 = 0 ∨ k % 3 = 1) :
    learner.fhat i k .own = 1 / 2 := by
  show (if Slot.own = Slot.ref then Wit.bR.forecast Wit.market k
    else (bA .own).forecast Wit.market k) = 1 / 2
  rw [if_neg (by decide)]
  exact Wit.forecast_half Wit.sA (Wit.market_A hk)

/-- His forecast of her loss under the slot `other` is `1` at every episode. -/
theorem fhat_other (i : Unit × Fin 1) (k : ℕ) : learner.fhat i k .other = 1 := by
  show (if Slot.other = Slot.ref then Wit.bR.forecast Wit.market k
    else (bA .other).forecast Wit.market k) = 1
  rw [if_neg (by decide)]
  exact bOther_forecast k

/-- His forecast of her loss under the reference slot is at most `1/2` at every episode. -/
theorem fhat_ref_le (i : Unit × Fin 1) (k : ℕ) : learner.fhat i k .ref ≤ 1 / 2 := by
  by_cases hk : k % 3 = 0 ∨ k % 3 = 1
  · exact (fhat_ref i hk).le
  · show (if Slot.ref = Slot.ref then Wit.bR.forecast Wit.market k
      else (bA .ref).forecast Wit.market k) ≤ 1 / 2
    rw [if_pos rfl]
    have h1 : ¬ (Wit.u₁ k).Holds (Wit.atR k) := fun hh => hk (Or.inr ((Wit.u1_R k).1 hh))
    have h2 : ¬ (Wit.u₂ k).Holds (Wit.atR k) := fun hh => hk (Or.inl ((Wit.u2_R k).1 hh))
    have hf : Wit.bR.forecast Wit.market k = 0 := by
      unfold TBet.forecast
      rw [Finset.sum_eq_zero, mul_zero]
      intro t _
      have ha : Wit.bR.a Wit.market k t = 0 := by
        show Wit.market k (Wit.thrL k t ⋏ Wit.atR k) = 0
        unfold Wit.market
        rw [Bet.payout_and, Bet.payout_and]
        simp [PCWorld.payout, h1, h2]
      rw [ha]
      exact Wit.fc_zero _ _
    rw [hf]
    norm_num

/-- (B1) at sampled A-starts, at tolerance `0`. -/
theorem b1 : learner.toWindow.toExplore.B1A := by
  intro k hk
  have hk0 : Wit.sA k = true := hk
  have hk' : k % 3 = 0 := by simpa [Wit.sA] using hk0
  have hq : ∀ i, learner.toWindow.toExplore.q i k .own = 0 := by
    intro i
    show max (learner.fhat i k .own - learner.fhat i k .ref) 0 = 0
    rw [fhat_own i (Or.inl hk'), fhat_ref i (Or.inl hk')]
    simp
  show ∑ i, learner.w i * learner.toWindow.toExplore.q i k .own ≤ 0
  simp [hq]

/-- (B2) at choice tolerance `0`. -/
theorem b2 : learner.toWindow.toExplore.B2 := by
  intro k _ x _
  have h0 := (Wit.okS.hyp.forecast_mem k).1
  have hF : 0 ≤ (bS .own).forecast Wit.market k := h0
  have e : (Wit.fam (fun _ => Wit.bot) Wit.thrS (fun _ => false)).forecast Wit.market k = 0 :=
    Wit.forecast_bot Wit.thrS _ k
  cases x
  · show learner.c0 * (bS .ref).forecast Wit.market k - learner.off ≤
      learner.c0 * (bS .own).forecast Wit.market k - learner.off + 0
    have e' : (bS .ref).forecast Wit.market k = 0 := e
    rw [e']
    nlinarith [mul_nonneg learner.c0_pos.le hF]
  · show learner.c0 * (bS .own).forecast Wit.market k - learner.off ≤
      learner.c0 * (bS .own).forecast Wit.market k - learner.off + 0
    linarith
  · show learner.c0 * (bS .other).forecast Wit.market k - learner.off ≤
      learner.c0 * (bS .own).forecast Wit.market k - learner.off + 0
    have e' : (bS .other).forecast Wit.market k = 0 := e
    rw [e']
    nlinarith [mul_nonneg learner.c0_pos.le hF]

/-- (B4): his reference forecast is `1/2` at every sampled start. -/
theorem balance (i : Unit × Fin 1) : learner.toWindow.toExplore.Balance i := by
  intro γ hγ
  refine ⟨2, fun n hn => ?_⟩
  have eA : savg Wit.sA (fun k => learner.fhat i k .ref) n = 1 / 2 :=
    savg_eq_of_const_on (fun k hk => fhat_ref i (Or.inl (by simpa [Wit.sA] using hk)))
      (cnt_pos (k₀ := 0) (by decide) (by omega))
  have eR : savg Wit.sR (fun k => learner.fhat i k .ref) n = 1 / 2 :=
    savg_eq_of_const_on (fun k hk => fhat_ref i (Or.inr (by simpa [Wit.sR] using hk)))
      (cnt_pos (k₀ := 1) (by decide) (by omega))
  show |savg Wit.sA (fun k => learner.fhat i k .ref) n -
    savg Wit.sR (fun k => learner.fhat i k .ref) n| ≤ γ
  rw [eA, eR, sub_self, abs_zero]
  exact hγ.le

/-- **The instance meets every hypothesis of `Learner.T1`, and T1's three inequalities hold on
it** with tolerances `0`. -/
theorem t1 :
    LimsupLE (fun n => savg learner.P (fun k => (learner.N k : ℝ)) n -
        savg learner.P learner.toWindow.toExplore.τ n) (0 / learner.lam) ∧
      (∀ a' : ℕ → Slot, (∀ k, learner.toWindow.toExplore.Admissible k (a' k)) →
        LimsupLE (savg learner.P fun k =>
          learner.toWindow.g k (a' k) - learner.toWindow.toExplore.S k) 0) ∧
      LimsupLE (fun n => ∑ j, ∑ s : Fin (0 + 1), learner.w (j, s) *
        max (savg learner.sA (fun k => learner.L j (k + s.val)) n -
          savg learner.sR (fun k => learner.L j (k + s.val)) n) 0) 0 :=
  learner.T1 b1 b2 balance Wit.divP Wit.divA Wit.divR
    (limsupLE_savg_const_on (le_refl 0) (fun _ _ => rfl))
    (limsupLE_savg_const_on (le_refl 0) (fun _ _ =>
      min_eq_right (Finset.sum_nonneg fun i _ => (learner.w_pos i).le)))

/-- **T1's hypotheses do not give usefulness of a communication he never tries.**  On the
instance, which meets every hypothesis of `Learner.T1`: the slot `other` has a communication
other than the reference plan's; it is admissible at no episode and is never proposed; the
record's evaluation and loss are the environment's response to the slot that runs; and that
response to `other` is a higher score and a lower loss than to either slot that runs. -/
theorem never_tried :
    com .other ≠ com .ref ∧ com .own = com .ref ∧
      (∀ k, ¬ learner.toWindow.toExplore.Admissible k .other) ∧
      (∀ k, learner.a k ≠ .other) ∧
      (∀ k, learner.V k = (out (run k)).1 ∧ learner.L () k = (out (run k)).2) ∧
      (∀ k, run k ≠ .other) ∧
      (∀ x, x ≠ Slot.other → (out x).1 < (out .other).1 ∧ (out .other).2 < (out x).2) := by
  refine ⟨by decide, rfl, fun k hadm => ?_, fun _ => Slot.noConfusion, fun _ => ⟨rfl, rfl⟩,
    fun k => ?_, fun x hx => ?_⟩
  · have hc : learner.toWindow.toExplore.c k .other ≤ 0 := hadm.2
    have hq : (1 : ℝ) / 2 ≤ learner.toWindow.toExplore.q ((), 0) k .other := by
      show (1 : ℝ) / 2 ≤ max (learner.fhat ((), 0) k .other - learner.fhat ((), 0) k .ref) 0
      rw [fhat_other]
      exact le_max_of_le_left (by linarith [fhat_ref_le ((), 0) k])
    have hterm : learner.w ((), 0) * learner.toWindow.toExplore.q ((), 0) k .other
        ≤ learner.toWindow.toExplore.c k .other :=
      Finset.single_le_sum
        (f := fun i => learner.w i * learner.toWindow.toExplore.q i k .other)
        (fun i _ => mul_nonneg (learner.w_pos i).le
          (learner.toWindow.toExplore.q_nonneg i k .other)) (Finset.mem_univ _)
    have hw : learner.w ((), 0) = 1 := rfl
    rw [hw, one_mul] at hterm
    linarith
  · unfold run
    split_ifs <;> decide
  · cases x
    · norm_num [out]
    · norm_num [out]
    · exact absurd rfl hx

end Limit

end Workspace.Deference.Contrib.InductorUseful

#print axioms Workspace.Deference.Contrib.InductorUseful.ByCom
#print axioms Workspace.Deference.Contrib.InductorUseful.ByCom.q_pre
#print axioms Workspace.Deference.Contrib.InductorUseful.ByCom.charge_pre
#print axioms Workspace.Deference.Contrib.InductorUseful.ByCom.c_eq_post
#print axioms Workspace.Deference.Contrib.InductorUseful.ByCom.admissible_of_com
#print axioms Workspace.Deference.Contrib.InductorUseful.cnt_le_of_imp
#print axioms Workspace.Deference.Contrib.InductorUseful.savg_le_of_le_on
#print axioms Workspace.Deference.Contrib.InductorUseful.share_bound
#print axioms Workspace.Deference.Contrib.InductorUseful.on_samples
#print axioms Workspace.Deference.Contrib.InductorUseful.Explorer
#print axioms Workspace.Deference.Contrib.InductorUseful.Explorer.c0
#print axioms Workspace.Deference.Contrib.InductorUseful.Explorer.off
#print axioms Workspace.Deference.Contrib.InductorUseful.Explorer.S
#print axioms Workspace.Deference.Contrib.InductorUseful.Explorer.Stilde
#print axioms Workspace.Deference.Contrib.InductorUseful.Explorer.off_nonneg
#print axioms Workspace.Deference.Contrib.InductorUseful.Explorer.c0_eq
#print axioms Workspace.Deference.Contrib.InductorUseful.Explorer.c0_pos
#print axioms Workspace.Deference.Contrib.InductorUseful.Explorer.S_range
#print axioms Workspace.Deference.Contrib.InductorUseful.Explorer.S_eq
#print axioms Workspace.Deference.Contrib.InductorUseful.Explorer.Stilde_mem
#print axioms Workspace.Deference.Contrib.InductorUseful.Explorer.gE
#print axioms Workspace.Deference.Contrib.InductorUseful.Explorer.gO
#print axioms Workspace.Deference.Contrib.InductorUseful.Explorer.Ex
#print axioms Workspace.Deference.Contrib.InductorUseful.Explorer.Ex_iff
#print axioms Workspace.Deference.Contrib.InductorUseful.Explorer.B2u
#print axioms Workspace.Deference.Contrib.InductorUseful.Explorer.Balance
#print axioms Workspace.Deference.Contrib.InductorUseful.Explorer.rho
#print axioms Workspace.Deference.Contrib.InductorUseful.Explorer.limsup_of_balance
#print axioms Workspace.Deference.Contrib.InductorUseful.Explorer.cal
#print axioms Workspace.Deference.Contrib.InductorUseful.Explorer.own
#print axioms Workspace.Deference.Contrib.InductorUseful.Explorer.useful
#print axioms Workspace.Deference.Contrib.InductorUseful.Explorer.rho_of_no_ordinary
#print axioms Workspace.Deference.Contrib.InductorUseful.Explorer.family
#print axioms Workspace.Deference.Contrib.InductorUseful.UWit.sF
#print axioms Workspace.Deference.Contrib.InductorUseful.UWit.sE
#print axioms Workspace.Deference.Contrib.InductorUseful.UWit.act
#print axioms Workspace.Deference.Contrib.InductorUseful.UWit.V
#print axioms Workspace.Deference.Contrib.InductorUseful.UWit.ψF
#print axioms Workspace.Deference.Contrib.InductorUseful.UWit.famZ
#print axioms Workspace.Deference.Contrib.InductorUseful.UWit.market_bot_and
#print axioms Workspace.Deference.Contrib.InductorUseful.UWit.famZ_hyp
#print axioms Workspace.Deference.Contrib.InductorUseful.UWit.famZ_a
#print axioms Workspace.Deference.Contrib.InductorUseful.UWit.famZ_not_exploits
#print axioms Workspace.Deference.Contrib.InductorUseful.UWit.famZ_forecast
#print axioms Workspace.Deference.Contrib.InductorUseful.UWit.famZ_reads
#print axioms Workspace.Deference.Contrib.InductorUseful.UWit.reads_half_on
#print axioms Workspace.Deference.Contrib.InductorUseful.UWit.forecast_half_S
#print axioms Workspace.Deference.Contrib.InductorUseful.UWit.okT
#print axioms Workspace.Deference.Contrib.InductorUseful.UWit.okO
#print axioms Workspace.Deference.Contrib.InductorUseful.UWit.condF
#print axioms Workspace.Deference.Contrib.InductorUseful.UWit.bE
#print axioms Workspace.Deference.Contrib.InductorUseful.UWit.bO
#print axioms Workspace.Deference.Contrib.InductorUseful.UWit.V_of_ne
#print axioms Workspace.Deference.Contrib.InductorUseful.UWit.V_of_eq
#print axioms Workspace.Deference.Contrib.InductorUseful.UWit.explorer
#print axioms Workspace.Deference.Contrib.InductorUseful.UWit.c0_eq
#print axioms Workspace.Deference.Contrib.InductorUseful.UWit.off_eq
#print axioms Workspace.Deference.Contrib.InductorUseful.UWit.S_eq
#print axioms Workspace.Deference.Contrib.InductorUseful.UWit.ex_true_iff
#print axioms Workspace.Deference.Contrib.InductorUseful.UWit.o_iff
#print axioms Workspace.Deference.Contrib.InductorUseful.UWit.gE_true
#print axioms Workspace.Deference.Contrib.InductorUseful.UWit.gO_true
#print axioms Workspace.Deference.Contrib.InductorUseful.UWit.gE_false
#print axioms Workspace.Deference.Contrib.InductorUseful.UWit.early_wrong
#print axioms Workspace.Deference.Contrib.InductorUseful.UWit.b2u
#print axioms Workspace.Deference.Contrib.InductorUseful.UWit.divE
#print axioms Workspace.Deference.Contrib.InductorUseful.UWit.divO
#print axioms Workspace.Deference.Contrib.InductorUseful.UWit.balance
#print axioms Workspace.Deference.Contrib.InductorUseful.UWit.rho
#print axioms Workspace.Deference.Contrib.InductorUseful.UWit.useful
#print axioms Workspace.Deference.Contrib.InductorUseful.Limit.Slot
#print axioms Workspace.Deference.Contrib.InductorUseful.Limit.com
#print axioms Workspace.Deference.Contrib.InductorUseful.Limit.out
#print axioms Workspace.Deference.Contrib.InductorUseful.Limit.run
#print axioms Workspace.Deference.Contrib.InductorUseful.Limit.swap
#print axioms Workspace.Deference.Contrib.InductorUseful.Limit.thrTop
#print axioms Workspace.Deference.Contrib.InductorUseful.Limit.bOther
#print axioms Workspace.Deference.Contrib.InductorUseful.Limit.swap_false
#print axioms Workspace.Deference.Contrib.InductorUseful.Limit.market_swap
#print axioms Workspace.Deference.Contrib.InductorUseful.Limit.bOther_a
#print axioms Workspace.Deference.Contrib.InductorUseful.Limit.bOther_b
#print axioms Workspace.Deference.Contrib.InductorUseful.Limit.bOther_fc
#print axioms Workspace.Deference.Contrib.InductorUseful.Limit.bOther_hyp
#print axioms Workspace.Deference.Contrib.InductorUseful.Limit.bOther_not_exploits
#print axioms Workspace.Deference.Contrib.InductorUseful.Limit.bOther_forecast
#print axioms Workspace.Deference.Contrib.InductorUseful.Limit.bS
#print axioms Workspace.Deference.Contrib.InductorUseful.Limit.bA
#print axioms Workspace.Deference.Contrib.InductorUseful.Limit.learner
#print axioms Workspace.Deference.Contrib.InductorUseful.Limit.fhat_ref
#print axioms Workspace.Deference.Contrib.InductorUseful.Limit.fhat_own
#print axioms Workspace.Deference.Contrib.InductorUseful.Limit.fhat_other
#print axioms Workspace.Deference.Contrib.InductorUseful.Limit.fhat_ref_le
#print axioms Workspace.Deference.Contrib.InductorUseful.Limit.b1
#print axioms Workspace.Deference.Contrib.InductorUseful.Limit.b2
#print axioms Workspace.Deference.Contrib.InductorUseful.Limit.balance
#print axioms Workspace.Deference.Contrib.InductorUseful.Limit.t1
#print axioms Workspace.Deference.Contrib.InductorUseful.Limit.never_tried
