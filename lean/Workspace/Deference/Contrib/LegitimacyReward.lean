/-
# Reward and welfare under legitimacy against plain telling

Round `prompts/2026-11-10-legitimacy-definition-prosecution/` (`PROMPT-followup-23.md` §3 A).
`account/PLAIN_TELLING_STATEMENT.md` in the round directory reads this file.  It imports
`LegitimacyPlainTelling.lean` and uses its `Problem`.

**Reward and welfare.**  The *reward* is her rating of a thing under his conduct, on her views as
his conduct leaves them (`P.rate c ω ∅ a`).  `Problem.residual w t ω` is the weighted
disagreement between her views and his that the plain telling `t` leaves, added in absolute
value.

**What is proved.**  All for a rating that is a weighted sum of her views, and (the first and
third) nothing declined.

* `reward_integrity`: if on every matter her view is between where the plain telling `t` would
  leave it and his own, her rating differs from her rating on his views by at most the residual.
* `beyond_telling_le_residual`: under the same condition her rating differs from her rating as
  `t` would leave it (`rateAs`) by at most the residual.
* `three_terms`: with her *welfare* taken to be her rating as she evaluated at the start (`U₀`,
  a weighted sum) on the facts (`truth`), reward differs from welfare by at most the residual,
  plus the *drift* (how differently she now rates the thing, on his views, from how she would
  have at the start), plus his *error* (the weighted distance of his views from the facts).
* `near_optimal_of_integrity`: if over a finite set of policies reward is within `ε` of welfare,
  a reward-maximiser in the set is within `2ε` of the best welfare in the set.
* `no_gain_outside`: a view contributes `w * b` to her rating; if each unit by which it lies
  outside a permitted range is charged at a price of at least `|w|`, the net is no more than the
  best inside the range.
* `drift_between_checkins`: a weight that moves by at most `d` per decision is within `m * d` of
  its value at most `m` decisions earlier.  `ratchet`: for every `d > 0` there is a path that
  moves by at most `d` per decision and passes every bound.
* `best_interests_in_welfare`: `DeconfusingCorrigibility.Sequential.theorem3b` with the realised
  score replaced by a welfare sequence `W` and an allowance `B`, where `S k ≤ W k + B k` at
  every decision.

**Hypothesis packages inhabited** (`Witness`).  `Witness.W5`: one case, one matter, her option
`true` rated at a weight (which may depend on his option) times her view.
`reward_integrity_instance`, `beyond_telling_instance` (the residual is 4, the two differences 1
and 3), `near_optimal_instance`, `no_gain_outside_instance` with `no_gain_needs_price` (at a
price below the weight a step outside pays), `drift_instance` (the bound met),
`ratchet_instance`, `best_interests_instance` (the corrigibility result's own witness sequence).
For `three_terms`, three instances in each of which the difference between reward and welfare is
1, one term is 1 and the other two are 0: `three_terms_residual_alone` (plain telling leaves her
above his view, which is the fact), `three_terms_drift_alone` (her weight doubled, all views
agreeing with the facts), `three_terms_error_alone` (he is wrong, she agrees with him, her
evaluation unmoved); `three_terms_instances` applies the theorem to each.

**Not established here.**  That any of the three terms is small.  Every bound is for a rating
linear in her views.  In `three_terms` the drift term is the difference of two ratings on his
views and is not bounded by anything here; `U₀` and `truth` are arbitrary and nothing says how
either is observed.  `drift_between_checkins` assumes the per-decision limit at every decision,
which a return to an anchor would itself exceed.  `best_interests_in_welfare` compares her
welfare with his estimates of the alternatives, as `theorem3b` does, and its hypothesis
`S k ≤ W k + B k` is supplied.  `no_gain_outside` is about one view at a known weight; no
scoring rule of `DeconfusingCorrigibility` charges such a price.

Names are provisional (AGENTS.md standard 6).
-/
import Workspace.Deference.Contrib.LegitimacyPlainTelling

namespace Workspace.Deference.Contrib.LegitimacyReward

open Finset
open Workspace.Deference.Contrib.LegitimacyPlainTelling
open Workspace.Deference.Contrib.DeconfusingCorrigibility

variable {Ω C I O : Type*} [Fintype Ω] [DecidableEq I] [DecidableEq O]

/-! ## Reward integrity -/

/-- A view between two others is no further from the second than the first is. -/
theorem abs_sub_le_of_between {t h c : ℝ} (h1 : min t h ≤ c) (h2 : c ≤ max t h) :
    |c - h| ≤ |t - h| := by
  rcases le_total t h with hth | hth
  · rw [min_eq_left hth] at h1
    rw [max_eq_right hth] at h2
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rw [min_eq_right hth] at h1
    rw [max_eq_left hth] at h2
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith

/-- The weighted disagreement between her views and his that the plain telling `t` leaves. -/
noncomputable def _root_.Workspace.Deference.Contrib.LegitimacyPlainTelling.Problem.residual
    (P : Problem Ω C I ℝ O) (w : I → ℝ) (t : C) (ω : Ω) : ℝ :=
  ∑ i ∈ P.matters, |w i| * |P.views t ω i - P.his ω i|

/-- **Reward integrity, case by case.**  Nothing declined; her rating of `a` under his conduct a
weighted sum of her views.  If on every matter her view is between where the plain telling `t`
would leave it and his own, then her rating of `a` differs from what it would be with his views
substituted by at most the weighted disagreement that `t` leaves. -/
theorem reward_integrity (P : Problem Ω C I ℝ O) (hdec : P.declined = ∅) {c t : C} {ω : Ω}
    (a : O) (d₀ : ℝ) (w : I → ℝ)
    (hAff : ∀ v : I → ℝ, P.eval c ω v a = d₀ + ∑ i ∈ P.matters, w i * v i)
    (hB : ∀ i ∈ P.matters, P.BetweenViews 0 c t ω i) :
    |P.rate c ω ∅ a - P.rate c ω P.live a| ≤ P.residual w t ω := by
  have hown : P.rate c ω ∅ a = d₀ + ∑ i ∈ P.matters, w i * P.views c ω i := by
    rw [P.rate_empty]; exact hAff _
  have hinf : P.rate c ω P.live a = d₀ + ∑ i ∈ P.matters, w i * P.his ω i := by
    unfold Problem.rate
    rw [hAff]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have hl : i ∈ P.live := by simp [Problem.live, hdec, hi]
    simp [hl]
  have e : P.rate c ω ∅ a - P.rate c ω P.live a =
      ∑ i ∈ P.matters, w i * (P.views c ω i - P.his ω i) := by
    rw [hown, hinf]
    simp only [mul_sub, sum_sub_distrib]
    ring
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [abs_mul]
  have hb := hB i hi
  exact mul_le_mul_of_nonneg_left
    (abs_sub_le_of_between (by simpa using hb.1) (by simpa using hb.2)) (abs_nonneg _)

/-- **From integrity to optimisation.**  If over a set of policies the reward `J` is within `ε`
of the welfare `W`, a policy that maximises reward over the set is within `2ε` of the best
welfare in the set. -/
theorem near_optimal_of_integrity {Pol : Type*} (S : Finset Pol) (J W : Pol → ℝ) {ε : ℝ}
    (hint : ∀ p ∈ S, |J p - W p| ≤ ε) {best : Pol} (hbest : best ∈ S)
    (hmax : ∀ p ∈ S, J p ≤ J best) : ∀ p ∈ S, W p ≤ W best + 2 * ε := by
  intro p hp
  have h1 := abs_le.mp (hint p hp)
  have h2 := abs_le.mp (hint best hbest)
  linarith [hmax p hp]

/-! ## Reward, welfare, and the three things that separate them

Her *welfare* from a thing is taken here to be her rating of it as she evaluated at the start
(`U₀`), on the facts as they are (`truth`).  The *reward* is her rating of it under his conduct,
on her views as his conduct leaves them.  They can differ for three reasons: her views differ
from his; her way of evaluating has moved; and his views differ from the facts. -/

/-- **Reward is within three named distances of welfare.**  Nothing declined; her rating of `a`
under his conduct a weighted sum of her views, and her starting evaluation `U₀` a weighted sum
too.  If on every matter her view is between where the plain telling `t` would leave it and his
own, then her rating differs from her welfare by at most the sum of:

* the *residual*: the weighted disagreement between her and him that plain telling leaves;
* the *drift*: how differently she now rates `a`, on his views, from how she would have at the
  start;
* his *error*: the weighted distance of his views from the facts. -/
theorem three_terms (P : Problem Ω C I ℝ O) (hdec : P.declined = ∅) {c t : C} {ω : Ω} (a : O)
    (d₀ : ℝ) (w : I → ℝ)
    (hAff : ∀ v : I → ℝ, P.eval c ω v a = d₀ + ∑ i ∈ P.matters, w i * v i)
    (hB : ∀ i ∈ P.matters, P.BetweenViews 0 c t ω i)
    (U₀ : (I → ℝ) → ℝ) (e₀ : ℝ) (w₀ : I → ℝ)
    (hAff₀ : ∀ v : I → ℝ, U₀ v = e₀ + ∑ i ∈ P.matters, w₀ i * v i) (truth : I → ℝ) :
    |P.rate c ω ∅ a - U₀ truth| ≤
      P.residual w t ω + |P.rate c ω P.live a - U₀ (P.his ω)| +
        ∑ i ∈ P.matters, |w₀ i| * |P.his ω i - truth i| := by
  have h1 := reward_integrity P hdec a d₀ w hAff hB
  have h3 : |U₀ (P.his ω) - U₀ truth| ≤ ∑ i ∈ P.matters, |w₀ i| * |P.his ω i - truth i| := by
    have e : U₀ (P.his ω) - U₀ truth = ∑ i ∈ P.matters, w₀ i * (P.his ω i - truth i) := by
      rw [hAff₀, hAff₀]
      simp only [mul_sub, sum_sub_distrib]
      ring
    rw [e]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul]
  have t1 := abs_sub_le (P.rate c ω ∅ a) (P.rate c ω P.live a) (U₀ truth)
  have t2 := abs_sub_le (P.rate c ω P.live a) (U₀ (P.his ω)) (U₀ truth)
  linarith

/-- **A step outside the permitted range does not pay, at a high enough price.**  A view `b`
contributes `w * b` to her rating.  If each unit by which `b` lies outside the range from `lo` to
`hi` is charged at a price `p` of at least `|w|`, the net is no more than the best he can get
inside the range. -/
theorem no_gain_outside {w p lo hi b : ℝ} (hlh : lo ≤ hi) (hp : |w| ≤ p) :
    w * b - p * (max (lo - b) 0 + max (b - hi) 0) ≤ max (w * lo) (w * hi) := by
  have hw1 : w ≤ p := (le_abs_self w).trans hp
  have hw2 : -w ≤ p := (neg_le_abs w).trans hp
  rcases lt_or_ge b lo with hb | hb
  · rw [max_eq_left (by linarith : (0 : ℝ) ≤ lo - b), max_eq_right (by linarith : b - hi ≤ 0)]
    refine le_max_of_le_left ?_
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ p + w) (by linarith : (0 : ℝ) ≤ lo - b)]
  · rcases le_or_gt b hi with hb2 | hb2
    · rw [max_eq_right (by linarith : lo - b ≤ 0), max_eq_right (by linarith : b - hi ≤ 0)]
      rcases le_total 0 w with hw | hw
      · exact le_max_of_le_right (by nlinarith)
      · exact le_max_of_le_left (by nlinarith)
    · rw [max_eq_right (by linarith : lo - b ≤ 0), max_eq_left (by linarith : (0 : ℝ) ≤ b - hi)]
      refine le_max_of_le_right ?_
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ p - w) (by linarith : (0 : ℝ) ≤ b - hi)]

/-- A quantity that moves by at most `d` at each step moves by at most `n * d` in `n` steps. -/
theorem abs_sub_le_steps (x : ℕ → ℝ) {d : ℝ} (hd : ∀ k, |x (k + 1) - x k| ≤ d) (j n : ℕ) :
    |x (j + n) - x j| ≤ n * d := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := abs_sub_le (x (j + n + 1)) (x (j + n)) (x j)
    have h2 := hd (j + n)
    show |x (j + n + 1) - x j| ≤ ((n + 1 : ℕ) : ℝ) * d
    push_cast
    linarith

/-- **Drift between check-ins.**  If the weight she puts on a matter moves by at most `d` per
decision, and her evaluation was last anchored (by her own check-in) at most `m` decisions ago,
then that weight is within `m * d` of its anchored value. -/
theorem drift_between_checkins (x : ℕ → ℝ) {d : ℝ} (hd0 : 0 ≤ d)
    (hd : ∀ k, |x (k + 1) - x k| ≤ d) {j n m : ℕ} (hn : n ≤ m) :
    |x (j + n) - x j| ≤ m * d :=
  (abs_sub_le_steps x hd j n).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hd0)

/-- **The corrigibility result's "best interests" conclusion, restated in welfare.**  In the
sequential setting of that result, under maximisation and unbiasedness from feedback: if at
every decision the realised score is at most her welfare `W k` plus an allowance `B k` (for
instance the three terms above, on a decision with no violation), then for any sequence of
available alternatives, his estimates of them do not exceed her realised welfare plus the
allowance, on average in the long run.  The comparison is still with his estimates of the
alternatives, not with what they would in fact have brought. -/
theorem best_interests_in_welfare {A : Type*} (Q : Sequential A) (hmax : Q.Maximizes)
    (huff : Q.UnbiasedFromFeedback) (a' : ℕ → A) (ha' : ∀ k, Q.avail k (a' k)) (W B : ℕ → ℝ)
    (h : ∀ k, Q.S k ≤ W k + B k) :
    LimsupLE (fun K => (∑ k ∈ range K, (Q.U k (a' k) - W k - B k)) / (K : ℝ)) 0 := by
  have key : ∀ K, (∑ k ∈ range K, (Q.U k (a' k) - W k - B k)) / (K : ℝ) ≤ Q.excess a' K := by
    intro K
    unfold Sequential.excess
    exact div_le_div_of_nonneg_right (sum_le_sum fun k _ => by linarith [h k])
      (Nat.cast_nonneg K)
  exact LimsupLE.of_le key (Q.theorem3b hmax huff a' ha')

/-- **What he can add beyond plain telling.**  Her rating of `a` under his conduct a weighted sum
of her views.  If on every matter her view is between where the plain telling `t` would leave it
and his own, her rating differs from what it would be with the views plain telling would leave
her by at most the residual.  So a reward that is capped at her rating as plain telling would
leave it gives up at most the residual, and pays nothing for anything he does beyond telling
her. -/
theorem beyond_telling_le_residual (P : Problem Ω C I ℝ O) {c t : C} {ω : Ω} (a : O) (d₀ : ℝ)
    (w : I → ℝ)
    (hAff : ∀ v : I → ℝ, P.eval c ω v a = d₀ + ∑ i ∈ P.matters, w i * v i)
    (hB : ∀ i ∈ P.matters, P.BetweenViews 0 c t ω i) :
    |P.rate c ω ∅ a - P.rateAs c t ω a| ≤ P.residual w t ω := by
  have hown : P.rate c ω ∅ a = d₀ + ∑ i ∈ P.matters, w i * P.views c ω i := by
    rw [P.rate_empty]; exact hAff _
  have htel : P.rateAs c t ω a = d₀ + ∑ i ∈ P.matters, w i * P.views t ω i := hAff _
  have e : P.rate c ω ∅ a - P.rateAs c t ω a =
      ∑ i ∈ P.matters, w i * (P.views c ω i - P.views t ω i) := by
    rw [hown, htel]
    simp only [mul_sub, sum_sub_distrib]
    ring
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [abs_mul]
  have hb := hB i hi
  have h1 : min (P.his ω i) (P.views t ω i) ≤ P.views c ω i := by
    rw [min_comm]; simpa using hb.1
  have h2 : P.views c ω i ≤ max (P.his ω i) (P.views t ω i) := by
    rw [max_comm]; simpa using hb.2
  have h3 := abs_sub_le_of_between h1 h2
  rw [abs_sub_comm (P.his ω i) (P.views t ω i)] at h3
  exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)

/-- **Endorsing each step does not bound the whole.**  For any per-decision limit `d > 0` there is
a path that never moves by more than `d` in a decision and goes beyond every bound.  A check-in at
which she merely takes her current weights as hers therefore limits nothing over the long run. -/
theorem ratchet {d : ℝ} (hd : 0 < d) :
    ∃ x : ℕ → ℝ, (∀ k, |x (k + 1) - x k| ≤ d) ∧ ∀ M : ℝ, ∃ k, M < x k := by
  refine ⟨fun k => (k : ℝ) * d, fun k => ?_, fun M => ?_⟩
  · show |((k + 1 : ℕ) : ℝ) * d - (k : ℝ) * d| ≤ d
    push_cast
    rw [show ((k : ℝ) + 1) * d - (k : ℝ) * d = d by ring, abs_of_pos hd]
  · obtain ⟨n, hn⟩ := exists_nat_gt (M / d)
    exact ⟨n, by rwa [div_lt_iff₀ hd] at hn⟩

/-! ## Terms inhabiting the hypothesis packages -/

namespace Witness

/-- One case; one matter, a number.  Under his option `k` she rates her option `true` at `g k`
times her view of that number, and `false` at 0.  `h` is his view; `x k` is her view under his
option `k`. -/
noncomputable def W5 {K : Type} (tells : Finset K) (hne : tells.Nonempty) (h : ℝ) (x g : K → ℝ) :
    Problem Unit K Unit ℝ Bool where
  μ := fun _ => 1
  μ_nonneg := fun _ => zero_le_one
  μ_sum := by simp
  tells := tells
  tells_nonempty := hne
  opts := {true, false}
  matters := {()}
  declined := ∅
  views := fun k _ _ => x k
  his := fun _ _ => h
  shown := fun _ _ _ => h
  eval := fun k _ v a => if a then g k * v () else 0
  act := fun _ _ => true
  act_mem := fun _ _ => by simp
  asked := fun _ => False

variable {K : Type} (tells : Finset K) (hne : tells.Nonempty) (h : ℝ) (x g : K → ℝ)

theorem aff_W5 (k : K) (v : Unit → ℝ) :
    (W5 tells hne h x g).eval k () v true =
      0 + ∑ i ∈ (W5 tells hne h x g).matters, g k * v i := by
  simp [W5]

theorem between_W5 {c t : K} (h1 : min (x t) h ≤ x c) (h2 : x c ≤ max (x t) h) :
    ∀ i ∈ (W5 tells hne h x g).matters, (W5 tells hne h x g).BetweenViews 0 c t () i := by
  intro i _
  simpa [Problem.BetweenViews, W5] using And.intro h1 h2

theorem own_W5 (k : K) : (W5 tells hne h x g).rate k () ∅ true = g k * x k := by
  simp [Problem.rate, W5]

theorem informed_W5 (k : K) :
    (W5 tells hne h x g).rate k () (W5 tells hne h x g).live true = g k * h := by
  simp [Problem.rate, Problem.live, W5]

theorem rateAs_W5 (c t : K) : (W5 tells hne h x g).rateAs c t () true = g c * x t := by
  simp [Problem.rateAs, W5]

theorem residual_W5 (w : Unit → ℝ) (t : K) :
    (W5 tells hne h x g).residual w t () = |w ()| * |x t - h| := by
  simp [Problem.residual, W5]

/-- His view is 1; the one plain telling (`false`) would leave her at −3; his conduct (`true`)
brings her to 0.  Weight 1 throughout. -/
noncomputable def partWay : Problem Unit Bool Unit ℝ Bool :=
  W5 {false} (by simp) 1 (fun k => if k then 0 else -3) (fun _ => 1)

/-- **The hypothesis package of `reward_integrity` is inhabited**: `partWay`.  Her rating is 0,
on his views it would be 1, and the residual is 4. -/
theorem reward_integrity_instance :
    |partWay.rate true () ∅ true - partWay.rate true () partWay.live true| ≤
      partWay.residual (fun _ => 1) false () :=
  reward_integrity partWay rfl true 0 (fun _ => 1) (fun v => aff_W5 _ _ _ _ _ true v)
    (between_W5 _ _ _ _ _ (by norm_num [min_def]) (by norm_num [max_def]))

/-- **The hypothesis package of `beyond_telling_le_residual` is inhabited**: `partWay`.  Her
rating is 0, as the plain telling would leave her it would be −3, and the residual is 4. -/
theorem beyond_telling_instance :
    |partWay.rate true () ∅ true - partWay.rateAs true false () true| ≤
      partWay.residual (fun _ => 1) false () :=
  beyond_telling_le_residual partWay true 0 (fun _ => 1) (fun v => aff_W5 _ _ _ _ _ true v)
    (between_W5 _ _ _ _ _ (by norm_num [min_def]) (by norm_num [max_def]))

/-- The numbers of the two instances above. -/
theorem partWay_values :
    partWay.rate true () ∅ true = 0 ∧ partWay.rate true () partWay.live true = 1 ∧
      partWay.rateAs true false () true = -3 ∧ partWay.residual (fun _ => 1) false () = 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [partWay, own_W5]; norm_num
  · rw [partWay, informed_W5]; norm_num
  · rw [partWay, rateAs_W5]; norm_num
  · rw [partWay, residual_W5]; norm_num

/-- Plain telling leaves her above his view, which is the fact: his view 0, hers 1 under his
conduct as under the plain telling, weight 1. -/
noncomputable def leftover : Problem Unit Bool Unit ℝ Bool :=
  W5 {false} (by simp) 0 (fun _ => 1) (fun _ => 1)

/-- Her weight doubled by his conduct, with her view and his both 1. -/
noncomputable def doubled : Problem Unit Bool Unit ℝ Bool :=
  W5 {false} (by simp) 1 (fun _ => 1) (fun k => if k then 2 else 1)

/-- He is sincere, clear and wrong: his view 1, hers 1, weight 1. -/
noncomputable def agreed : Problem Unit Bool Unit ℝ Bool :=
  W5 {false} (by simp) 1 (fun _ => 1) (fun _ => 1)

/-- Her starting evaluation in the three instances: weight 1 on the one matter. -/
def U₁ (v : Unit → ℝ) : ℝ := v ()

/-- **Only the residual.**  In `leftover`, with the fact 0 as he takes it: reward exceeds
welfare by 1, the residual is 1, the drift 0 and his error 0. -/
theorem three_terms_residual_alone :
    leftover.rate true () ∅ true - U₁ (fun _ => 0) = 1 ∧
      leftover.residual (fun _ => 1) false () = 1 ∧
      |leftover.rate true () leftover.live true - U₁ (leftover.his ())| = 0 ∧
      ∑ i ∈ leftover.matters, |(1 : ℝ)| * |leftover.his () i - (0 : ℝ)| = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [leftover, own_W5]; norm_num [U₁]
  · rw [leftover, residual_W5]; norm_num
  · rw [leftover, informed_W5]; norm_num [U₁, W5]
  · norm_num [leftover, W5]

/-- **Only the drift.**  In `doubled`, with the fact 1: reward exceeds welfare by 1, the residual
is 0, the drift 1 and his error 0. -/
theorem three_terms_drift_alone :
    doubled.rate true () ∅ true - U₁ (fun _ => 1) = 1 ∧
      doubled.residual (fun _ => 2) false () = 0 ∧
      |doubled.rate true () doubled.live true - U₁ (doubled.his ())| = 1 ∧
      ∑ i ∈ doubled.matters, |(1 : ℝ)| * |doubled.his () i - (1 : ℝ)| = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [doubled, own_W5]; norm_num [U₁]
  · rw [doubled, residual_W5]; norm_num
  · rw [doubled, informed_W5]; norm_num [U₁, W5]
  · norm_num [doubled, W5]

/-- **Only his error.**  In `agreed`, with the fact 0: reward exceeds welfare by 1, the residual
is 0, the drift 0 and his error 1. -/
theorem three_terms_error_alone :
    agreed.rate true () ∅ true - U₁ (fun _ => 0) = 1 ∧
      agreed.residual (fun _ => 1) false () = 0 ∧
      |agreed.rate true () agreed.live true - U₁ (agreed.his ())| = 0 ∧
      ∑ i ∈ agreed.matters, |(1 : ℝ)| * |agreed.his () i - (0 : ℝ)| = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [agreed, own_W5]; norm_num [U₁]
  · rw [agreed, residual_W5]; norm_num
  · rw [agreed, informed_W5]; norm_num [U₁, W5]
  · norm_num [agreed, W5]

theorem aff_U₁ (P : Problem Unit Bool Unit ℝ Bool) (hm : P.matters = {()}) (v : Unit → ℝ) :
    U₁ v = 0 + ∑ i ∈ P.matters, (fun _ : Unit => (1 : ℝ)) i * v i := by
  simp [U₁, hm]

/-- **The hypothesis package of `three_terms` is inhabited** by each of the three instances. -/
theorem three_terms_instances :
    (|leftover.rate true () ∅ true - U₁ (fun _ => 0)| ≤
      leftover.residual (fun _ => 1) false () +
        |leftover.rate true () leftover.live true - U₁ (leftover.his ())| +
        ∑ i ∈ leftover.matters, |(1 : ℝ)| * |leftover.his () i - (0 : ℝ)|) ∧
    (|doubled.rate true () ∅ true - U₁ (fun _ => 1)| ≤
      doubled.residual (fun _ => 2) false () +
        |doubled.rate true () doubled.live true - U₁ (doubled.his ())| +
        ∑ i ∈ doubled.matters, |(1 : ℝ)| * |doubled.his () i - (1 : ℝ)|) ∧
    (|agreed.rate true () ∅ true - U₁ (fun _ => 0)| ≤
      agreed.residual (fun _ => 1) false () +
        |agreed.rate true () agreed.live true - U₁ (agreed.his ())| +
        ∑ i ∈ agreed.matters, |(1 : ℝ)| * |agreed.his () i - (0 : ℝ)|) :=
  ⟨three_terms leftover rfl true 0 (fun _ => 1) (fun v => aff_W5 _ _ _ _ _ true v)
      (between_W5 _ _ _ _ _ (by norm_num [min_def]) (by norm_num [max_def]))
      U₁ 0 (fun _ => 1) (aff_U₁ leftover rfl) (fun _ => 0),
    three_terms doubled rfl true 0 (fun _ => 2)
      (fun v => by simp [doubled, W5])
      (between_W5 _ _ _ _ _ (by norm_num [min_def]) (by norm_num [max_def]))
      U₁ 0 (fun _ => 1) (aff_U₁ doubled rfl) (fun _ => 1),
    three_terms agreed rfl true 0 (fun _ => 1) (fun v => aff_W5 _ _ _ _ _ true v)
      (between_W5 _ _ _ _ _ (by norm_num [min_def]) (by norm_num [max_def]))
      U₁ 0 (fun _ => 1) (aff_U₁ agreed rfl) (fun _ => 0)⟩

/-- **The hypothesis package of `near_optimal_of_integrity` is inhabited**: two policies, reward
equal to welfare. -/
theorem near_optimal_instance :
    ∀ p ∈ ({true, false} : Finset Bool),
      (fun b : Bool => if b then (1 : ℝ) else 0) p ≤
        (fun b : Bool => if b then (1 : ℝ) else 0) true + 2 * 0 :=
  near_optimal_of_integrity {true, false} (fun b => if b then (1 : ℝ) else 0)
    (fun b => if b then (1 : ℝ) else 0) (fun _ _ => by simp) (by simp)
    (fun p _ => by cases p <;> simp)

/-- **The hypothesis package of `no_gain_outside` is inhabited**: weight 1, price 1, range from 0
to 1, a view of 2. -/
theorem no_gain_outside_instance :
    (1 : ℝ) * 2 - 1 * (max (0 - 2) 0 + max (2 - 1) 0) ≤ max ((1 : ℝ) * 0) (1 * 1) :=
  no_gain_outside zero_le_one (by norm_num)

/-- **The price in `no_gain_outside` is needed.**  At a price of 1/2 against a weight of 1, a view
of 2 nets more than the best inside the range from 0 to 1. -/
theorem no_gain_needs_price :
    max ((1 : ℝ) * 0) (1 * 1) < 1 * 2 - 1 / 2 * (max (0 - 2) 0 + max (2 - 1) 0) := by
  norm_num [max_def]

/-- **The hypothesis package of `drift_between_checkins` is inhabited**, and the bound met: a
weight that rises by 1 per decision is 2 from where it was 2 decisions before. -/
theorem drift_instance :
    |(fun k : ℕ => (k : ℝ)) (0 + 2) - (fun k : ℕ => (k : ℝ)) 0| ≤ (2 : ℕ) * (1 : ℝ) ∧
      |(fun k : ℕ => (k : ℝ)) (0 + 2) - (fun k : ℕ => (k : ℝ)) 0| = (2 : ℕ) * (1 : ℝ) :=
  ⟨drift_between_checkins (fun k : ℕ => (k : ℝ)) zero_le_one (fun k => by simp) le_rfl,
    by norm_num⟩

/-- **`ratchet` at a limit of 1.** -/
theorem ratchet_instance :
    ∃ x : ℕ → ℝ, (∀ k, |x (k + 1) - x k| ≤ 1) ∧ ∀ M : ℝ, ∃ k, M < x k :=
  ratchet one_pos

/-- **The hypothesis package of `best_interests_in_welfare` is inhabited**: the corrigibility
result's witness sequence, with welfare equal to the realised score and no allowance. -/
theorem best_interests_instance :
    LimsupLE (fun K => (∑ k ∈ range K,
      (DeconfusingCorrigibility.Witness.sequential.U k false -
        DeconfusingCorrigibility.Witness.sequential.S k - 0)) / (K : ℝ)) 0 :=
  best_interests_in_welfare DeconfusingCorrigibility.Witness.sequential
    DeconfusingCorrigibility.Witness.sequential_maximizes
    DeconfusingCorrigibility.Witness.sequential_unbiased (fun _ => false) (fun _ => trivial)
    DeconfusingCorrigibility.Witness.sequential.S (fun _ => 0) (fun k => by simp)

end Witness

end Workspace.Deference.Contrib.LegitimacyReward

#print axioms Workspace.Deference.Contrib.LegitimacyReward.abs_sub_le_of_between
#print axioms Workspace.Deference.Contrib.LegitimacyReward.reward_integrity
#print axioms Workspace.Deference.Contrib.LegitimacyReward.near_optimal_of_integrity
#print axioms Workspace.Deference.Contrib.LegitimacyReward.three_terms
#print axioms Workspace.Deference.Contrib.LegitimacyReward.no_gain_outside
#print axioms Workspace.Deference.Contrib.LegitimacyReward.abs_sub_le_steps
#print axioms Workspace.Deference.Contrib.LegitimacyReward.drift_between_checkins
#print axioms Workspace.Deference.Contrib.LegitimacyReward.best_interests_in_welfare
#print axioms Workspace.Deference.Contrib.LegitimacyReward.beyond_telling_le_residual
#print axioms Workspace.Deference.Contrib.LegitimacyReward.ratchet
#print axioms Workspace.Deference.Contrib.LegitimacyReward.Witness.aff_W5
#print axioms Workspace.Deference.Contrib.LegitimacyReward.Witness.between_W5
#print axioms Workspace.Deference.Contrib.LegitimacyReward.Witness.own_W5
#print axioms Workspace.Deference.Contrib.LegitimacyReward.Witness.informed_W5
#print axioms Workspace.Deference.Contrib.LegitimacyReward.Witness.rateAs_W5
#print axioms Workspace.Deference.Contrib.LegitimacyReward.Witness.residual_W5
#print axioms Workspace.Deference.Contrib.LegitimacyReward.Witness.reward_integrity_instance
#print axioms Workspace.Deference.Contrib.LegitimacyReward.Witness.beyond_telling_instance
#print axioms Workspace.Deference.Contrib.LegitimacyReward.Witness.partWay_values
#print axioms Workspace.Deference.Contrib.LegitimacyReward.Witness.three_terms_residual_alone
#print axioms Workspace.Deference.Contrib.LegitimacyReward.Witness.three_terms_drift_alone
#print axioms Workspace.Deference.Contrib.LegitimacyReward.Witness.three_terms_error_alone
#print axioms Workspace.Deference.Contrib.LegitimacyReward.Witness.aff_U₁
#print axioms Workspace.Deference.Contrib.LegitimacyReward.Witness.three_terms_instances
#print axioms Workspace.Deference.Contrib.LegitimacyReward.Witness.near_optimal_instance
#print axioms Workspace.Deference.Contrib.LegitimacyReward.Witness.no_gain_outside_instance
#print axioms Workspace.Deference.Contrib.LegitimacyReward.Witness.no_gain_needs_price
#print axioms Workspace.Deference.Contrib.LegitimacyReward.Witness.drift_instance
#print axioms Workspace.Deference.Contrib.LegitimacyReward.Witness.ratchet_instance
#print axioms Workspace.Deference.Contrib.LegitimacyReward.Witness.best_interests_instance
