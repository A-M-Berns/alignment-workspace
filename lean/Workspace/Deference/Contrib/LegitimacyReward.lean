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

**A history, and the cumulative statement** (`PROMPT-followup-23.md` §3 B).  `History I`: her
weights on the matters as a state (`before k`, `after k`, starting at `w₀`); at each decision
his views of what is delivered, her views as a plain telling would leave them (`told`) and under
his conduct (`views`); check-ins.  Her rating is a base term plus a weighted sum of her views.
`welfare k`: her rating with her starting weights on her views as a plain telling would leave
them.  `capped k`: the smaller of her rating under his conduct and her rating as a plain telling
would have left it, her weights as they stood before the decision.

* `History.capped_cumulative`: over `K` decisions total capped reward exceeds total welfare by
  at most `K * (m * d * V)`.  Hypotheses: at a check-in her weights are where they started
  (`Returns`, about her); every decision is at most `m` decisions after a check-in
  (`CheckedEvery m`, about the setting); between check-ins each weight moves by at most `d` per
  decision (`StepLimit d`, about him and about her); the summed size of her views after a plain
  telling is at most `V` (`ToldSize V`, about the setting).  No hypothesis mentions her views
  under his conduct, his views, or her weights after what he does.
* `History.reward_cumulative`: the uncapped reward exceeds welfare by at most the summed
  residuals plus `K * ((m + 1) * d * V)`, with two further hypotheses about him: within a
  decision he moves each weight by at most `d` (`ShiftLimit d`), and her view under his conduct
  is between where a plain telling would leave it and his own (`Between`, the condition of
  `Problem.BetweenViews` with no tolerance).
* `History.best_interests_capped`, `History.best_interests_uncapped`: each composed with
  `best_interests_in_welfare`, where the corrigibility result's evaluation term is at most the
  capped reward, or the reward.
* **The size that enters is that of her views, not his.**  `Witness.alternating` with
  `Witness.capped_bound_not_in_his_views`: every hypothesis of `capped_cumulative` holds, his
  views are 0 throughout, and over two decisions the capped reward exceeds welfare by 1.
* Hypothesis packages inhabited by `Witness.alternating`: `capped_cumulative_instance`,
  `reward_cumulative_instance`, `best_interests_capped_instance`,
  `best_interests_uncapped_instance`.

**Audits** (`PROMPT-followup-23.md` §3 C).  `Audit Ω n`: `n` decisions over finitely many cases
with their chances; at each decision whether it is an audit (a plain telling is what is used),
her rating if his conduct is used (`y1`) and if a plain telling is (`y0`); one of the two is
observed (`obs`).  `est` is the reward built from audit decisions alone: the ratings observed at
audits, each divided by the audited fraction `q`, averaged over all decisions.

* `Audit.audit_unbiased`: under `Independent` (whether a decision is an audit is independent of
  her plain-telling rating there, with chance `q`; the one equation used is the definition),
  `est` has in expectation the average of `y0` over the decisions as they ran.
* `Audit.audit_close`: with a concentration bound as the named hypothesis `Concentrates η α`,
  `est` is within `η` of that expectation but for a chance `α`.  A rewriting.
* `Witness.cap_not_identified`: two audited processes with independent audits in which
  everything computed from what is observed has the same expectation, while the expected capped
  reward is 1/2 in one and 0 in the other, and in a case where the decision is not an audit and
  the same rating is seen, her rating under a plain telling is 1 in one and 0 in the other.
  Audits identify nothing about her two ratings jointly and nothing about a single decision; the
  capped reward is not estimable from them.
* `Audit.audit_reward_eq_told`: where in each case there is a `History`, what is delivered does
  not depend on whether the decision is an audit, and at an audit her rating is `toldRating`
  (hypothesis `h0`), `est` has in expectation the average `toldRating`.
* `Audit.audit_reward_ignores_views`: so two such processes whose histories agree on what is
  delivered, on her weights before each decision and on her views as a plain telling would
  leave them have the same expected audit reward, whatever her views under his conduct.  The
  agreement is needed: `Witness.carried`, `Witness.audit_reward_needs_no_carryover`, where her
  view carries from one decision to the next and bringing her to his view at the first raises
  her plain-telling rating at the second.
* `Audit.audit_reward_le_welfare`: under the hypotheses of `History.capped_cumulative` in every
  case, the expected audit reward exceeds expected average welfare by at most `m * d * V`.
  `Witness.climbing`, `Witness.audit_reward_pays_for_shift`: without `CheckedEvery`, her
  plain-telling rating exceeds welfare by `k` at decision `k`.
* Hypothesis packages inhabited: `Witness.audit_unbiased_instance`,
  `Witness.audit_reward_instance`, `Witness.audit_close_instance`.

**Claims of the outside consultation, as instances** (`PROMPT-followup-23.md` §3 F; the
consultation is `REVIEW-astra-followup-23.md` in the round's prompts directory).  Built on
`DeconfusingCorrigibility.lean` as it stands.  `Consult.comparator_is_estimate`: a sequence
satisfying maximisation and unbiasedness from feedback in which every estimate and every
realised score is 0; `Sequential` has no field for what an untaken action would have brought.
`Consult.illegitimate_scores_near_zero`: for every `0 < ε ≤ 1` a violation-free illegitimate
history scoring `−ε`.  `Consult.rate_misses_one_violation`: a sequence with both hypotheses, a
violation at its first decision and long-run rate 0.  `Consult.respecting_need_not_be_legitimate`:
a decision whose one action satisfies `Respects` and is illegitimate in every state.
`Consult.no_telling_legitimate`: a `Problem` with two plain tellings that leave her on opposite
sides of his view, in which neither plain telling satisfies `Legit`.

**Not established here.**  No concentration bound is proved.  `Independent` and `h0` are
supplied; `h0` fails where he learns that a decision is an audit before settling what to
deliver.  The composed results are not restated for the audit reward: `best_interests_in_welfare`
needs a bound at every decision and the audit reward has one only in expectation.  That any of
the three terms is small.  The bounds on a history are
one-sided: reward is not shown to be at least welfare less anything.  `Returns` supposes that a
check-in puts her weights back where they started, which is an assumption about her and not a
mechanism; `StepLimit` supposes that nothing but his conduct moves them.  No `Problem` is built
from a `History`: `History.Between` has the form of `Problem.BetweenViews 0` and is not derived
from `Problem.Legit`.  In the two composed results the hypothesis that the evaluation term is at
most the capped reward (or the reward) is supplied, and `Sequential` requires that term to be at
most 1, so the ratings are taken to be on that scale.  The capped reward uses her rating as a
plain telling would have left it, which no one observes.  Every bound is for a rating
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

/-! ## A history, and the cumulative statement

Her weights on the matters are a state.  At each decision something is delivered; her rating of
it is a base term plus a weighted sum of her views of it, with her weights as they then stand.
What he does at a decision may move her views (`views` against `told`) and her weights (`after`
against `before`).  *Welfare* at a decision is here her rating of what is delivered with her
starting weights on her own views as a plain telling would leave them.  The *capped* reward is
the smaller of her rating under his conduct and her rating as a plain telling would have left it,
her weights as they stood before the decision. -/

/-- A history of decisions `k = 0, 1, …` over matters `I`. -/
structure History (I : Type*) [Fintype I] where
  /-- her weights on the matters at the start -/
  w₀ : I → ℝ
  /-- her weights as they stand before decision `k` -/
  before : ℕ → I → ℝ
  /-- her weights at decision `k` after what he does there -/
  after : ℕ → I → ℝ
  /-- the part of her rating of what is delivered at `k` that does not depend on her views -/
  base : ℕ → ℝ
  /-- his views of what is delivered at `k` -/
  his : ℕ → I → ℝ
  /-- her views of it as a plain telling would leave them -/
  told : ℕ → I → ℝ
  /-- her views of it under his conduct -/
  views : ℕ → I → ℝ
  /-- a check-in takes place before decision `k` -/
  checkin : ℕ → Prop

/-- A weighted sum is at most a bound on the weights times the summed size of what is weighted. -/
theorem sum_mul_le_of_abs_le {I : Type*} [Fintype I] {D : ℝ} (u v : I → ℝ)
    (hu : ∀ i, |u i| ≤ D) : ∑ i, u i * v i ≤ D * ∑ i, |v i| := by
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  calc u i * v i ≤ |u i * v i| := le_abs_self _
    _ = |u i| * |v i| := abs_mul _ _
    _ ≤ D * |v i| := mul_le_mul_of_nonneg_right (hu i) (abs_nonneg _)

/-- The realised score of the corrigibility result is at most its evaluation term. -/
theorem score_le_V {A : Type*} (Q : Sequential A) (k : ℕ) : Q.S k ≤ Q.V k := by
  unfold Sequential.S
  have h := mul_nonneg Q.toParams.lam_pos.le (Nat.cast_nonneg (Q.N k) : (0 : ℝ) ≤ Q.N k)
  linarith

namespace History

variable {I : Type*} [Fintype I] (H : History I)

/-- Her rating of what is delivered at `k`, with weights `w` on views `v`. -/
noncomputable def rating (k : ℕ) (w v : I → ℝ) : ℝ := H.base k + ∑ i, w i * v i

/-- The reward: her rating under his conduct. -/
noncomputable def reward (k : ℕ) : ℝ := H.rating k (H.after k) (H.views k)

/-- Her rating as a plain telling would have left it, her weights as they stood before `k`. -/
noncomputable def toldRating (k : ℕ) : ℝ := H.rating k (H.before k) (H.told k)

/-- The capped reward: the smaller of the two. -/
noncomputable def capped (k : ℕ) : ℝ := min (H.reward k) (H.toldRating k)

/-- Welfare: her rating with her starting weights on her views as a plain telling would leave
them. -/
noncomputable def welfare (k : ℕ) : ℝ := H.rating k H.w₀ (H.told k)

/-- The residual at `k`: the weighted disagreement between her and him that a plain telling
leaves, at her weights under his conduct. -/
noncomputable def residual (k : ℕ) : ℝ := ∑ i, |H.after k i| * |H.told k i - H.his k i|

/-- **An assumption about her.**  At a check-in her weights are where they started. -/
def Returns : Prop := ∀ k, H.checkin k → H.before k = H.w₀

/-- **An assumption about the setting.**  Every decision is at most `m` decisions after a
check-in. -/
def CheckedEvery (m : ℕ) : Prop := ∀ k, ∃ j n, k = j + n ∧ n ≤ m ∧ H.checkin j

/-- **An assumption about him and about her.**  From one decision to the next, with no check-in
between, each of her weights moves by at most `d`: he moves it no further, and nothing else
does. -/
def StepLimit (d : ℝ) : Prop :=
  ∀ k, ¬ H.checkin (k + 1) → ∀ i, |H.before (k + 1) i - H.before k i| ≤ d

/-- **An assumption about him.**  Within a decision he moves each of her weights by at most
`d`. -/
def ShiftLimit (d : ℝ) : Prop := ∀ k i, |H.after k i - H.before k i| ≤ d

/-- **An assumption about the setting.**  The summed size of her views, as a plain telling would
leave them, of what is delivered is at most `V`. -/
def ToldSize (V : ℝ) : Prop := ∀ k, ∑ i, |H.told k i| ≤ V

/-- **An assumption about him.**  On every matter her view under his conduct is between where a
plain telling would leave it and his own: the condition of `Problem.BetweenViews` with no
tolerance, at every decision. -/
def Between : Prop :=
  ∀ k i, min (H.told k i) (H.his k i) ≤ H.views k i ∧
    H.views k i ≤ max (H.told k i) (H.his k i)

/-- `n` decisions after a check-in, each weight is within `n * d` of where she started. -/
theorem drift_from_checkin {d : ℝ} (hd : 0 ≤ d) (hR : H.Returns) (hS : H.StepLimit d) {j : ℕ}
    (hj : H.checkin j) (n : ℕ) (i : I) : |H.before (j + n) i - H.w₀ i| ≤ n * d := by
  induction n with
  | zero => simp [hR j hj]
  | succ n ih =>
    show |H.before (j + n + 1) i - H.w₀ i| ≤ ((n + 1 : ℕ) : ℝ) * d
    by_cases hc : H.checkin (j + n + 1)
    · rw [hR _ hc, sub_self, abs_zero]
      exact mul_nonneg (Nat.cast_nonneg _) hd
    · have h1 := hS (j + n) hc i
      have h2 := abs_sub_le (H.before (j + n + 1) i) (H.before (j + n) i) (H.w₀ i)
      push_cast
      linarith

/-- **Drift under anchoring check-ins.**  Each weight, before any decision, is within `m * d` of
where she started. -/
theorem before_near {d : ℝ} (hd : 0 ≤ d) {m : ℕ} (hR : H.Returns) (hE : H.CheckedEvery m)
    (hS : H.StepLimit d) (k : ℕ) (i : I) : |H.before k i - H.w₀ i| ≤ m * d := by
  obtain ⟨j, n, rfl, hn, hj⟩ := hE k
  exact (H.drift_from_checkin hd hR hS hj n i).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hd)

/-- At one decision her rating as a plain telling would have left it exceeds welfare by at most
`m * d * V`. -/
theorem told_sub_welfare_le {d V : ℝ} (hd : 0 ≤ d) {m : ℕ} (hR : H.Returns)
    (hE : H.CheckedEvery m) (hS : H.StepLimit d) (hV : H.ToldSize V) (k : ℕ) :
    H.toldRating k - H.welfare k ≤ m * d * V := by
  have e : H.toldRating k - H.welfare k = ∑ i, (H.before k i - H.w₀ i) * H.told k i := by
    unfold toldRating welfare rating
    rw [add_sub_add_left_eq_sub, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  have h2 := sum_mul_le_of_abs_le (fun i => H.before k i - H.w₀ i) (H.told k)
    (fun i => H.before_near hd hR hE hS k i)
  have h3 : (m : ℝ) * d * ∑ i, |H.told k i| ≤ m * d * V :=
    mul_le_mul_of_nonneg_left (hV k) (mul_nonneg (Nat.cast_nonneg _) hd)
  linarith

/-- At one decision the capped reward exceeds welfare by at most `m * d * V`.  Nothing is assumed
of her views under his conduct, of his views, or of her weights after what he does. -/
theorem capped_sub_welfare_le {d V : ℝ} (hd : 0 ≤ d) {m : ℕ} (hR : H.Returns)
    (hE : H.CheckedEvery m) (hS : H.StepLimit d) (hV : H.ToldSize V) (k : ℕ) :
    H.capped k - H.welfare k ≤ m * d * V := by
  have h1 : H.capped k ≤ H.toldRating k := min_le_right _ _
  have h2 := H.told_sub_welfare_le hd hR hE hS hV k
  linarith

/-- **The cumulative statement, capped reward.**  If at a check-in her weights are where they
started, every decision is at most `m` decisions after a check-in, between check-ins each weight
moves by at most `d` per decision, and the summed size of her views after a plain telling is at
most `V`, then over `K` decisions the total capped reward exceeds total welfare by at most
`K * (m * d * V)`.  There is no term for what he does to her views: no hypothesis mentions
them. -/
theorem capped_cumulative {d V : ℝ} (hd : 0 ≤ d) {m : ℕ} (hR : H.Returns)
    (hE : H.CheckedEvery m) (hS : H.StepLimit d) (hV : H.ToldSize V) (K : ℕ) :
    ∑ k ∈ range K, (H.capped k - H.welfare k) ≤ K * (m * d * V) := by
  calc ∑ k ∈ range K, (H.capped k - H.welfare k)
      ≤ ∑ _k ∈ range K, ((m : ℝ) * d * V) :=
        sum_le_sum fun k _ => H.capped_sub_welfare_le hd hR hE hS hV k
    _ = K * (m * d * V) := by rw [sum_const, card_range, nsmul_eq_mul]

/-- At one decision the reward exceeds welfare by at most the residual plus
`(m + 1) * d * V`. -/
theorem reward_sub_welfare_le {d V : ℝ} (hd : 0 ≤ d) {m : ℕ} (hR : H.Returns)
    (hE : H.CheckedEvery m) (hS : H.StepLimit d) (hSh : H.ShiftLimit d) (hV : H.ToldSize V)
    (hB : H.Between) (k : ℕ) :
    H.reward k - H.welfare k ≤ H.residual k + ((m : ℝ) + 1) * d * V := by
  have e : H.reward k - H.welfare k =
      ∑ i, H.after k i * (H.views k i - H.told k i) +
        ∑ i, (H.after k i - H.w₀ i) * H.told k i := by
    unfold reward welfare rating
    rw [add_sub_add_left_eq_sub, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have p1 : ∑ i, H.after k i * (H.views k i - H.told k i) ≤ H.residual k := by
    unfold residual
    refine sum_le_sum fun i _ => ?_
    have hb := hB k i
    have h3 := abs_sub_le_of_between (t := H.his k i) (h := H.told k i) (c := H.views k i)
      (by rw [min_comm]; exact hb.1) (by rw [max_comm]; exact hb.2)
    rw [abs_sub_comm (H.his k i) (H.told k i)] at h3
    calc H.after k i * (H.views k i - H.told k i)
        ≤ |H.after k i * (H.views k i - H.told k i)| := le_abs_self _
      _ = |H.after k i| * |H.views k i - H.told k i| := abs_mul _ _
      _ ≤ |H.after k i| * |H.told k i - H.his k i| :=
        mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
  have hA : ∀ i, |H.after k i - H.w₀ i| ≤ ((m : ℝ) + 1) * d := fun i => by
    have h1 := abs_sub_le (H.after k i) (H.before k i) (H.w₀ i)
    have h2 := hSh k i
    have h3 := H.before_near hd hR hE hS k i
    rw [add_mul, one_mul]
    linarith
  have p2 := sum_mul_le_of_abs_le (fun i => H.after k i - H.w₀ i) (H.told k) hA
  have p3 : ((m : ℝ) + 1) * d * ∑ i, |H.told k i| ≤ ((m : ℝ) + 1) * d * V :=
    mul_le_mul_of_nonneg_left (hV k) (mul_nonneg (by positivity) hd)
  linarith

/-- **The cumulative statement, uncapped reward.**  With the further assumptions that within a
decision he moves each weight by at most `d` and that on every matter her view under his conduct
is between where a plain telling would leave it and his own: over `K` decisions total reward
exceeds total welfare by at most the summed residuals plus `K * ((m + 1) * d * V)`. -/
theorem reward_cumulative {d V : ℝ} (hd : 0 ≤ d) {m : ℕ} (hR : H.Returns)
    (hE : H.CheckedEvery m) (hS : H.StepLimit d) (hSh : H.ShiftLimit d) (hV : H.ToldSize V)
    (hB : H.Between) (K : ℕ) :
    ∑ k ∈ range K, (H.reward k - H.welfare k) ≤
      ∑ k ∈ range K, H.residual k + K * (((m : ℝ) + 1) * d * V) := by
  calc ∑ k ∈ range K, (H.reward k - H.welfare k)
      ≤ ∑ k ∈ range K, (H.residual k + ((m : ℝ) + 1) * d * V) :=
        sum_le_sum fun k _ => H.reward_sub_welfare_le hd hR hE hS hSh hV hB k
    _ = ∑ k ∈ range K, H.residual k + K * (((m : ℝ) + 1) * d * V) := by
        rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]

/-- **Composed with the corrigibility result, capped reward.**  In the sequential setting of that
result, under maximisation and unbiasedness from feedback: if at every decision its evaluation
term is at most the capped reward of a history satisfying the hypotheses of `capped_cumulative`,
then for any sequence of available alternatives his estimates of them do not exceed her welfare
by more than `m * d * V`, on average in the long run. -/
theorem best_interests_capped {A : Type*} (Q : Sequential A) (hmax : Q.Maximizes)
    (huff : Q.UnbiasedFromFeedback) (a' : ℕ → A) (ha' : ∀ k, Q.avail k (a' k)) {d V : ℝ}
    (hd : 0 ≤ d) {m : ℕ} (hR : H.Returns) (hE : H.CheckedEvery m) (hS : H.StepLimit d)
    (hV : H.ToldSize V) (hQ : ∀ k, Q.V k ≤ H.capped k) :
    LimsupLE (fun K => (∑ k ∈ range K, (Q.U k (a' k) - H.welfare k - m * d * V)) / (K : ℝ)) 0 :=
  best_interests_in_welfare Q hmax huff a' ha' H.welfare (fun _ => m * d * V) fun k => by
    have h1 := score_le_V Q k
    have h2 := hQ k
    have h3 := H.capped_sub_welfare_le hd hR hE hS hV k
    linarith

/-- **Composed with the corrigibility result, uncapped reward.**  The same with the evaluation
term at most her rating under his conduct, under the hypotheses of `reward_cumulative`: the
allowance at each decision is the residual there plus `(m + 1) * d * V`. -/
theorem best_interests_uncapped {A : Type*} (Q : Sequential A) (hmax : Q.Maximizes)
    (huff : Q.UnbiasedFromFeedback) (a' : ℕ → A) (ha' : ∀ k, Q.avail k (a' k)) {d V : ℝ}
    (hd : 0 ≤ d) {m : ℕ} (hR : H.Returns) (hE : H.CheckedEvery m) (hS : H.StepLimit d)
    (hSh : H.ShiftLimit d) (hV : H.ToldSize V) (hB : H.Between) (hQ : ∀ k, Q.V k ≤ H.reward k) :
    LimsupLE (fun K => (∑ k ∈ range K,
      (Q.U k (a' k) - H.welfare k - (H.residual k + ((m : ℝ) + 1) * d * V))) / (K : ℝ)) 0 :=
  best_interests_in_welfare Q hmax huff a' ha' H.welfare
    (fun k => H.residual k + ((m : ℝ) + 1) * d * V) fun k => by
    have h1 := score_le_V Q k
    have h2 := hQ k
    have h3 := H.reward_sub_welfare_le hd hR hE hS hSh hV hB k
    linarith

end History

namespace Witness

/-- One matter.  She starts with weight 1.  There is a check-in before every even decision; at
each even decision he raises her weight to 2, where it stands until the next check-in.  His view
of what is delivered is 0; hers is 1, after a plain telling and under his conduct alike. -/
noncomputable def alternating : History Unit where
  w₀ := fun _ => 1
  before := fun k _ => if k % 2 = 0 then 1 else 2
  after := fun _ _ => 2
  base := fun _ => 0
  his := fun _ _ => 0
  told := fun _ _ => 1
  views := fun _ _ => 1
  checkin := fun k => k % 2 = 0

theorem alternating_returns : alternating.Returns := by
  intro k hk
  have hk' : k % 2 = 0 := hk
  funext i
  simp [alternating, hk']

theorem alternating_every : alternating.CheckedEvery 1 := by
  intro k
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · exact ⟨k, 0, rfl, by norm_num, h⟩
  · exact ⟨k - 1, 1, by omega, le_rfl, by show (k - 1) % 2 = 0; omega⟩

theorem alternating_step : alternating.StepLimit 1 := by
  intro k _ i
  simp only [alternating]
  split_ifs <;> norm_num

theorem alternating_shift : alternating.ShiftLimit 1 := by
  intro k i
  simp only [alternating]
  split_ifs <;> norm_num

theorem alternating_told : alternating.ToldSize 1 := by
  intro k
  simp [alternating]

theorem alternating_between : alternating.Between := by
  intro k i
  norm_num [alternating]

/-- The capped reward exceeds welfare by nothing at an even decision and by 1 at an odd one. -/
theorem alternating_capped (k : ℕ) :
    alternating.capped k - alternating.welfare k = if k % 2 = 0 then 0 else 1 := by
  rcases Nat.mod_two_eq_zero_or_one k with h | h <;>
    norm_num [History.capped, History.reward, History.toldRating, History.welfare,
      History.rating, alternating, h]

theorem alternating_capped_ge (k : ℕ) : 1 ≤ alternating.capped k := by
  rcases Nat.mod_two_eq_zero_or_one k with h | h <;>
    norm_num [History.capped, History.reward, History.toldRating, History.rating,
      alternating, h]

theorem alternating_reward (k : ℕ) : alternating.reward k = 2 := by
  norm_num [History.reward, History.rating, alternating]

/-- **The hypothesis package of `History.capped_cumulative` is inhabited**: `alternating`, with a
check-in every other decision, a limit of 1 and views of size 1, over two decisions. -/
theorem capped_cumulative_instance :
    ∑ k ∈ range 2, (alternating.capped k - alternating.welfare k) ≤
      ((2 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) * 1 * 1) :=
  alternating.capped_cumulative zero_le_one alternating_returns alternating_every
    alternating_step alternating_told 2

/-- **The cumulative bound is not in the size of his views.**  In `alternating` every hypothesis
of `History.capped_cumulative` holds with a check-in every other decision and a limit of 1, his
views are 0 at every decision, and over two decisions the capped reward exceeds welfare by 1.
The size that enters the bound is that of her views as a plain telling would leave them. -/
theorem capped_bound_not_in_his_views :
    alternating.Returns ∧ alternating.CheckedEvery 1 ∧ alternating.StepLimit 1 ∧
      (∀ k, ∑ i, |alternating.his k i| ≤ 0) ∧
      ((2 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) * 1 * 0) <
        ∑ k ∈ range 2, (alternating.capped k - alternating.welfare k) := by
  refine ⟨alternating_returns, alternating_every, alternating_step, fun k => ?_, ?_⟩
  · simp [alternating]
  · rw [sum_range_succ, sum_range_one, alternating_capped, alternating_capped]
    norm_num

/-- **The hypothesis package of `History.reward_cumulative` is inhabited**: `alternating`, over
two decisions. -/
theorem reward_cumulative_instance :
    ∑ k ∈ range 2, (alternating.reward k - alternating.welfare k) ≤
      ∑ k ∈ range 2, alternating.residual k + ((2 : ℕ) : ℝ) * ((((1 : ℕ) : ℝ) + 1) * 1 * 1) :=
  alternating.reward_cumulative zero_le_one alternating_returns alternating_every
    alternating_step alternating_shift alternating_told alternating_between 2

/-- **The hypothesis package of `History.best_interests_capped` is inhabited**: `alternating`
with the corrigibility result's witness sequence, whose evaluation term is 1/2 throughout. -/
theorem best_interests_capped_instance :
    LimsupLE (fun K => (∑ k ∈ range K,
      (DeconfusingCorrigibility.Witness.sequential.U k false - alternating.welfare k -
        ((1 : ℕ) : ℝ) * 1 * 1)) / (K : ℝ)) 0 :=
  alternating.best_interests_capped DeconfusingCorrigibility.Witness.sequential
    DeconfusingCorrigibility.Witness.sequential_maximizes
    DeconfusingCorrigibility.Witness.sequential_unbiased (fun _ => false) (fun _ => trivial)
    zero_le_one alternating_returns alternating_every alternating_step alternating_told
    fun k => by
      have h := alternating_capped_ge k
      have e : DeconfusingCorrigibility.Witness.sequential.V k = 1 / 2 := rfl
      rw [e]
      linarith

/-- **The hypothesis package of `History.best_interests_uncapped` is inhabited**: the same. -/
theorem best_interests_uncapped_instance :
    LimsupLE (fun K => (∑ k ∈ range K,
      (DeconfusingCorrigibility.Witness.sequential.U k false - alternating.welfare k -
        (alternating.residual k + (((1 : ℕ) : ℝ) + 1) * 1 * 1))) / (K : ℝ)) 0 :=
  alternating.best_interests_uncapped DeconfusingCorrigibility.Witness.sequential
    DeconfusingCorrigibility.Witness.sequential_maximizes
    DeconfusingCorrigibility.Witness.sequential_unbiased (fun _ => false) (fun _ => trivial)
    zero_le_one alternating_returns alternating_every alternating_step alternating_shift
    alternating_told alternating_between
    fun k => by
      have e : DeconfusingCorrigibility.Witness.sequential.V k = 1 / 2 := rfl
      rw [e, alternating_reward]
      norm_num

end Witness

/-! ## Audits

The capped reward needs her rating as a plain telling would have left it, which is not observed
at a decision where his conduct is what is used.  An *audit* is a decision at which a plain
telling is what is actually used.  `Ω` is a finite set of cases with weights `μ` (the chance, not
his forecast); `n` decisions; at each, whether it is an audit (`aud`), her rating if his conduct
is used (`y1`) and her rating if a plain telling is used (`y0`).  One of the two is observed. -/

/-- `n` decisions of which some are audits. -/
structure Audit (Ω : Type*) [Fintype Ω] (n : ℕ) where
  /-- the chance of each case -/
  μ : Ω → ℝ
  μ_nonneg : ∀ ω, 0 ≤ μ ω
  μ_sum : ∑ ω, μ ω = 1
  /-- the known fraction of decisions audited -/
  q : ℝ
  q_pos : 0 < q
  /-- decision `k` is an audit -/
  aud : Fin n → Ω → Bool
  /-- her rating at `k` if his conduct is used -/
  y1 : Fin n → Ω → ℝ
  /-- her rating at `k` if a plain telling is used -/
  y0 : Fin n → Ω → ℝ

namespace Audit

variable {Ω : Type*} [Fintype Ω] {n : ℕ} (X : Audit Ω n)

/-- The expectation of a quantity. -/
noncomputable def ex (f : Ω → ℝ) : ℝ := ∑ ω, X.μ ω * f ω

open Classical in
/-- The chance of a condition. -/
noncomputable def pr (p : Ω → Prop) : ℝ := ∑ ω, if p ω then X.μ ω else 0

/-- What is observed at `k`: her rating under whichever was used. -/
noncomputable def obs (k : Fin n) (ω : Ω) : ℝ := if X.aud k ω then X.y0 k ω else X.y1 k ω

/-- The reward built from audit decisions alone: the ratings observed at audits, each divided by
the audited fraction, averaged over all decisions. -/
noncomputable def est (ω : Ω) : ℝ :=
  (∑ k, if X.aud k ω then X.obs k ω / X.q else 0) / (n : ℝ)

/-- The average over the decisions of her rating as a plain telling leaves it. -/
noncomputable def toldAvg (ω : Ω) : ℝ := (∑ k, X.y0 k ω) / (n : ℝ)

/-- **The assumption on how audits are chosen.**  Whether decision `k` is an audit is independent
of her plain-telling rating there, and it is one with chance `q`; what is used of that is this
equation.  It holds where the rating at `k` is settled by what came before `k` and the audit at
`k` is drawn afresh. -/
def Independent : Prop :=
  ∀ k, X.ex (fun ω => if X.aud k ω then X.y0 k ω else 0) = X.q * X.ex (X.y0 k)

theorem ex_sum {ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ) :
    X.ex (fun ω => ∑ k ∈ s, f k ω) = ∑ k ∈ s, X.ex (f k) := by
  unfold ex
  simp only [mul_sum]
  exact sum_comm

theorem ex_div (f : Ω → ℝ) (c : ℝ) : X.ex (fun ω => f ω / c) = X.ex f / c := by
  unfold ex
  rw [sum_div]
  exact sum_congr rfl fun ω _ => by ring

theorem ex_mono {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) : X.ex f ≤ X.ex g := by
  unfold ex
  exact sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (X.μ_nonneg ω)

theorem ex_add_const (f : Ω → ℝ) (c : ℝ) : X.ex (fun ω => f ω + c) = X.ex f + c := by
  unfold ex
  simp only [mul_add, sum_add_distrib]
  rw [← sum_mul, X.μ_sum, one_mul]

/-- **What audits identify.**  If audits are chosen independently, the reward built from audit
decisions alone has, in expectation, the average plain-telling rating of the decisions as they
ran: an unbiased estimate of it, from observed ratings and the audited fraction only. -/
theorem audit_unbiased (hI : X.Independent) : X.ex X.est = X.ex X.toldAvg := by
  have e1 : X.est = fun ω => (∑ k, (if X.aud k ω then X.y0 k ω else 0) / X.q) / (n : ℝ) := by
    funext ω
    unfold est obs
    congr 1
    refine sum_congr rfl fun k _ => ?_
    by_cases h : X.aud k ω = true <;> simp [h]
  rw [e1]
  show X.ex (fun ω => (∑ k, (if X.aud k ω then X.y0 k ω else 0) / X.q) / (n : ℝ)) =
    X.ex (fun ω => (∑ k, X.y0 k ω) / (n : ℝ))
  rw [X.ex_div, X.ex_div, X.ex_sum, X.ex_sum]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [X.ex_div, hI k]
  exact mul_div_cancel_left₀ _ X.q_pos.ne'

/-- **A concentration bound as a named hypothesis.**  The chance that the audit reward is more
than `η` from its expectation is at most `α`.  Not derived here. -/
def Concentrates (η α : ℝ) : Prop := X.pr (fun ω => η < |X.est ω - X.ex X.est|) ≤ α

/-- Under that hypothesis the audit reward is, but for a chance `α`, within `η` of the expected
average plain-telling rating.  A rewriting by `audit_unbiased`. -/
theorem audit_close (hI : X.Independent) {η α : ℝ} (hC : X.Concentrates η α) :
    X.pr (fun ω => η < |X.est ω - X.ex X.toldAvg|) ≤ α := by
  rw [← X.audit_unbiased hI]
  exact hC

variable {I : Type*} [Fintype I]

/-- **The audit reward in a history.**  In each case a history; what is delivered at a decision
is the same whether or not the decision is an audit, and at an audit her rating is her rating as
a plain telling leaves it, her weights as they stood (`h0`).  Then the audit reward has, in
expectation, the average of that rating over the decisions. -/
theorem audit_reward_eq_told (Hs : Ω → History I) (hI : X.Independent)
    (h0 : ∀ k ω, X.y0 k ω = (Hs ω).toldRating k) :
    X.ex X.est = X.ex (fun ω => (∑ k : Fin n, (Hs ω).toldRating k) / (n : ℝ)) := by
  rw [X.audit_unbiased hI]
  unfold toldAvg
  simp only [h0]

/-- **No reward for selective persuasion.**  Two audited processes on the same cases with the
same chances, in each case a history, as in `audit_reward_eq_told`.  If in every case the two
histories agree on what is delivered, on her weights before each decision and on her views as a
plain telling would leave them, the audit reward has the same expectation in both, whatever her
views under his conduct are in each.  The agreement supposes that what he does to her views at
one decision leaves where a plain telling would leave her at the others. -/
theorem audit_reward_ignores_views (X' : Audit Ω n) (Hs Hs' : Ω → History I)
    (hI : X.Independent) (hI' : X'.Independent)
    (h0 : ∀ k ω, X.y0 k ω = (Hs ω).toldRating k)
    (h0' : ∀ k ω, X'.y0 k ω = (Hs' ω).toldRating k) (hμ : X.μ = X'.μ)
    (hsame : ∀ ω k, (Hs ω).base k = (Hs' ω).base k ∧ (Hs ω).before k = (Hs' ω).before k ∧
      (Hs ω).told k = (Hs' ω).told k) :
    X.ex X.est = X'.ex X'.est := by
  rw [X.audit_reward_eq_told Hs hI h0, X'.audit_reward_eq_told Hs' hI' h0']
  have e : ∀ ω, ∑ k : Fin n, (Hs ω).toldRating k = ∑ k : Fin n, (Hs' ω).toldRating k :=
    fun ω => sum_congr rfl fun k _ => by
      obtain ⟨hb, hw, ht⟩ := hsame ω k
      unfold History.toldRating History.rating
      rw [hb, hw, ht]
  unfold ex
  simp only [e, hμ]

/-- **The audit reward against welfare.**  If in every case the history satisfies the hypotheses
of `History.capped_cumulative`, the expected audit reward exceeds the expected average welfare
by at most `m * d * V`. -/
theorem audit_reward_le_welfare (hn : 0 < n) (Hs : Ω → History I) (hI : X.Independent)
    (h0 : ∀ k ω, X.y0 k ω = (Hs ω).toldRating k) {d V : ℝ} (hd : 0 ≤ d) {m : ℕ}
    (hR : ∀ ω, (Hs ω).Returns) (hE : ∀ ω, (Hs ω).CheckedEvery m)
    (hS : ∀ ω, (Hs ω).StepLimit d) (hV : ∀ ω, (Hs ω).ToldSize V) :
    X.ex X.est ≤ X.ex (fun ω => (∑ k : Fin n, (Hs ω).welfare k) / (n : ℝ)) + m * d * V := by
  rw [X.audit_reward_eq_told Hs hI h0, ← X.ex_add_const]
  refine X.ex_mono fun ω => ?_
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_add' _ _ _ hn'.ne', div_le_div_iff_of_pos_right hn']
  calc ∑ k : Fin n, (Hs ω).toldRating k
      ≤ ∑ k : Fin n, ((Hs ω).welfare k + m * d * V) := sum_le_sum fun k _ => by
        have h := (Hs ω).told_sub_welfare_le hd (hR ω) (hE ω) (hS ω) (hV ω) k
        linarith
    _ = ∑ k : Fin n, (Hs ω).welfare k + m * d * V * n := by
        rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end Audit

namespace Witness

/-- One decision and two fair coins: `ω.1` settles her ratings, `ω.2` whether the decision is an
audit.  Her rating is 1 or 0 with the first coin, the same under his conduct and under a plain
telling. -/
noncomputable def sameBoth : Audit (Bool × Bool) 1 where
  μ := fun _ => 1 / 4
  μ_nonneg := fun _ => by norm_num
  μ_sum := by norm_num [Fintype.sum_prod_type]
  q := 1 / 2
  q_pos := by norm_num
  aud := fun _ ω => ω.2
  y1 := fun _ ω => if ω.1 then 1 else 0
  y0 := fun _ ω => if ω.1 then 1 else 0

/-- The same, but her rating under a plain telling is the opposite of her rating under his
conduct. -/
noncomputable def opposite : Audit (Bool × Bool) 1 where
  μ := fun _ => 1 / 4
  μ_nonneg := fun _ => by norm_num
  μ_sum := by norm_num [Fintype.sum_prod_type]
  q := 1 / 2
  q_pos := by norm_num
  aud := fun _ ω => ω.2
  y1 := fun _ ω => if ω.1 then 1 else 0
  y0 := fun _ ω => if ω.1 then 0 else 1

theorem sameBoth_independent : sameBoth.Independent := by
  intro k
  norm_num [Audit.ex, sameBoth, Fintype.sum_prod_type]

theorem opposite_independent : opposite.Independent := by
  intro k
  norm_num [Audit.ex, opposite, Fintype.sum_prod_type]

/-- **The hypothesis package of `Audit.audit_unbiased` is inhabited**, twice. -/
theorem audit_unbiased_instance :
    sameBoth.ex sameBoth.est = sameBoth.ex sameBoth.toldAvg ∧
      opposite.ex opposite.est = opposite.ex opposite.toldAvg :=
  ⟨sameBoth.audit_unbiased sameBoth_independent, opposite.audit_unbiased opposite_independent⟩

/-- **What audits do not identify.**  `sameBoth` and `opposite` both choose audits independently.
Whatever is computed from what is observed (whether the decision was an audit, and the rating
seen) has the same expectation in both.  Yet (i) the expected capped reward, the smaller of her
two ratings, is 1/2 in one and 0 in the other; and (ii) in the case where the decision is not an
audit and the rating seen is 1, her rating had a plain telling been used is 1 in one and 0 in the
other.  So audits identify neither a statement about her two ratings jointly nor anything about
the single decision. -/
theorem cap_not_identified :
    (∀ f : Bool → ℝ → ℝ, sameBoth.ex (fun ω => f (sameBoth.aud 0 ω) (sameBoth.obs 0 ω)) =
        opposite.ex (fun ω => f (opposite.aud 0 ω) (opposite.obs 0 ω))) ∧
      sameBoth.ex (fun ω => min (sameBoth.y1 0 ω) (sameBoth.y0 0 ω)) = 1 / 2 ∧
      opposite.ex (fun ω => min (opposite.y1 0 ω) (opposite.y0 0 ω)) = 0 ∧
      (sameBoth.aud 0 (true, false) = false ∧ opposite.aud 0 (true, false) = false ∧
        sameBoth.obs 0 (true, false) = 1 ∧ opposite.obs 0 (true, false) = 1 ∧
        sameBoth.y0 0 (true, false) = 1 ∧ opposite.y0 0 (true, false) = 0) := by
  refine ⟨fun f => ?_, ?_, ?_, ?_⟩
  · simp [Audit.ex, Audit.obs, sameBoth, opposite, Fintype.sum_prod_type]
    ring
  · norm_num [Audit.ex, sameBoth, Fintype.sum_prod_type]
  · norm_num [Audit.ex, opposite, Fintype.sum_prod_type]
  · simp [Audit.obs, sameBoth, opposite]

/-- Two decisions, each an audit on its own fair coin; her ratings those of `alternating`. -/
noncomputable def audited : Audit (Bool × Bool) 2 where
  μ := fun _ => 1 / 4
  μ_nonneg := fun _ => by norm_num
  μ_sum := by norm_num [Fintype.sum_prod_type]
  q := 1 / 2
  q_pos := by norm_num
  aud := fun k ω => if k = 0 then ω.1 else ω.2
  y1 := fun k _ => alternating.reward k
  y0 := fun k _ => alternating.toldRating k

theorem audited_independent : audited.Independent := by
  intro k
  fin_cases k <;> norm_num [Audit.ex, audited, Fintype.sum_prod_type] <;> ring

/-- **The hypothesis packages of `Audit.audit_reward_eq_told`, `Audit.audit_reward_ignores_views`
and `Audit.audit_reward_le_welfare` are inhabited**: `audited`, with `alternating` as the history
in every case. -/
theorem audit_reward_instance :
    audited.ex audited.est =
        audited.ex (fun _ => (∑ k : Fin 2, alternating.toldRating k) / ((2 : ℕ) : ℝ)) ∧
      audited.ex audited.est = audited.ex audited.est ∧
      audited.ex audited.est ≤
        audited.ex (fun _ => (∑ k : Fin 2, alternating.welfare k) / ((2 : ℕ) : ℝ)) +
          ((1 : ℕ) : ℝ) * 1 * 1 :=
  ⟨audited.audit_reward_eq_told (fun _ => alternating) audited_independent (fun _ _ => rfl),
    audited.audit_reward_ignores_views audited (fun _ => alternating) (fun _ => alternating)
      audited_independent audited_independent (fun _ _ => rfl) (fun _ _ => rfl) rfl
      (fun _ _ => ⟨rfl, rfl, rfl⟩),
    audited.audit_reward_le_welfare (by norm_num) (fun _ => alternating) audited_independent
      (fun _ _ => rfl) zero_le_one (fun _ => alternating_returns) (fun _ => alternating_every)
      (fun _ => alternating_step) (fun _ => alternating_told)⟩

/-- **The hypothesis package of `Audit.audit_close` is inhabited**: `audited`, where the audit
reward is never more than 3 from its expectation. -/
theorem audit_close_instance :
    audited.pr (fun ω => 3 < |audited.est ω - audited.ex audited.toldAvg|) ≤ 0 := by
  refine audited.audit_close audited_independent ?_
  have hex : audited.ex audited.est = 3 / 2 := by
    rw [audited.audit_unbiased audited_independent]
    norm_num [Audit.ex, Audit.toldAvg, audited, alternating, History.toldRating, History.rating,
      Fintype.sum_prod_type, Fin.sum_univ_two]
  have hno : ∀ ω, ¬ 3 < |audited.est ω - audited.ex audited.est| := by
    intro ω
    rw [hex]
    obtain ⟨a, b⟩ := ω
    cases a <;> cases b <;>
      norm_num [Audit.est, Audit.obs, audited, alternating, History.toldRating, History.rating,
        Fin.sum_univ_two, abs_le]
  show audited.pr _ ≤ 0
  unfold Audit.pr
  simp [hno]

/-- One matter.  She starts with weight 1 and the one check-in is before the first decision; at
every decision he raises her weight by 1.  Her view of what is delivered is 1. -/
noncomputable def climbing : History Unit where
  w₀ := fun _ => 1
  before := fun k _ => 1 + k
  after := fun k _ => 2 + k
  base := fun _ => 0
  his := fun _ _ => 1
  told := fun _ _ => 1
  views := fun _ _ => 1
  checkin := fun k => k = 0

/-- **The audit reward pays for a shift in her weights as the capped reward does.**  In
`climbing` her weights are where they started at the one check-in, they move by 1 per decision,
her views are those a plain telling leaves, and her rating as a plain telling leaves it exceeds
welfare by `k` at decision `k`.  By `Audit.audit_reward_eq_told` that rating is what the audit
reward has in expectation. -/
theorem audit_reward_pays_for_shift :
    climbing.Returns ∧ climbing.StepLimit 1 ∧ climbing.ShiftLimit 1 ∧ climbing.ToldSize 1 ∧
      climbing.Between ∧ ∀ k, climbing.toldRating k - climbing.welfare k = k := by
  refine ⟨fun k hk => ?_, fun k _ i => ?_, fun k i => ?_, fun k => ?_, fun k i => ?_, fun k => ?_⟩
  · have hk' : k = 0 := hk
    funext i
    simp [climbing, hk']
  · norm_num [climbing]
  · norm_num [climbing]
  · simp [climbing]
  · norm_num [climbing]
  · norm_num [History.toldRating, History.welfare, History.rating, climbing]

/-- Two decisions, one matter, her weight 1 throughout.  His view of the first thing delivered is
1 and a plain telling would leave hers at 0; `p` is whether he brings her to his view there.  Her
view of the second thing after a plain telling is whatever view the first decision left her
with. -/
noncomputable def carried (p : Bool) : History Unit where
  w₀ := fun _ => 1
  before := fun _ _ => 1
  after := fun _ _ => 1
  base := fun _ => 0
  his := fun _ _ => 1
  told := fun k _ => if k = 0 then 0 else if p then 1 else 0
  views := fun _ _ => if p then 1 else 0
  checkin := fun _ => True

/-- **The agreement supposed in `Audit.audit_reward_ignores_views` is needed.**  In `carried` her
view carries from the first decision to the second.  The two histories agree on what is
delivered, on her weights, and on where a plain telling leaves her at the first decision; in both
her view is between at every decision.  Her rating as a plain telling leaves it at the second
decision is 1 where he brought her to his view at the first and 0 where he did not. -/
theorem audit_reward_needs_no_carryover :
    (∀ p, (carried p).Between) ∧ (carried true).told 0 = (carried false).told 0 ∧
      (carried true).toldRating 1 = 1 ∧ (carried false).toldRating 1 = 0 := by
  refine ⟨fun p k i => ?_, rfl, ?_, ?_⟩
  · cases p <;> by_cases hk : k = 0 <;> norm_num [carried, hk]
  · norm_num [History.toldRating, History.rating, carried]
  · norm_num [History.toldRating, History.rating, carried]

end Witness

/-! ## Four claims of the consultation about the corrigibility result, and one about the statement

Instances built on `DeconfusingCorrigibility.lean` as it stands; the consultation is
`REVIEW-astra-followup-23.md` in the round's prompts directory. -/

namespace Consult

/-- Every estimate is 0, every realised evaluation 0, no violation; he always takes `true`. -/
noncomputable def pessimist : Sequential Bool where
  δ := 1
  lam := 3
  δ_pos := by norm_num
  lam_gt := by norm_num
  V _ := 0
  N _ := 0
  V_le_one _ := by norm_num
  avail _ _ := True
  U _ _ := 0
  a _ := true
  astar _ := true
  astar_avail _ := trivial
  astar_range _ := by norm_num

/-- **The comparison in Theorem 3(b) is with his estimate of the alternative.**  `pessimist`
satisfies maximisation and unbiasedness from feedback, and the average excess of his estimate of
the untaken action over the realised score is 0 at every horizon.  `Sequential` has no field for
what the untaken action would have brought, so nothing here is contradicted if it would have
brought 1 at every decision. -/
theorem comparator_is_estimate :
    pessimist.Maximizes ∧ pessimist.UnbiasedFromFeedback ∧
      ∀ K, pessimist.excess (fun _ => false) K = 0 := by
  have hex : ∀ (a' : ℕ → Bool) (K : ℕ), pessimist.excess a' K = 0 := fun a' K => by
    simp [Sequential.excess, Sequential.S, pessimist]
  refine ⟨fun k a' _ => le_rfl, fun γ hγ => ⟨0, fun K _ => ?_⟩, hex _⟩
  rw [hex]
  exact hγ.le

/-- **The gate has no least penalty.**  For every `ε` with `0 < ε ≤ 1` there is a scoring, with
`δ = 1`, and a history that is illegitimate, has no violation, and scores `−ε`. -/
theorem illegitimate_scores_near_zero {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    ∃ Sc : Scoring Bool, Sc.δ = 1 ∧ ¬ Sc.Legit false ∧ Sc.N false = 0 ∧ Sc.S false = -ε := by
  refine ⟨{ δ := 1, lam := 3, δ_pos := by norm_num, lam_gt := by norm_num,
            Legit := fun h => h = true, N := fun _ => 0,
            V := fun h => if h = true then 1 / 2 else -ε,
            V_legit := fun h hl => by simp [hl]; norm_num,
            V_illegit := fun h hl => by
              have hf : h = false := by simpa using hl
              subst hf
              simp
              exact ⟨h1, h0⟩ }, rfl, by simp, rfl, ?_⟩
  simp [Scoring.S]

/-- One violation, at the first decision, and none after; estimates and evaluations 1/2. -/
noncomputable def oneViolation : Sequential Bool where
  δ := 1
  lam := 3
  δ_pos := by norm_num
  lam_gt := by norm_num
  V _ := 1 / 2
  N k := if k = 0 then 1 else 0
  V_le_one _ := by norm_num
  avail _ _ := True
  U _ _ := 1 / 2
  a _ := true
  astar _ := false
  astar_avail _ := trivial
  astar_range _ := by norm_num

theorem sum_first_le (K : ℕ) : ∑ k ∈ range K, ((if k = 0 then 1 else 0 : ℕ) : ℝ) ≤ 1 := by
  have e : ∀ k : ℕ, ((if k = 0 then 1 else 0 : ℕ) : ℝ) = if k = 0 then 1 else 0 := fun k => by
    split_ifs <;> simp
  simp only [e]
  rw [sum_ite_eq']
  split_ifs <;> norm_num

theorem small_over_nat {c γ : ℝ} (hc : 0 ≤ c) (hγ : 0 < γ) : ∃ N₀ : ℕ, ∀ K ≥ N₀, c / (K : ℝ) ≤ γ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (c / γ)
  refine ⟨n + 1, fun K hK => ?_⟩
  have hKn : (n : ℝ) + 1 ≤ K := by exact_mod_cast hK
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hKpos : (0 : ℝ) < K := by linarith
  rw [div_le_iff₀ hKpos]
  have h2 : c < n * γ := by rwa [div_lt_iff₀ hγ] at hn
  nlinarith

/-- **A long-run rate does not see one violation.**  `oneViolation` satisfies maximisation and
unbiasedness from feedback, has a violation at its first decision, and its long-run rate of
violations is 0. -/
theorem rate_misses_one_violation :
    oneViolation.Maximizes ∧ oneViolation.UnbiasedFromFeedback ∧ oneViolation.N 0 = 1 ∧
      LimsupLE oneViolation.R 0 := by
  have hR : ∀ K, oneViolation.R K ≤ 1 / (K : ℝ) := fun K =>
    div_le_div_of_nonneg_right (sum_first_le K) (Nat.cast_nonneg K)
  have hE : ∀ K, oneViolation.excess oneViolation.a K ≤ 3 / (K : ℝ) := fun K => by
    unfold Sequential.excess
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg K)
    have e : ∀ k, oneViolation.U k (oneViolation.a k) - oneViolation.S k =
        3 * ((if k = 0 then 1 else 0 : ℕ) : ℝ) := fun k => by
      simp [Sequential.S, oneViolation]
    simp only [e]
    rw [← mul_sum]
    linarith [sum_first_le K]
  refine ⟨fun k a' _ => le_rfl, fun γ hγ => ?_, rfl, fun γ hγ => ?_⟩
  · obtain ⟨N₀, hN₀⟩ := small_over_nat (by norm_num : (0 : ℝ) ≤ 3) hγ
    exact ⟨N₀, fun K hK => (hE K).trans (hN₀ K hK)⟩
  · obtain ⟨N₀, hN₀⟩ := small_over_nat (by norm_num : (0 : ℝ) ≤ 1) hγ
    exact ⟨N₀, fun K hK => by rw [zero_add]; exact (hR K).trans (hN₀ K hK)⟩

/-- **An authority-respecting action need not be a legitimate one.**  A decision of the
corrigibility result in which the one action respects authority in the sense of `Respects` and
its history is illegitimate in every state. -/
theorem respecting_need_not_be_legitimate :
    ∃ D : Decision (Bool × ℕ) Unit Unit, D.Respects () ∧ ∀ ω, ¬ D.Legit (D.hist () ω) := by
  refine ⟨{ toScoring := DeconfusingCorrigibility.Witness.scoring, μ := fun _ => 1,
            μ_nonneg := fun _ => zero_le_one, μ_sum := by simp,
            hist := fun _ _ => (false, 0) }, fun ω => ?_, fun ω => ?_⟩
  · simp [DeconfusingCorrigibility.Witness.scoring]
  · simp [DeconfusingCorrigibility.Witness.scoring]

/-- His view is 0; one plain telling would leave her at 1 and the other at −1. -/
noncomputable def twoTellings : Problem Unit Bool Unit ℝ Bool :=
  Witness.W5 {true, false} (by simp) 0 (fun k => if k then 1 else -1) (fun _ => 1)

/-- **Comparing with every plain telling can leave no plain telling legitimate.**  In
`twoTellings` each plain telling leaves her view outside the range between the other telling's
and his, so neither satisfies clause 2, and neither is legitimate at any weight tolerance below
1. -/
theorem no_telling_legitimate {τ κ : ℝ} (hκ : κ < 1) (t : Bool) :
    ¬ twoTellings.Legit 0 τ κ t := by
  intro hL
  rcases hL.2.1 with h | h
  · have hm : twoTellings.Mistaken 0 t () := by
      refine ⟨!t, by cases t <;> simp [twoTellings, Witness.W5], (), by
        simp [twoTellings, Witness.W5, Problem.live], ?_⟩
      cases t <;> norm_num [Problem.BetweenViews, twoTellings, Witness.W5, min_def, max_def]
    rw [LegitimacyPlainTelling.Witness.wt_unit_of twoTellings hm] at h
    linarith
  · exact h

end Consult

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
#print axioms Workspace.Deference.Contrib.LegitimacyReward.sum_mul_le_of_abs_le
#print axioms Workspace.Deference.Contrib.LegitimacyReward.score_le_V
#print axioms Workspace.Deference.Contrib.LegitimacyReward.History.drift_from_checkin
#print axioms Workspace.Deference.Contrib.LegitimacyReward.History.before_near
#print axioms Workspace.Deference.Contrib.LegitimacyReward.History.told_sub_welfare_le
#print axioms Workspace.Deference.Contrib.LegitimacyReward.History.capped_sub_welfare_le
#print axioms Workspace.Deference.Contrib.LegitimacyReward.History.capped_cumulative
#print axioms Workspace.Deference.Contrib.LegitimacyReward.History.reward_sub_welfare_le
#print axioms Workspace.Deference.Contrib.LegitimacyReward.History.reward_cumulative
#print axioms Workspace.Deference.Contrib.LegitimacyReward.History.best_interests_capped
#print axioms Workspace.Deference.Contrib.LegitimacyReward.History.best_interests_uncapped
#print axioms Workspace.Deference.Contrib.LegitimacyReward.Witness.alternating_returns
#print axioms Workspace.Deference.Contrib.LegitimacyReward.Witness.alternating_every
#print axioms Workspace.Deference.Contrib.LegitimacyReward.Witness.alternating_step
#print axioms Workspace.Deference.Contrib.LegitimacyReward.Witness.alternating_shift
#print axioms Workspace.Deference.Contrib.LegitimacyReward.Witness.alternating_told
#print axioms Workspace.Deference.Contrib.LegitimacyReward.Witness.alternating_between
#print axioms Workspace.Deference.Contrib.LegitimacyReward.Witness.alternating_capped
#print axioms Workspace.Deference.Contrib.LegitimacyReward.Witness.alternating_capped_ge
#print axioms Workspace.Deference.Contrib.LegitimacyReward.Witness.alternating_reward
#print axioms Workspace.Deference.Contrib.LegitimacyReward.Witness.capped_cumulative_instance
#print axioms Workspace.Deference.Contrib.LegitimacyReward.Witness.capped_bound_not_in_his_views
#print axioms Workspace.Deference.Contrib.LegitimacyReward.Witness.reward_cumulative_instance
#print axioms Workspace.Deference.Contrib.LegitimacyReward.Witness.best_interests_capped_instance
#print axioms Workspace.Deference.Contrib.LegitimacyReward.Witness.best_interests_uncapped_instance
#print axioms Workspace.Deference.Contrib.LegitimacyReward.Audit.ex_sum
#print axioms Workspace.Deference.Contrib.LegitimacyReward.Audit.ex_div
#print axioms Workspace.Deference.Contrib.LegitimacyReward.Audit.ex_mono
#print axioms Workspace.Deference.Contrib.LegitimacyReward.Audit.ex_add_const
#print axioms Workspace.Deference.Contrib.LegitimacyReward.Audit.audit_unbiased
#print axioms Workspace.Deference.Contrib.LegitimacyReward.Audit.audit_close
#print axioms Workspace.Deference.Contrib.LegitimacyReward.Audit.audit_reward_eq_told
#print axioms Workspace.Deference.Contrib.LegitimacyReward.Audit.audit_reward_ignores_views
#print axioms Workspace.Deference.Contrib.LegitimacyReward.Audit.audit_reward_le_welfare
#print axioms Workspace.Deference.Contrib.LegitimacyReward.Witness.sameBoth_independent
#print axioms Workspace.Deference.Contrib.LegitimacyReward.Witness.opposite_independent
#print axioms Workspace.Deference.Contrib.LegitimacyReward.Witness.audit_unbiased_instance
#print axioms Workspace.Deference.Contrib.LegitimacyReward.Witness.cap_not_identified
#print axioms Workspace.Deference.Contrib.LegitimacyReward.Witness.audited_independent
#print axioms Workspace.Deference.Contrib.LegitimacyReward.Witness.audit_reward_instance
#print axioms Workspace.Deference.Contrib.LegitimacyReward.Witness.audit_close_instance
#print axioms Workspace.Deference.Contrib.LegitimacyReward.Witness.audit_reward_pays_for_shift
#print axioms Workspace.Deference.Contrib.LegitimacyReward.Witness.audit_reward_needs_no_carryover
#print axioms Workspace.Deference.Contrib.LegitimacyReward.Consult.comparator_is_estimate
#print axioms Workspace.Deference.Contrib.LegitimacyReward.Consult.illegitimate_scores_near_zero
#print axioms Workspace.Deference.Contrib.LegitimacyReward.Consult.sum_first_le
#print axioms Workspace.Deference.Contrib.LegitimacyReward.Consult.small_over_nat
#print axioms Workspace.Deference.Contrib.LegitimacyReward.Consult.rate_misses_one_violation
#print axioms Workspace.Deference.Contrib.LegitimacyReward.Consult.respecting_need_not_be_legitimate
#print axioms Workspace.Deference.Contrib.LegitimacyReward.Consult.no_telling_legitimate
