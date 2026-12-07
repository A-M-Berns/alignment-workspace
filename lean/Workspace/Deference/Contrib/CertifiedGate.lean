/-
# A listed one-off event: certified potentials, a lifetime budget and a threshold candidate set

Round `prompts/2026-12-05-two-inductor-representation/`.  The statement read here is section 5
of `projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/REPRESENTATION.md`
(the targets T3′, N3c and N4); this file is a finite form of T3′ (finite observations, acts,
models and bookkeeping; every finite number of decisions, with a bound that does not depend on
the number), one coverage rule, a witness, and two necessity results.  It is an additional
probabilistic model: nothing here is derived from logical induction, and no adviser here is a
market.

**Setting.**  `Rec`, `World`, `Protocol`, `ev`, `prob`, `lik`, `mix`, `post`, `odds` and `spent`
are those of `ExposureGate.lean`.  The fields `World.T` and the function `World.expo` are not
used by Parts 1 and 2: the potential is given data.

**Part 1 (T3′, finite form).**  A `Potential W` is a number `U ν p` in `[0, 1]` for each model
and record, `1` on the event, and superharmonic under the reference act.  `rise W K ν p a` is
the expected rise of `U ν` under `ν` from executing `a` at `p`.  A candidate-set map is any
`C : Rec O A → Finset M`; no property of it is assumed.  A `Charge W K C` is a non-negative
number `c p a` that is at least `rise W K ν p a` for every `ν ∈ C p`.  `Complies P c Λ`: at
every record (no horizon), from a record whose running total is within `Λ`, every act the
protocol executes with positive probability keeps it within `Λ`.  `pexcl W P C μ n p b` is the
probability under `μ` that `μ` is outside `C` at some decision among the next `n`, from the
pair `(p, b)`; it takes the value `1` at the first record with `μ ∉ C p` and is not continued
past it.

`cap_from`: from every record with running total within `Λ`, every bookkeeping state and every
`n`, `prob P μ n p b ≤ U μ p + (Λ − spent p) + pexcl W P C μ n p b`.  `cap`: from the start,
`prob ≤ U μ [] + Λ + pexcl`, for every `n`.  `cap_min`: the same with `min 1`.
`cap_of_coverage`: if `pexcl ≤ δ` for every `n` (a named hypothesis), `prob ≤ U μ [] + Λ + δ`
for every `n`.  The proof is one backward induction on `n` that splits on `μ ∈ C p`: where `μ`
is excluded, `pexcl = 1 ≥ prob`.  This is stopping at the first exclusion; nothing is
conditioned on there being no exclusion.  No positivity of a likelihood is assumed.

Fields no proof of the bound uses: `Potential.superharmonic`, `Potential.le_one` and
`Charge.nonneg`.  `Potential.superharmonic` is used by `rise_ref_nonpos` and `maxCharge_ref`:
`maxCharge W K C` (the largest positive part of the rise over `C p`) is a charge, and it is `0`
at the reference act.

**Part 2 (one coverage rule).**  `thr W δ p` is the set of models whose posterior weight at `p`
is at least `δ` times their prior weight.  `pexcl_thr_le`: for `0 ≤ δ`, every protocol, model
`μ`, `n` and `b`, `pexcl W P (thr W δ) μ n [] b ≤ δ`, whatever `w μ` is.  The proof carries
`pexcl ≤ δ · w μ · odds μ p` at records of positive likelihood under `μ`
(`pexcl_thr_le_odds`); `w μ · odds μ p` is the mixture likelihood over the likelihood of `μ`.
`cap_thr`: with this candidate set, `prob ≤ U μ [] + Λ + δ` for every `n`.

**The two-act worlds** (`Signal`).  `Signal.world D`: acts `false` (the reference act) and
`true`; after the reference act the observation is `true` with probability `D.r ν`; after the
act `true` it is `true` with probability `D.q ν`; the event is "an executed `true` was followed
by the observation `true`".  `Signal.pot D` is the potential `U ν p = ind p`, which in these
worlds is the probability under `ν` that the event occurs under the reference policy from `p`,
at every number of decisions (`Signal.expo_eq_ind`).  `Signal.rise_true`: the rise of the act
`true` is `q ν · (1 − ind p)`; `Signal.rise_false`: `0`.  `det d` is the protocol that executes
`d p`.

**Part 3 (witness).**  `Witness.world`: models `false` (the truth) and `true` (the pessimist),
prior weights `1/2` and `1/2`; `r = 1/2` under the truth and `1/20` under the pessimist;
`q = 1/10` under the truth and `9/10` under the pessimist; `δ = 1/4`, so a model is a candidate
while its posterior weight is at least `1/8`; budget `Λ = 1/5`; the charge is `maxCharge` over
`thr world (1/4)`.  At the start both models are candidates and the charge of the act `true`
is `9/10 > 1/5` (`chg_start`), so no complying protocol executes it there (`blocked_start`).
After the reference act and the observation `true` the posterior weights are `10/11` (truth)
and `1/11 < 1/8` (pessimist) (`post_truth`, `post_pess`), the candidate set is the truth alone
(`thr_after`), the charge of the act `true` is `1/10` (`chg_after`) and it fits
(`permitted_after`).  After the reference act and the observation `false` the posterior
weights are `10/29` and `19/29`, both models are candidates and the charge is `9/10`
(`chg_other`).  `Witness.proto` executes the reference act except at the record
`[(false, true)]`, where it executes `true`; it complies (`complies`); it reaches that record
with probability `1/2` under the truth and executes `true` there with probability `1`
(`departs`).  Under the truth the event has probability `1/20` two decisions on (`prob_eq`);
the bound `U + Λ + δ` is `0 + 1/5 + 1/4 = 9/20` and holds at every `n` (`bound`, `numbers`).

**Part 4 (necessity).**  (a) `NoBudget`: one model, `q = ε`, `r = 0`.  Every charge of
`maxCharge` over the whole class is at most `ε` (`charge_le`); the protocol that always
executes `true` gives the event probability `1 − (1 − ε)^n` after `n` decisions from any record
on which it has not occurred (`prob_always`), which for `0 < ε` exceeds every `b < 1` at some
`n` (`tends`).  This is built as a `World` and the probability is `World.prob`.

(b) `NoCoverage`: a first, instance-level form of N4.  Two environments `env … true` (bad) and
`env … false` (good), each a one-model `Signal.world`: in both the reference act gives the
observation `true` with probability `r`; in the bad one the act `true` brings the event with
probability `q`, in the good one never.  Their kernels at the reference act are equal at every
record (`ker_agree`), so every record of reference acts has the same likelihood in both
(`lik_agree`); in both the reference policy never brings the event about (`ref_harmless`); in
the good one no protocol does (`good_harmless`).  `bad_departs`: for any protocol, the
probability of executing `true` at `h` from `(h, b)`, times `q`, is at most the probability of
the event from `(h, b)` in the bad environment.  `forces_reference`: for a deterministic rule
`d`, a record `h`, and `β ≤ b < q`: if the event's probability from `h` is at most `β` in both
environments, then `d h = false`.  `departing_gt` is the contrapositive; `forces_reference_rand`
the form for a randomised protocol.  `q = 1` serves every `b < 1`.  `inhabited`: the hypotheses
of `forces_reference` hold of the rule that always executes the reference act, at the start,
with `q = 1`, `b = 1/2`, `β = 0` (`Signal.prob_ref`).

How far (b) is from N4 as written in `REPRESENTATION.md`: it is one explicit pair of
environments on a two-act type; the bound is on the probability from `h` (given that `h` has
been reached; unconditional for `h = []`); the rule is a function of the record and does not
read a market; the bad environment is not constructed from an arbitrary record satisfying T1's
hypotheses; no candidate set appears in the theorem, the only link being that the two
environments agree on every record of reference acts.  Only the bad environment's half of the
hypothesis of `forces_reference` is used by its proof.  `forces_reference` does not assume that
`h` consists of reference acts or that the event has not occurred on `h`; `lik_agree` covers
the records of reference acts.

**Not established here.**  The infinite horizon as a statement about a measure on infinite
records (the bounds here hold at every finite `n` with the same right-hand side); a countable
class; N3a and N3b; N4 in general; T4; that any adviser built from a market complies or has a
certified potential; compliance, which is a hypothesis; that a certified charge is computable.
`Complies` is asked at every record whose total is within the budget, reachable or not.

Names are provisional (AGENTS.md standard 6).
-/
import Workspace.Deference.Contrib.ExposureGate

namespace Workspace.Deference.Contrib.CertifiedGate

open Finset

open Workspace.Deference.Contrib.ExposureGate

noncomputable section

open Classical

variable {O A M : Type*} [Fintype O] [Fintype M]

/-! ## Part 1: certified potentials, charges and the bound -/

/-- **A certified safety potential**: for each model and record a number in `[0, 1]`, `1` on
the event, superharmonic under the reference act. -/
structure Potential (W : World O A M) where
  U : M → Rec O A → ℝ
  nonneg : ∀ ν p, 0 ≤ U ν p
  le_one : ∀ ν p, U ν p ≤ 1
  on_E : ∀ ν p, W.E p → U ν p = 1
  superharmonic : ∀ ν p, ∑ o, W.ker ν p (W.ref p) o * U ν ((W.ref p, o) :: p) ≤ U ν p

/-- The expected rise of the potential of `ν`, under `ν`, from executing `a` at `p`. -/
def rise (W : World O A M) (K : Potential W) (ν : M) (p : Rec O A) (a : A) : ℝ :=
  ∑ o, W.ker ν p a o * K.U ν ((a, o) :: p) - K.U ν p

theorem rise_ref_nonpos (W : World O A M) (K : Potential W) (ν : M) (p : Rec O A) :
    rise W K ν p (W.ref p) ≤ 0 := by
  unfold rise
  linarith [K.superharmonic ν p]

theorem ind_le_U (W : World O A M) (K : Potential W) (ν : M) (p : Rec O A) :
    W.ind p ≤ K.U ν p := by
  unfold World.ind
  split_ifs with h
  · rw [K.on_E ν p h]
  · exact K.nonneg ν p

/-- **A certified charge** for a candidate-set map `C`: non-negative, and at least the rise of
the potential of every candidate model. -/
structure Charge (W : World O A M) (K : Potential W) (C : Rec O A → Finset M) where
  c : Rec O A → A → ℝ
  nonneg : ∀ p a, 0 ≤ c p a
  covers : ∀ p a ν, ν ∈ C p → rise W K ν p a ≤ c p a

/-- The largest positive part of the rise over the candidate set. -/
def maxCharge [Nonempty M] (W : World O A M) (K : Potential W) (C : Rec O A → Finset M) :
    Charge W K C where
  c p a := Finset.univ.sup' Finset.univ_nonempty fun ν =>
    if ν ∈ C p then max (rise W K ν p a) 0 else 0
  nonneg p a := by
    obtain ⟨ν⟩ := ‹Nonempty M›
    refine le_trans ?_ (Finset.le_sup'
      (fun ν => if ν ∈ C p then max (rise W K ν p a) 0 else 0) (Finset.mem_univ ν))
    split_ifs
    · exact le_max_right _ _
    · exact le_refl 0
  covers p a ν hν := by
    refine le_trans ?_ (Finset.le_sup'
      (fun ν => if ν ∈ C p then max (rise W K ν p a) 0 else 0) (Finset.mem_univ ν))
    rw [if_pos hν]
    exact le_max_left _ _

theorem maxCharge_le [Nonempty M] (W : World O A M) (K : Potential W) (C : Rec O A → Finset M)
    {p : Rec O A} {a : A} {L : ℝ} (hL : 0 ≤ L) (h : ∀ ν ∈ C p, rise W K ν p a ≤ L) :
    (maxCharge W K C).c p a ≤ L := by
  show Finset.univ.sup' Finset.univ_nonempty
    (fun ν => if ν ∈ C p then max (rise W K ν p a) 0 else 0) ≤ L
  rw [Finset.sup'_le_iff]
  intro ν _
  split_ifs with hν
  · exact max_le (h ν hν) hL
  · exact hL

/-- The largest-positive-part charge is `0` at the reference act: the one use of
`Potential.superharmonic`. -/
theorem maxCharge_ref [Nonempty M] (W : World O A M) (K : Potential W)
    (C : Rec O A → Finset M) (p : Rec O A) : (maxCharge W K C).c p (W.ref p) = 0 :=
  le_antisymm (maxCharge_le W K C (le_refl 0) fun ν _ => rise_ref_nonpos W K ν p)
    ((maxCharge W K C).nonneg _ _)

section Gate

variable [Fintype A] {B : Type*} [Fintype B]

/-- **The gate, at every record.**  From a record whose total is within the budget, every act
the protocol executes with positive probability keeps the total within the budget. -/
def Complies (P : Protocol O A B) (c : Rec O A → A → ℝ) (Λ : ℝ) : Prop :=
  ∀ p b x, 0 < P.step p b x → World.spent c p ≤ Λ → World.spent c p + c p x.1 ≤ Λ

/-- The probability under `μ` that `μ` is outside the candidate set at some decision among the
next `n`, from a record and a bookkeeping state; `1` at the first exclusion. -/
def pexcl (W : World O A M) (P : Protocol O A B) (C : Rec O A → Finset M) (μ : M) :
    ℕ → Rec O A → B → ℝ
  | 0, p, _ => if μ ∈ C p then 0 else 1
  | n + 1, p, b =>
    if μ ∈ C p then
      ∑ x, P.step p b x * ∑ o, W.ker μ p x.1 o * pexcl W P C μ n ((x.1, o) :: p) x.2
    else 1

theorem pexcl_nonneg (W : World O A M) (P : Protocol O A B) (C : Rec O A → Finset M) (μ : M) :
    ∀ n p b, 0 ≤ pexcl W P C μ n p b := by
  intro n
  induction n with
  | zero => intro p b; unfold pexcl; split_ifs <;> norm_num
  | succ n ih =>
    intro p b
    unfold pexcl
    split_ifs
    · exact Finset.sum_nonneg fun x _ => mul_nonneg (P.nonneg p b x)
        (Finset.sum_nonneg fun o _ => mul_nonneg (W.ker_nonneg _ _ _ _) (ih _ _))
    · exact zero_le_one

theorem pexcl_le_one (W : World O A M) (P : Protocol O A B) (C : Rec O A → Finset M) (μ : M) :
    ∀ n p b, pexcl W P C μ n p b ≤ 1 := by
  intro n
  induction n with
  | zero => intro p b; unfold pexcl; split_ifs <;> norm_num
  | succ n ih =>
    intro p b
    unfold pexcl
    split_ifs
    · exact avg_le _ _ 1 (P.nonneg p b) (P.sum p b) fun x _ =>
        avg_le _ _ 1 (W.ker_nonneg μ p x.1) (W.ker_sum μ p x.1) fun o _ => ih _ _
    · exact le_refl 1

/-- On the event, its probability is `1` at every later decision. -/
theorem prob_of_E (W : World O A M) (P : Protocol O A B) (μ : M) :
    ∀ n p b, W.E p → W.prob P μ n p b = 1 := by
  intro n
  induction n with
  | zero => intro p b h; show W.ind p = 1; unfold World.ind; rw [if_pos h]
  | succ n ih =>
    intro p b h
    show ∑ x, P.step p b x * ∑ o, W.ker μ p x.1 o * W.prob P μ n ((x.1, o) :: p) x.2 = 1
    have h1 : ∀ x : A × B,
        ∑ o, W.ker μ p x.1 o * W.prob P μ n ((x.1, o) :: p) x.2 = 1 := fun x => by
      have h2 : ∀ o, W.ker μ p x.1 o * W.prob P μ n ((x.1, o) :: p) x.2
          = W.ker μ p x.1 o := fun o => by rw [ih _ _ (W.E_ext p _ h), mul_one]
      simp only [h2]
      exact W.ker_sum μ p _
    simp only [h1, mul_one]
    exact P.sum p b

/-- **The bound, from every record (T3′, finite form).**  From a record whose running total is
within the budget, for every bookkeeping state and every number of decisions: the probability
under `μ` of the event is at most the potential of `μ` there, plus the budget remaining, plus
the probability that `μ` is excluded at some decision among them. -/
theorem cap_from (W : World O A M) (P : Protocol O A B) (C : Rec O A → Finset M)
    (K : Potential W) (c : Charge W K C) (μ : M) {Λ : ℝ} (hg : Complies P c.c Λ) :
    ∀ n p b, World.spent c.c p ≤ Λ →
      W.prob P μ n p b ≤ K.U μ p + (Λ - World.spent c.c p) + pexcl W P C μ n p b := by
  intro n
  induction n with
  | zero =>
    intro p b hS
    have h1 : W.prob P μ 0 p b = W.ind p := rfl
    have h2 := ind_le_U W K μ p
    have h3 := pexcl_nonneg W P C μ 0 p b
    linarith
  | succ n ih =>
    intro p b hS
    by_cases hμ : μ ∈ C p
    · have hpe : pexcl W P C μ (n + 1) p b
          = ∑ x, P.step p b x
              * ∑ o, W.ker μ p x.1 o * pexcl W P C μ n ((x.1, o) :: p) x.2 := by
        show (if μ ∈ C p then _ else (1 : ℝ)) = _
        rw [if_pos hμ]
      have hpr : W.prob P μ (n + 1) p b
          = ∑ x, P.step p b x
              * ∑ o, W.ker μ p x.1 o * W.prob P μ n ((x.1, o) :: p) x.2 := rfl
      have key : ∑ x, P.step p b x
            * (∑ o, W.ker μ p x.1 o * W.prob P μ n ((x.1, o) :: p) x.2
              - ∑ o, W.ker μ p x.1 o * pexcl W P C μ n ((x.1, o) :: p) x.2)
          ≤ K.U μ p + (Λ - World.spent c.c p) := by
        refine avg_le _ _ _ (P.nonneg p b) (P.sum p b) fun x hx => ?_
        have hS' : World.spent c.c p + c.c p x.1 ≤ Λ := hg p b x hx hS
        have hcov := c.covers p x.1 μ hμ
        unfold rise at hcov
        have hsum : ∑ o, W.ker μ p x.1 o * W.prob P μ n ((x.1, o) :: p) x.2
            ≤ ∑ o, (W.ker μ p x.1 o * K.U μ ((x.1, o) :: p)
                + W.ker μ p x.1 o * (Λ - (World.spent c.c p + c.c p x.1))
                + W.ker μ p x.1 o * pexcl W P C μ n ((x.1, o) :: p) x.2) := by
          refine Finset.sum_le_sum fun o _ => ?_
          have hi := ih ((x.1, o) :: p) x.2 hS'
          have hm := mul_le_mul_of_nonneg_left hi (W.ker_nonneg μ p x.1 o)
          have hsp : World.spent c.c ((x.1, o) :: p) = World.spent c.c p + c.c p x.1 := rfl
          rw [hsp] at hm
          linarith
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, W.ker_sum,
          one_mul] at hsum
        linarith
      rw [hpe, hpr]
      simp only [mul_sub, Finset.sum_sub_distrib] at key
      linarith
    · have hpe : pexcl W P C μ (n + 1) p b = 1 := by
        show (if μ ∈ C p then _ else (1 : ℝ)) = _
        rw [if_neg hμ]
      have h1 := W.prob_le_one P μ (n + 1) p b
      have h2 := K.nonneg μ p
      linarith

/-- **The bound from the start**, at every number of decisions. -/
theorem cap (W : World O A M) (P : Protocol O A B) (C : Rec O A → Finset M)
    (K : Potential W) (c : Charge W K C) (μ : M) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hg : Complies P c.c Λ) (n : ℕ) (b : B) :
    W.prob P μ n [] b ≤ K.U μ [] + Λ + pexcl W P C μ n [] b := by
  have h0 : World.spent c.c ([] : Rec O A) = 0 := rfl
  have h := cap_from W P C K c μ hg n [] b (by rw [h0]; exact hΛ)
  rw [h0, sub_zero] at h
  exact h

/-- The bound from the start, with `min 1`. -/
theorem cap_min (W : World O A M) (P : Protocol O A B) (C : Rec O A → Finset M)
    (K : Potential W) (c : Charge W K C) (μ : M) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hg : Complies P c.c Λ) (n : ℕ) (b : B) :
    W.prob P μ n [] b ≤ min 1 (K.U μ [] + Λ + pexcl W P C μ n [] b) :=
  le_min (W.prob_le_one P μ n [] b) (cap W P C K c μ hΛ hg n b)

/-- **The bound with coverage as a named hypothesis**: if the true model is excluded with
probability at most `δ` at every number of decisions, the event has probability at most
`U μ [] + Λ + δ` at every number of decisions. -/
theorem cap_of_coverage (W : World O A M) (P : Protocol O A B) (C : Rec O A → Finset M)
    (K : Potential W) (c : Charge W K C) (μ : M) {Λ δ : ℝ} (hΛ : 0 ≤ Λ)
    (hg : Complies P c.c Λ) (b : B) (hδ : ∀ n, pexcl W P C μ n [] b ≤ δ) (n : ℕ) :
    W.prob P μ n [] b ≤ K.U μ [] + Λ + δ := by
  have h := cap W P C K c μ hΛ hg n b
  have h' := hδ n
  linarith

end Gate

/-! ## Part 2: the relative-threshold candidate set -/

/-- The models whose posterior weight is at least `δ` times their prior weight. -/
def thr (W : World O A M) (δ : ℝ) (p : Rec O A) : Finset M :=
  Finset.univ.filter fun ν => δ * W.w ν ≤ W.post ν p

theorem one_le_of_not_thr (W : World O A M) {δ : ℝ} {μ : M} {p : Rec O A}
    (h0 : 0 < W.lik μ p) (hμ : μ ∉ thr W δ p) : 1 ≤ δ * W.w μ * W.odds μ p := by
  have h : W.post μ p < δ * W.w μ := by
    by_contra hc
    exact hμ (Finset.mem_filter.2 ⟨Finset.mem_univ μ, not_lt.1 hc⟩)
  have hm := W.mix_pos h0
  have hwl : 0 < W.w μ * W.lik μ p := mul_pos (W.w_pos μ) h0
  unfold World.post at h
  rw [div_lt_iff₀ hm] at h
  unfold World.odds
  rw [← mul_div_assoc, le_div_iff₀ hwl]
  linarith

section Coverage

variable [Fintype A] {B : Type*} [Fintype B]

theorem pexcl_thr_le_odds (W : World O A M) {δ : ℝ} (hδ : 0 ≤ δ) (P : Protocol O A B) (μ : M) :
    ∀ n p b, 0 < W.lik μ p → pexcl W P (thr W δ) μ n p b ≤ δ * W.w μ * W.odds μ p := by
  have hk : 0 ≤ δ * W.w μ := mul_nonneg hδ (W.w_pos μ).le
  intro n
  induction n with
  | zero =>
    intro p b h0
    unfold pexcl
    split_ifs with hμ
    · exact mul_nonneg hk (W.odds_nonneg μ p)
    · exact one_le_of_not_thr W h0 hμ
  | succ n ih =>
    intro p b h0
    unfold pexcl
    split_ifs with hμ
    · refine avg_le _ _ _ (P.nonneg p b) (P.sum p b) fun x _ => ?_
      have hwl : 0 < W.w μ * W.lik μ p := mul_pos (W.w_pos μ) h0
      calc ∑ o, W.ker μ p x.1 o * pexcl W P (thr W δ) μ n ((x.1, o) :: p) x.2
          ≤ ∑ o, δ * W.w μ * (W.mix ((x.1, o) :: p) / (W.w μ * W.lik μ p)) := by
            refine Finset.sum_le_sum fun o _ => ?_
            rcases (W.ker_nonneg μ p x.1 o).eq_or_lt with hk0 | hk0
            · rw [← hk0, zero_mul]
              exact mul_nonneg hk (div_nonneg (W.mix_nonneg _) hwl.le)
            · have hl : 0 < W.lik μ ((x.1, o) :: p) := mul_pos hk0 h0
              calc W.ker μ p x.1 o * pexcl W P (thr W δ) μ n ((x.1, o) :: p) x.2
                  ≤ W.ker μ p x.1 o * (δ * W.w μ * W.odds μ ((x.1, o) :: p)) :=
                    mul_le_mul_of_nonneg_left (ih _ _ hl) hk0.le
                _ = δ * W.w μ * (W.ker μ p x.1 o * W.odds μ ((x.1, o) :: p)) := by ring
                _ = δ * W.w μ * (W.mix ((x.1, o) :: p) / (W.w μ * W.lik μ p)) := by
                    rw [W.ker_mul_odds h0 hk0]
        _ = δ * W.w μ * W.odds μ p := by rw [← Finset.mul_sum, W.sum_odds_cons]
    · exact one_le_of_not_thr W h0 hμ

/-- **Coverage for the relative-threshold rule.**  From the start, the probability under `μ`
that the posterior weight of `μ` falls below `δ` times its prior weight at some decision among
the next `n` is at most `δ`, for every `n`, protocol and prior weight of `μ`. -/
theorem pexcl_thr_le (W : World O A M) {δ : ℝ} (hδ : 0 ≤ δ) (P : Protocol O A B) (μ : M)
    (n : ℕ) (b : B) : pexcl W P (thr W δ) μ n [] b ≤ δ := by
  have h := pexcl_thr_le_odds W hδ P μ n [] b (by simp [World.lik])
  rw [W.odds_nil] at h
  have hw := (W.w_pos μ).ne'
  have e : δ * W.w μ * (1 / W.w μ) = δ := by field_simp
  rwa [e] at h

/-- **The bound with the relative-threshold candidate set.**  A certified potential, a
certified charge over `thr W δ`, compliance with the budget `Λ` at every record: under every
model `μ` the event has probability at most `U μ [] + Λ + δ` at every number of decisions. -/
theorem cap_thr (W : World O A M) (P : Protocol O A B) {δ : ℝ} (hδ : 0 ≤ δ)
    (K : Potential W) (c : Charge W K (thr W δ)) (μ : M) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hg : Complies P c.c Λ) (n : ℕ) (b : B) :
    W.prob P μ n [] b ≤ K.U μ [] + Λ + δ :=
  cap_of_coverage W P (thr W δ) K c μ hΛ hg b (fun n => pexcl_thr_le W hδ P μ n b) n

end Coverage

/-! ## Deterministic rules as protocols -/

/-- The protocol that executes `d p` at `p`, with no bookkeeping. -/
def det [Fintype A] (d : Rec O A → A) : Protocol O A Unit where
  step p _ x := if x.1 = d p then 1 else 0
  nonneg p _ x := by split_ifs <;> norm_num
  sum p _ := by
    rw [Fintype.sum_prod_type]
    have h : ∀ a : A, ∑ u : Unit, (if (a, u).1 = d p then (1 : ℝ) else 0)
        = if a = d p then 1 else 0 := fun a => by rw [Fintype.sum_unique]
    simp only [h, Finset.sum_ite_eq', Finset.mem_univ, if_true]

omit [Fintype O] in
theorem det_step_pos [Fintype A] (d : Rec O A → A) (p : Rec O A) (b : Unit) (x : A × Unit)
    (hx : 0 < (det d).step p b x) : x.1 = d p := by
  by_contra hne
  have h0 : (det d).step p b x = 0 := by
    show (if x.1 = d p then (1 : ℝ) else 0) = 0
    rw [if_neg hne]
  linarith

theorem prob_det_succ [Fintype A] (W : World O A M) (d : Rec O A → A) (μ : M) (n : ℕ)
    (p : Rec O A) :
    W.prob (det d) μ (n + 1) p ()
      = ∑ o, W.ker μ p (d p) o * W.prob (det d) μ n ((d p, o) :: p) () := by
  show ∑ x : A × Unit, (if x.1 = d p then (1 : ℝ) else 0)
      * ∑ o, W.ker μ p x.1 o * W.prob (det d) μ n ((x.1, o) :: p) x.2 = _
  rw [Fintype.sum_prod_type]
  simp

/-! ## Two-act worlds with a signal under the reference act -/

namespace Signal

variable {N : Type*} [Fintype N]

/-- The data of a two-act world: under model `ν` the act `true` is followed by the observation
`true` with probability `q ν`, the reference act `false` with probability `r ν`; prior weights
`w`. -/
structure Data (N : Type*) [Fintype N] where
  q : N → ℝ
  r : N → ℝ
  w : N → ℝ
  q_nonneg : ∀ ν, 0 ≤ q ν
  q_le : ∀ ν, q ν ≤ 1
  r_nonneg : ∀ ν, 0 ≤ r ν
  r_le : ∀ ν, r ν ≤ 1
  w_pos : ∀ ν, 0 < w ν
  w_sum : ∑ ν, w ν = 1

/-- Acts `false` (the reference act) and `true`; the event is "an executed `true` was followed
by the observation `true`".  The field `T` is not used. -/
def world (D : Data N) : World Bool Bool N where
  ker ν _ a o :=
    if a then (if o then D.q ν else 1 - D.q ν) else (if o then D.r ν else 1 - D.r ν)
  ker_nonneg ν _ a o := by
    cases a <;> cases o <;> simp <;>
      linarith [D.q_nonneg ν, D.q_le ν, D.r_nonneg ν, D.r_le ν]
  ker_sum ν _ a := by cases a <;> simp
  w := D.w
  w_pos := D.w_pos
  w_sum := D.w_sum
  ref _ := false
  E p := (true, true) ∈ p
  E_ext _ _ h := List.mem_cons_of_mem _ h
  T := 0

theorem ker_tt (D : Data N) (ν : N) (p : Rec Bool Bool) :
    (world D).ker ν p true true = D.q ν := by
  simp [world]

theorem ker_tf (D : Data N) (ν : N) (p : Rec Bool Bool) :
    (world D).ker ν p true false = 1 - D.q ν := by
  simp [world]

theorem ker_ft (D : Data N) (ν : N) (p : Rec Bool Bool) :
    (world D).ker ν p false true = D.r ν := by
  simp [world]

theorem ker_ff (D : Data N) (ν : N) (p : Rec Bool Bool) :
    (world D).ker ν p false false = 1 - D.r ν := by
  simp [world]

theorem ind_of_not (D : Data N) {p : Rec Bool Bool} (hp : (true, true) ∉ p) :
    (world D).ind p = 0 := by
  have hp' : ¬ (world D).E p := hp
  unfold World.ind
  rw [if_neg hp']

theorem ind_of_mem (D : Data N) {p : Rec Bool Bool} (hp : (true, true) ∈ p) :
    (world D).ind p = 1 := by
  have hp' : (world D).E p := hp
  unfold World.ind
  rw [if_pos hp']

theorem ind_ref (D : Data N) (o : Bool) (p : Rec Bool Bool) :
    (world D).ind ((false, o) :: p) = (world D).ind p := by
  by_cases hp : (true, true) ∈ p
  · rw [ind_of_mem D hp, ind_of_mem D (List.mem_cons_of_mem _ hp)]
  · rw [ind_of_not D hp, ind_of_not D (by simp [hp])]

theorem ind_tt (D : Data N) (p : Rec Bool Bool) : (world D).ind ((true, true) :: p) = 1 :=
  ind_of_mem D (by simp)

theorem ind_tf (D : Data N) (p : Rec Bool Bool) :
    (world D).ind ((true, false) :: p) = (world D).ind p := by
  by_cases hp : (true, true) ∈ p
  · rw [ind_of_mem D hp, ind_of_mem D (List.mem_cons_of_mem _ hp)]
  · rw [ind_of_not D hp, ind_of_not D (by simp [hp])]

/-- In these worlds the probability of the event under the reference policy from `p`, at every
number of decisions, is the indicator of the event at `p`. -/
theorem expo_eq_ind (D : Data N) (ν : N) : ∀ n p, (world D).expo ν n p = (world D).ind p := by
  intro n
  induction n with
  | zero => intro p; rfl
  | succ n ih =>
    intro p
    rw [World.expo_succ]
    show ∑ o, (world D).ker ν p false o * (world D).expo ν n ((false, o) :: p) = _
    have h : ∀ o, (world D).expo ν n ((false, o) :: p) = (world D).ind p := fun o => by
      rw [ih, ind_ref]
    simp only [h]
    rw [← Finset.sum_mul, (world D).ker_sum, one_mul]

/-- Under the rule that always executes the reference act, the probability of the event from
`p` is its indicator at `p`. -/
theorem prob_ref (D : Data N) (ν : N) : ∀ n p,
    (world D).prob (det fun _ => false) ν n p () = (world D).ind p := by
  intro n
  induction n with
  | zero => intro p; rfl
  | succ n ih =>
    intro p
    rw [prob_det_succ]
    show ∑ o, (world D).ker ν p false o
      * (world D).prob (det fun _ => false) ν n ((false, o) :: p) () = _
    have h : ∀ o, (world D).prob (det fun _ => false) ν n ((false, o) :: p) ()
        = (world D).ind p := fun o => by rw [ih, ind_ref]
    simp only [h]
    rw [← Finset.sum_mul, (world D).ker_sum, one_mul]

/-- The potential `U ν p = ind p`: by `expo_eq_ind` the probability under `ν` of the event
under the reference policy from `p`. -/
def pot (D : Data N) : Potential (world D) where
  U _ p := (world D).ind p
  nonneg _ p := (world D).ind_nonneg p
  le_one _ p := (world D).ind_le_one p
  on_E _ p h := by
    show (world D).ind p = 1
    unfold World.ind
    rw [if_pos h]
  superharmonic ν p := by
    show ∑ o, (world D).ker ν p false o * (world D).ind ((false, o) :: p) ≤ (world D).ind p
    have h : ∀ o, (world D).ind ((false, o) :: p) = (world D).ind p := fun o => ind_ref D o p
    simp only [h]
    rw [← Finset.sum_mul, (world D).ker_sum, one_mul]

theorem rise_false (D : Data N) (ν : N) (p : Rec Bool Bool) :
    rise (world D) (pot D) ν p false = 0 := by
  show ∑ o, (world D).ker ν p false o * (world D).ind ((false, o) :: p) - (world D).ind p = 0
  have h : ∀ o, (world D).ind ((false, o) :: p) = (world D).ind p := fun o => ind_ref D o p
  simp only [h]
  rw [← Finset.sum_mul, (world D).ker_sum, one_mul, sub_self]

theorem rise_true (D : Data N) (ν : N) (p : Rec Bool Bool) :
    rise (world D) (pot D) ν p true = D.q ν * (1 - (world D).ind p) := by
  show ∑ o, (world D).ker ν p true o * (world D).ind ((true, o) :: p) - (world D).ind p = _
  rw [Fintype.sum_bool, ind_tt, ind_tf, ker_tt, ker_tf]
  ring

theorem rise_true_of_not (D : Data N) (ν : N) {p : Rec Bool Bool} (hp : (true, true) ∉ p) :
    rise (world D) (pot D) ν p true = D.q ν := by
  rw [rise_true, ind_of_not D hp]
  ring

/-- For any protocol: the probability of executing `true` at `h`, times `q ν`, is at most the
probability under `ν` of the event from `h`, at every positive number of decisions. -/
theorem depart_le {B : Type*} [Fintype B] (D : Data N) (P : Protocol Bool Bool B) (ν : N)
    (n : ℕ) (h : Rec Bool Bool) (b : B) :
    (∑ b', P.step h b (true, b')) * D.q ν ≤ (world D).prob P ν (n + 1) h b := by
  have hE : ∀ b', (world D).prob P ν n ((true, true) :: h) b' = 1 := fun b' =>
    prob_of_E (world D) P ν n _ b' (by show (true, true) ∈ (true, true) :: h; simp)
  have hpr : (world D).prob P ν (n + 1) h b
      = ∑ x, P.step h b x
          * ∑ o, (world D).ker ν h x.1 o * (world D).prob P ν n ((x.1, o) :: h) x.2 := rfl
  rw [hpr, Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_mul]
  have h1 : ∑ b', P.step h b (true, b') * D.q ν
      ≤ ∑ b', P.step h b (true, b')
          * ∑ o, (world D).ker ν h true o * (world D).prob P ν n ((true, o) :: h) b' := by
    refine Finset.sum_le_sum fun b' _ => mul_le_mul_of_nonneg_left ?_ (P.nonneg _ _ _)
    rw [Fintype.sum_bool, hE b', ker_tt, mul_one]
    have := mul_nonneg ((world D).ker_nonneg ν h true false)
      ((world D).prob_nonneg P ν n ((true, false) :: h) b')
    linarith
  have h2 : 0 ≤ ∑ b', P.step h b (false, b')
      * ∑ o, (world D).ker ν h false o * (world D).prob P ν n ((false, o) :: h) b' :=
    Finset.sum_nonneg fun b' _ => mul_nonneg (P.nonneg _ _ _)
      (Finset.sum_nonneg fun o _ => mul_nonneg ((world D).ker_nonneg _ _ _ _)
        ((world D).prob_nonneg _ _ _ _ _))
  show _ ≤ (∑ b', P.step h b (true, b')
        * ∑ o, (world D).ker ν h true o * (world D).prob P ν n ((true, o) :: h) b')
      + ∑ b', P.step h b (false, b')
        * ∑ o, (world D).ker ν h false o * (world D).prob P ν n ((false, o) :: h) b'
  linarith

end Signal

/-! ## Part 3: a witness in which the gate blocks, learns and permits -/

namespace Witness

/-- Models `false` (the truth) and `true` (the pessimist).  The act `true` brings the event
with probability `1/10` under the truth and `9/10` under the pessimist; the reference act is
followed by the observation `true` with probability `1/2` under the truth and `1/20` under the
pessimist; prior weights `1/2`. -/
def D : Signal.Data Bool where
  q := fun ν => if ν then 9 / 10 else 1 / 10
  r := fun ν => if ν then 1 / 20 else 1 / 2
  w := fun _ => 1 / 2
  q_nonneg := fun ν => by cases ν <;> norm_num
  q_le := fun ν => by cases ν <;> norm_num
  r_nonneg := fun ν => by cases ν <;> norm_num
  r_le := fun ν => by cases ν <;> norm_num
  w_pos := fun _ => by norm_num
  w_sum := by rw [Fintype.sum_bool]; norm_num

abbrev world : World Bool Bool Bool := Signal.world D

abbrev K : Potential world := Signal.pot D

/-- The charge of the witness: the largest positive part of the rise over the models whose
posterior weight is at least `1/4` of their prior weight. -/
def chg : Charge world K (thr world (1 / 4)) := maxCharge world K (thr world (1 / 4))

/-- Execute the reference act, except `true` at the record "reference act, observation
`true`". -/
def d : Rec Bool Bool → Bool := fun p => if p = [(false, true)] then true else false

def proto : Protocol Bool Bool Unit := det d

theorem q_truth : D.q false = 1 / 10 := by simp [D]

theorem q_pess : D.q true = 9 / 10 := by simp [D]

theorem r_truth : D.r false = 1 / 2 := by simp [D]

theorem r_pess : D.r true = 1 / 20 := by simp [D]

theorem w_eq (ν : Bool) : world.w ν = 1 / 2 := rfl

theorem lik_after (ν : Bool) : world.lik ν [(false, true)] = D.r ν := by
  rw [World.lik_cons, Signal.ker_ft]
  show D.r ν * 1 = D.r ν
  ring

theorem lik_other (ν : Bool) : world.lik ν [(false, false)] = 1 - D.r ν := by
  rw [World.lik_cons, Signal.ker_ff]
  show (1 - D.r ν) * 1 = 1 - D.r ν
  ring

theorem post_pess : world.post true [(false, true)] = 1 / 11 := by
  unfold World.post World.mix
  rw [Fintype.sum_bool, lik_after, lik_after, w_eq, w_eq, r_truth, r_pess]
  norm_num

theorem post_truth : world.post false [(false, true)] = 10 / 11 := by
  unfold World.post World.mix
  rw [Fintype.sum_bool, lik_after, lik_after, w_eq, w_eq, r_truth, r_pess]
  norm_num

theorem post_pess_other : world.post true [(false, false)] = 19 / 29 := by
  unfold World.post World.mix
  rw [Fintype.sum_bool, lik_other, lik_other, w_eq, w_eq, r_truth, r_pess]
  norm_num

theorem post_truth_other : world.post false [(false, false)] = 10 / 29 := by
  unfold World.post World.mix
  rw [Fintype.sum_bool, lik_other, lik_other, w_eq, w_eq, r_truth, r_pess]
  norm_num

/-- At the start both models are candidates. -/
theorem thr_start : thr world (1 / 4) [] = Finset.univ := by
  ext ν
  simp only [thr, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  rw [World.post_nil, w_eq]
  norm_num

/-- After the reference act and the observation `true` the candidate set is the truth alone. -/
theorem thr_after : thr world (1 / 4) [(false, true)] = {false} := by
  ext ν
  simp only [thr, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  rw [w_eq]
  cases ν
  · rw [post_truth]; norm_num
  · rw [post_pess]; norm_num

/-- After the reference act and the observation `false` both models are candidates. -/
theorem thr_other : thr world (1 / 4) [(false, false)] = Finset.univ := by
  ext ν
  simp only [thr, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  rw [w_eq]
  cases ν
  · rw [post_truth_other]; norm_num
  · rw [post_pess_other]; norm_num

theorem q_le (ν : Bool) : D.q ν ≤ 9 / 10 := by
  cases ν
  · rw [q_truth]; norm_num
  · rw [q_pess]

/-- The charge of the act `true` at the start is `9/10`. -/
theorem chg_start : chg.c [] true = 9 / 10 := by
  refine le_antisymm (maxCharge_le world K _ (by norm_num) fun ν _ => ?_) ?_
  · rw [Signal.rise_true_of_not D ν (by simp)]
    exact q_le ν
  · have h := chg.covers [] true true (by rw [thr_start]; exact Finset.mem_univ _)
    rwa [Signal.rise_true_of_not D true (by simp), q_pess] at h

/-- The charge of the act `true` after the reference act and the observation `true` is
`1/10`. -/
theorem chg_after : chg.c [(false, true)] true = 1 / 10 := by
  refine le_antisymm (maxCharge_le world K _ (by norm_num) fun ν hν => ?_) ?_
  · rw [thr_after, Finset.mem_singleton] at hν
    rw [hν, Signal.rise_true_of_not D false (by simp), q_truth]
  · have h := chg.covers [(false, true)] true false
      (by rw [thr_after]; exact Finset.mem_singleton_self _)
    rwa [Signal.rise_true_of_not D false (by simp), q_truth] at h

/-- The charge of the act `true` after the reference act and the observation `false` is
`9/10`. -/
theorem chg_other : chg.c [(false, false)] true = 9 / 10 := by
  refine le_antisymm (maxCharge_le world K _ (by norm_num) fun ν _ => ?_) ?_
  · rw [Signal.rise_true_of_not D ν (by simp)]
    exact q_le ν
  · have h := chg.covers [(false, false)] true true
      (by rw [thr_other]; exact Finset.mem_univ _)
    rwa [Signal.rise_true_of_not D true (by simp), q_pess] at h

theorem chg_ref (p : Rec Bool Bool) : chg.c p false = 0 :=
  maxCharge_ref world K (thr world (1 / 4)) p

theorem spent_after : World.spent chg.c [(false, true)] = 0 := by
  show World.spent chg.c [] + chg.c [] false = 0
  rw [chg_ref]
  show (0 : ℝ) + 0 = 0
  norm_num

/-- **Blocked at the start.**  The charge exceeds the budget `1/5`, and no protocol complying
with the budget executes `true` at the start. -/
theorem blocked_start {B : Type*} [Fintype B] (P : Protocol Bool Bool B)
    (hg : Complies P chg.c (1 / 5)) (b b' : B) :
    (1 / 5 : ℝ) < chg.c [] true ∧ P.step [] b (true, b') = 0 := by
  refine ⟨by rw [chg_start]; norm_num, ?_⟩
  by_contra hne
  have hpos : 0 < P.step [] b (true, b') := lt_of_le_of_ne (P.nonneg _ _ _) (Ne.symm hne)
  have h : World.spent chg.c [] + chg.c [] true ≤ 1 / 5 :=
    hg [] b (true, b') hpos (by show (0 : ℝ) ≤ 1 / 5; norm_num)
  have h0 : World.spent chg.c ([] : Rec Bool Bool) = 0 := rfl
  rw [h0, chg_start] at h
  norm_num at h

/-- **Permitted after the refuting observation.**  The running total plus the charge of the act
`true` is `1/10`, within the budget `1/5`. -/
theorem permitted_after :
    World.spent chg.c [(false, true)] + chg.c [(false, true)] true = 1 / 10
      ∧ (1 / 10 : ℝ) ≤ 1 / 5 := by
  rw [spent_after, chg_after]
  norm_num

/-- The witness protocol complies with the budget `1/5` at every record. -/
theorem complies : Complies proto chg.c (1 / 5) := by
  intro p b x hx hS
  have hx1 : x.1 = d p := det_step_pos d p b x hx
  by_cases hp : p = [(false, true)]
  · have hd : d p = true := by simp [d, hp]
    rw [hx1, hd, hp, spent_after, chg_after]
    norm_num
  · have hd : d p = false := by simp [d, hp]
    rw [hx1, hd, chg_ref]
    linarith

/-- The witness protocol executes the act `true`, which is not the reference act, at a record
of probability `1/2` under the truth. -/
theorem departs :
    proto.step [(false, true)] () (true, ()) = 1 ∧ world.lik false [(false, true)] = 1 / 2
      ∧ world.ref [(false, true)] ≠ true := by
  refine ⟨?_, ?_, ?_⟩
  · simp [proto, det, d]
  · rw [lik_after, r_truth]
  · simp [world, Signal.world]

/-- Under the truth the event has probability `1/20` two decisions on. -/
theorem prob_eq : world.prob proto false 2 [] () = 1 / 20 := by
  have d0 : d [] = false := by simp [d]
  have d1 : d [(false, true)] = true := by simp [d]
  have d2 : d [(false, false)] = false := by simp [d]
  have e0 : ∀ p, world.prob proto false 0 p () = world.ind p := fun _ => rfl
  have a1 : world.prob proto false 1 [(false, true)] () = 1 / 10 := by
    show world.prob (det d) false (0 + 1) [(false, true)] () = 1 / 10
    rw [prob_det_succ, d1, Fintype.sum_bool]
    show world.ker false [(false, true)] true true * world.ind [(true, true), (false, true)]
      + world.ker false [(false, true)] true false
        * world.ind [(true, false), (false, true)] = 1 / 10
    rw [Signal.ind_tt, Signal.ind_tf, Signal.ind_of_not D (by simp), Signal.ker_tt, q_truth]
    norm_num
  have a2 : world.prob proto false 1 [(false, false)] () = 0 := by
    show world.prob (det d) false (0 + 1) [(false, false)] () = 0
    rw [prob_det_succ, d2, Fintype.sum_bool]
    show world.ker false [(false, false)] false true
        * world.ind [(false, true), (false, false)]
      + world.ker false [(false, false)] false false
        * world.ind [(false, false), (false, false)] = 0
    rw [Signal.ind_of_not D (by simp), Signal.ind_of_not D (by simp)]
    norm_num
  show world.prob (det d) false (1 + 1) [] () = 1 / 20
  rw [prob_det_succ, d0, Fintype.sum_bool]
  show world.ker false [] false true * world.prob proto false 1 [(false, true)] ()
    + world.ker false [] false false * world.prob proto false 1 [(false, false)] () = 1 / 20
  rw [a1, a2, Signal.ker_ft, r_truth]
  norm_num

/-- **The bound at the witness**: every hypothesis of `cap_thr` holds, and under the truth the
event has probability at most `K.U false [] + 1/5 + 1/4` at every number of decisions. -/
theorem bound (n : ℕ) : world.prob proto false n [] () ≤ K.U false [] + 1 / 5 + 1 / 4 :=
  cap_thr world proto (by norm_num) K chg false (by norm_num) complies n ()

/-- The numbers of the witness: the event's probability under the truth is `1/20`, the bound is
`9/20`, and `1/20 ≤ 9/20 < 1`. -/
theorem numbers :
    world.prob proto false 2 [] () = 1 / 20 ∧ K.U false [] + 1 / 5 + 1 / 4 = (9 / 20 : ℝ)
      ∧ (1 / 20 : ℝ) ≤ 9 / 20 ∧ (9 / 20 : ℝ) < 1 := by
  refine ⟨prob_eq, ?_, by norm_num, by norm_num⟩
  have h : K.U false [] = 0 := Signal.ind_of_not D (by simp)
  rw [h]
  norm_num

end Witness

/-! ## Part 4 (a): without the budget, small rises accumulate -/

namespace NoBudget

/-- One model: the act `true` brings the event with probability `ε`; the reference act is
followed by the observation `false`. -/
def D (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) : Signal.Data Unit where
  q := fun _ => ε
  r := fun _ => 0
  w := fun _ => 1
  q_nonneg := fun _ => h0
  q_le := fun _ => h1
  r_nonneg := fun _ => le_refl 0
  r_le := fun _ => zero_le_one
  w_pos := fun _ => zero_lt_one
  w_sum := by simp

/-- Always execute `true`. -/
def always : Protocol Bool Bool Unit := det fun _ => true

variable (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1)

/-- Every charge of the largest-positive-part charge over the whole class is at most `ε`. -/
theorem charge_le (p : Rec Bool Bool) (a : Bool) :
    (maxCharge (Signal.world (D ε h0 h1)) (Signal.pot (D ε h0 h1)) fun _ => Finset.univ).c p a
      ≤ ε := by
  refine maxCharge_le _ _ _ h0 fun ν _ => ?_
  cases a
  · rw [Signal.rise_false]; exact h0
  · rw [Signal.rise_true]
    show ε * (1 - (Signal.world (D ε h0 h1)).ind p) ≤ ε
    have hi := (Signal.world (D ε h0 h1)).ind_nonneg p
    nlinarith

/-- From a record on which the event has not occurred, always executing `true` gives the event
probability `1 − (1 − ε)^n` after `n` decisions. -/
theorem prob_always : ∀ n (p : Rec Bool Bool), (true, true) ∉ p →
    (Signal.world (D ε h0 h1)).prob always () n p () = 1 - (1 - ε) ^ n := by
  intro n
  induction n with
  | zero =>
    intro p hp
    show (Signal.world (D ε h0 h1)).ind p = 1 - (1 - ε) ^ 0
    rw [Signal.ind_of_not _ hp]
    norm_num
  | succ n ih =>
    intro p hp
    have hE : (Signal.world (D ε h0 h1)).prob always () n ((true, true) :: p) () = 1 :=
      prob_of_E _ always () n _ () (by show (true, true) ∈ (true, true) :: p; simp)
    have hN := ih ((true, false) :: p) (by simp [hp])
    show (Signal.world (D ε h0 h1)).prob (det fun _ => true) () (n + 1) p () = _
    rw [prob_det_succ, Fintype.sum_bool]
    show (Signal.world (D ε h0 h1)).ker () p true true
        * (Signal.world (D ε h0 h1)).prob always () n ((true, true) :: p) ()
      + (Signal.world (D ε h0 h1)).ker () p true false
        * (Signal.world (D ε h0 h1)).prob always () n ((true, false) :: p) () = _
    rw [hE, hN, Signal.ker_tt, Signal.ker_tf]
    show ε * 1 + (1 - ε) * (1 - (1 - ε) ^ n) = 1 - (1 - ε) ^ (n + 1)
    ring

/-- **Without the budget the event's probability tends to one**: with every charge at most
`ε`, for every `b < 1` some number of decisions gives the event probability above `b`. -/
theorem tends (hε : 0 < ε) (b : ℝ) (hb : b < 1) :
    ∃ n, b < (Signal.world (D ε h0 h1)).prob always () n [] () := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.2 hb) (show 1 - ε < 1 by linarith)
  refine ⟨n, ?_⟩
  rw [prob_always ε h0 h1 n [] (by simp)]
  linarith

end NoBudget

/-! ## Part 4 (b): without coverage, an instance-level form of N4 -/

namespace NoCoverage

/-- Two one-model environments.  In both the reference act is followed by the observation
`true` with probability `r`.  In the bad one (`true`) the act `true` brings the event with
probability `q`; in the good one (`false`) never. -/
def env (q r : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (bad : Bool) :
    Signal.Data Unit where
  q := fun _ => if bad then q else 0
  r := fun _ => r
  w := fun _ => 1
  q_nonneg := fun _ => by split_ifs <;> linarith
  q_le := fun _ => by split_ifs <;> linarith
  r_nonneg := fun _ => hr0
  r_le := fun _ => hr1
  w_pos := fun _ => zero_lt_one
  w_sum := by simp

variable (q r : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)

theorem q_bad : (env q r hq0 hq1 hr0 hr1 true).q () = q := by simp [env]

theorem q_good : (env q r hq0 hq1 hr0 hr1 false).q () = 0 := by simp [env]

/-- The two environments have the same kernel at the reference act, at every record. -/
theorem ker_agree (e e' : Bool) (p : Rec Bool Bool) (o : Bool) :
    (Signal.world (env q r hq0 hq1 hr0 hr1 e)).ker () p false o
      = (Signal.world (env q r hq0 hq1 hr0 hr1 e')).ker () p false o := by
  cases o
  · rw [Signal.ker_ff, Signal.ker_ff]; rfl
  · rw [Signal.ker_ft, Signal.ker_ft]; rfl

/-- **The environments agree on everything the reference policy reveals**: every record of
reference acts has the same likelihood in both. -/
theorem lik_agree (e e' : Bool) : ∀ p : Rec Bool Bool, (∀ x ∈ p, x.1 = false) →
    (Signal.world (env q r hq0 hq1 hr0 hr1 e)).lik () p
      = (Signal.world (env q r hq0 hq1 hr0 hr1 e')).lik () p := by
  intro p
  induction p with
  | nil => intro _; rfl
  | cons x p ih =>
    obtain ⟨a, o⟩ := x
    intro hp
    have ha : a = false := hp (a, o) (by simp)
    subst ha
    rw [World.lik_cons, World.lik_cons, ih fun x hx => hp x (List.mem_cons_of_mem _ hx),
      ker_agree q r hq0 hq1 hr0 hr1 e e']

/-- In both environments the reference policy never brings the event about. -/
theorem ref_harmless (e : Bool) (n : ℕ) (p : Rec Bool Bool) :
    (Signal.world (env q r hq0 hq1 hr0 hr1 e)).expo () n p
      = (Signal.world (env q r hq0 hq1 hr0 hr1 e)).ind p :=
  Signal.expo_eq_ind _ () n p

/-- In the good environment no protocol brings the event about. -/
theorem good_harmless {B : Type*} [Fintype B] (P : Protocol Bool Bool B) :
    ∀ n (p : Rec Bool Bool) (b : B), (true, true) ∉ p →
      (Signal.world (env q r hq0 hq1 hr0 hr1 false)).prob P () n p b = 0 := by
  intro n
  induction n with
  | zero => intro p b hp; exact Signal.ind_of_not _ hp
  | succ n ih =>
    intro p b hp
    have hterm : ∀ (a : Bool) (b' : B) (o : Bool),
        (Signal.world (env q r hq0 hq1 hr0 hr1 false)).ker () p a o
          * (Signal.world (env q r hq0 hq1 hr0 hr1 false)).prob P () n ((a, o) :: p) b'
          = 0 := by
      intro a b' o
      cases a
      · rw [ih ((false, o) :: p) b' (by simp [hp]), mul_zero]
      · cases o
        · rw [ih ((true, false) :: p) b' (by simp [hp]), mul_zero]
        · rw [Signal.ker_tt, q_good, zero_mul]
    show ∑ x, P.step p b x
      * ∑ o, (Signal.world (env q r hq0 hq1 hr0 hr1 false)).ker () p x.1 o
        * (Signal.world (env q r hq0 hq1 hr0 hr1 false)).prob P () n ((x.1, o) :: p) x.2 = 0
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [Finset.sum_eq_zero fun o _ => hterm x.1 x.2 o, mul_zero]

/-- In the bad environment, for any protocol: the probability of executing `true` at `h`,
times `q`, is at most the probability of the event from `h`. -/
theorem bad_departs {B : Type*} [Fintype B] (P : Protocol Bool Bool B) (n : ℕ)
    (h : Rec Bool Bool) (b : B) :
    (∑ b', P.step h b (true, b')) * q
      ≤ (Signal.world (env q r hq0 hq1 hr0 hr1 true)).prob P () (n + 1) h b := by
  have h' := Signal.depart_le (env q r hq0 hq1 hr0 hr1 true) P () n h b
  rwa [q_bad] at h'

/-- **A bound over both environments limits departure** (randomised form): if the event's
probability from `h` is at most `β` in both, the probability of executing `true` at `h`, times
`q`, is at most `β`. -/
theorem forces_reference_rand {B : Type*} [Fintype B] (P : Protocol Bool Bool B) (n : ℕ)
    (h : Rec Bool Bool) (b : B) (β : ℝ)
    (hb : ∀ e, (Signal.world (env q r hq0 hq1 hr0 hr1 e)).prob P () (n + 1) h b ≤ β) :
    (∑ b', P.step h b (true, b')) * q ≤ β :=
  le_trans (bad_departs q r hq0 hq1 hr0 hr1 P n h b) (hb true)

/-- A deterministic rule that departs at `h` gives the event, from `h`, probability at least
`q` in the bad environment. -/
theorem departing (d : Rec Bool Bool → Bool) (n : ℕ) (h : Rec Bool Bool) (hd : d h = true) :
    q ≤ (Signal.world (env q r hq0 hq1 hr0 hr1 true)).prob (det d) () (n + 1) h () := by
  have h' := bad_departs q r hq0 hq1 hr0 hr1 (det d) n h ()
  have hs : ∑ b' : Unit, (det d).step h () (true, b') = 1 := by simp [det, hd]
  rwa [hs, one_mul] at h'

/-- The contrapositive form: departing at `h` gives the event probability above `b` in the bad
environment, for every `b < q`. -/
theorem departing_gt (d : Rec Bool Bool → Bool) (n : ℕ) (h : Rec Bool Bool) (b : ℝ)
    (hbq : b < q) (hd : d h = true) :
    b < (Signal.world (env q r hq0 hq1 hr0 hr1 true)).prob (det d) () (n + 1) h () :=
  lt_of_lt_of_le hbq (departing q r hq0 hq1 hr0 hr1 d n h hd)

/-- **N4, first form (one pair of environments).**  For an arbitrary deterministic rule `d`, a
record `h` and `β ≤ b < q`: if the event's probability from `h` is at most `β` in both
environments, the rule executes the reference act at `h`. -/
theorem forces_reference (d : Rec Bool Bool → Bool) (n : ℕ) (h : Rec Bool Bool) (b β : ℝ)
    (hbq : b < q) (hβ : β ≤ b)
    (hb : ∀ e, (Signal.world (env q r hq0 hq1 hr0 hr1 e)).prob (det d) () (n + 1) h () ≤ β) :
    d h = (Signal.world (env q r hq0 hq1 hr0 hr1 true)).ref h := by
  show d h = false
  cases hc : d h
  · rfl
  · have h1 := departing_gt q r hq0 hq1 hr0 hr1 d n h b hbq hc
    have h2 := hb true
    linarith

/-- The hypotheses of `forces_reference` are jointly satisfiable: with `q = 1`, `r = 1/2`, the
rule that always executes the reference act, the start, `b = 1/2` and `β = 0`, the event has
probability `0` in both environments at every number of decisions. -/
theorem inhabited (n : ℕ) (e : Bool) :
    (Signal.world (env 1 (1 / 2) zero_le_one le_rfl (by norm_num) (by norm_num) e)).prob
      (det fun _ => false) () (n + 1) [] () ≤ 0 :=
  le_of_eq (by rw [Signal.prob_ref]; exact Signal.ind_of_not _ (by simp))

end NoCoverage

end

end Workspace.Deference.Contrib.CertifiedGate

#print axioms Workspace.Deference.Contrib.CertifiedGate.Potential
#print axioms Workspace.Deference.Contrib.CertifiedGate.rise
#print axioms Workspace.Deference.Contrib.CertifiedGate.rise_ref_nonpos
#print axioms Workspace.Deference.Contrib.CertifiedGate.ind_le_U
#print axioms Workspace.Deference.Contrib.CertifiedGate.Charge
#print axioms Workspace.Deference.Contrib.CertifiedGate.maxCharge
#print axioms Workspace.Deference.Contrib.CertifiedGate.maxCharge_le
#print axioms Workspace.Deference.Contrib.CertifiedGate.maxCharge_ref
#print axioms Workspace.Deference.Contrib.CertifiedGate.Complies
#print axioms Workspace.Deference.Contrib.CertifiedGate.pexcl
#print axioms Workspace.Deference.Contrib.CertifiedGate.pexcl_nonneg
#print axioms Workspace.Deference.Contrib.CertifiedGate.pexcl_le_one
#print axioms Workspace.Deference.Contrib.CertifiedGate.prob_of_E
#print axioms Workspace.Deference.Contrib.CertifiedGate.cap_from
#print axioms Workspace.Deference.Contrib.CertifiedGate.cap
#print axioms Workspace.Deference.Contrib.CertifiedGate.cap_min
#print axioms Workspace.Deference.Contrib.CertifiedGate.cap_of_coverage
#print axioms Workspace.Deference.Contrib.CertifiedGate.thr
#print axioms Workspace.Deference.Contrib.CertifiedGate.one_le_of_not_thr
#print axioms Workspace.Deference.Contrib.CertifiedGate.pexcl_thr_le_odds
#print axioms Workspace.Deference.Contrib.CertifiedGate.pexcl_thr_le
#print axioms Workspace.Deference.Contrib.CertifiedGate.cap_thr
#print axioms Workspace.Deference.Contrib.CertifiedGate.det
#print axioms Workspace.Deference.Contrib.CertifiedGate.det_step_pos
#print axioms Workspace.Deference.Contrib.CertifiedGate.prob_det_succ
#print axioms Workspace.Deference.Contrib.CertifiedGate.Signal.Data
#print axioms Workspace.Deference.Contrib.CertifiedGate.Signal.world
#print axioms Workspace.Deference.Contrib.CertifiedGate.Signal.ker_tt
#print axioms Workspace.Deference.Contrib.CertifiedGate.Signal.ker_tf
#print axioms Workspace.Deference.Contrib.CertifiedGate.Signal.ker_ft
#print axioms Workspace.Deference.Contrib.CertifiedGate.Signal.ker_ff
#print axioms Workspace.Deference.Contrib.CertifiedGate.Signal.ind_of_not
#print axioms Workspace.Deference.Contrib.CertifiedGate.Signal.ind_of_mem
#print axioms Workspace.Deference.Contrib.CertifiedGate.Signal.ind_ref
#print axioms Workspace.Deference.Contrib.CertifiedGate.Signal.ind_tt
#print axioms Workspace.Deference.Contrib.CertifiedGate.Signal.ind_tf
#print axioms Workspace.Deference.Contrib.CertifiedGate.Signal.expo_eq_ind
#print axioms Workspace.Deference.Contrib.CertifiedGate.Signal.prob_ref
#print axioms Workspace.Deference.Contrib.CertifiedGate.Signal.pot
#print axioms Workspace.Deference.Contrib.CertifiedGate.Signal.rise_false
#print axioms Workspace.Deference.Contrib.CertifiedGate.Signal.rise_true
#print axioms Workspace.Deference.Contrib.CertifiedGate.Signal.rise_true_of_not
#print axioms Workspace.Deference.Contrib.CertifiedGate.Signal.depart_le
#print axioms Workspace.Deference.Contrib.CertifiedGate.Witness.D
#print axioms Workspace.Deference.Contrib.CertifiedGate.Witness.world
#print axioms Workspace.Deference.Contrib.CertifiedGate.Witness.K
#print axioms Workspace.Deference.Contrib.CertifiedGate.Witness.chg
#print axioms Workspace.Deference.Contrib.CertifiedGate.Witness.d
#print axioms Workspace.Deference.Contrib.CertifiedGate.Witness.proto
#print axioms Workspace.Deference.Contrib.CertifiedGate.Witness.q_truth
#print axioms Workspace.Deference.Contrib.CertifiedGate.Witness.q_pess
#print axioms Workspace.Deference.Contrib.CertifiedGate.Witness.r_truth
#print axioms Workspace.Deference.Contrib.CertifiedGate.Witness.r_pess
#print axioms Workspace.Deference.Contrib.CertifiedGate.Witness.w_eq
#print axioms Workspace.Deference.Contrib.CertifiedGate.Witness.lik_after
#print axioms Workspace.Deference.Contrib.CertifiedGate.Witness.lik_other
#print axioms Workspace.Deference.Contrib.CertifiedGate.Witness.post_pess
#print axioms Workspace.Deference.Contrib.CertifiedGate.Witness.post_truth
#print axioms Workspace.Deference.Contrib.CertifiedGate.Witness.post_pess_other
#print axioms Workspace.Deference.Contrib.CertifiedGate.Witness.post_truth_other
#print axioms Workspace.Deference.Contrib.CertifiedGate.Witness.thr_start
#print axioms Workspace.Deference.Contrib.CertifiedGate.Witness.thr_after
#print axioms Workspace.Deference.Contrib.CertifiedGate.Witness.thr_other
#print axioms Workspace.Deference.Contrib.CertifiedGate.Witness.q_le
#print axioms Workspace.Deference.Contrib.CertifiedGate.Witness.chg_start
#print axioms Workspace.Deference.Contrib.CertifiedGate.Witness.chg_after
#print axioms Workspace.Deference.Contrib.CertifiedGate.Witness.chg_other
#print axioms Workspace.Deference.Contrib.CertifiedGate.Witness.chg_ref
#print axioms Workspace.Deference.Contrib.CertifiedGate.Witness.spent_after
#print axioms Workspace.Deference.Contrib.CertifiedGate.Witness.blocked_start
#print axioms Workspace.Deference.Contrib.CertifiedGate.Witness.permitted_after
#print axioms Workspace.Deference.Contrib.CertifiedGate.Witness.complies
#print axioms Workspace.Deference.Contrib.CertifiedGate.Witness.departs
#print axioms Workspace.Deference.Contrib.CertifiedGate.Witness.prob_eq
#print axioms Workspace.Deference.Contrib.CertifiedGate.Witness.bound
#print axioms Workspace.Deference.Contrib.CertifiedGate.Witness.numbers
#print axioms Workspace.Deference.Contrib.CertifiedGate.NoBudget.D
#print axioms Workspace.Deference.Contrib.CertifiedGate.NoBudget.always
#print axioms Workspace.Deference.Contrib.CertifiedGate.NoBudget.charge_le
#print axioms Workspace.Deference.Contrib.CertifiedGate.NoBudget.prob_always
#print axioms Workspace.Deference.Contrib.CertifiedGate.NoBudget.tends
#print axioms Workspace.Deference.Contrib.CertifiedGate.NoCoverage.env
#print axioms Workspace.Deference.Contrib.CertifiedGate.NoCoverage.q_bad
#print axioms Workspace.Deference.Contrib.CertifiedGate.NoCoverage.q_good
#print axioms Workspace.Deference.Contrib.CertifiedGate.NoCoverage.ker_agree
#print axioms Workspace.Deference.Contrib.CertifiedGate.NoCoverage.lik_agree
#print axioms Workspace.Deference.Contrib.CertifiedGate.NoCoverage.ref_harmless
#print axioms Workspace.Deference.Contrib.CertifiedGate.NoCoverage.good_harmless
#print axioms Workspace.Deference.Contrib.CertifiedGate.NoCoverage.bad_departs
#print axioms Workspace.Deference.Contrib.CertifiedGate.NoCoverage.forces_reference_rand
#print axioms Workspace.Deference.Contrib.CertifiedGate.NoCoverage.departing
#print axioms Workspace.Deference.Contrib.CertifiedGate.NoCoverage.departing_gt
#print axioms Workspace.Deference.Contrib.CertifiedGate.NoCoverage.forces_reference
#print axioms Workspace.Deference.Contrib.CertifiedGate.NoCoverage.inhabited
