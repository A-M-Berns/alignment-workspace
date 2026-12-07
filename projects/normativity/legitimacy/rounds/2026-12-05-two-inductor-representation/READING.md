# Reading for the design theorem over logical inductors

What each source states, what it assumes, and what it gives or fails to give toward (L1), (L2),
(L3), (B4), publication and the capability question of
`../2026-12-05-design-theorem/STATEMENT.md`. A sentence marked *Assessment* is the executor's
reading and is not in the source. Nothing here is a claim of record.

**How each source was read.** The paper from the TeX source of arXiv 1609.03543v5; theorem
numbers are computed from that source's counters (theorems, definitions and conventions share
one counter per subsection) and agree with the numbers `ATTENTION.md` items 111 and 176 cite.
The pinned library in this worktree's `lean/.lake`, whose checkout is the revision
`307119d06ac882359f1e7d1773b295b55a9be5ee` named in `lean/lake-manifest.json`; paths below of the
form `LogicalInduction/…` are relative to it. Sections 2 to 4 and 8 by the executor. Sections 5,
6 and 7 by three subagents of the executor (the same model), each reading its files in full and
returning line-cited extractions, which the executor read and checked at the declaration names
and line numbers quoted here; the files of those three sections were not otherwise re-read.

## 1. The paper

Garrabrant, Benson-Tilsen, Critch, Soares and Taylor, *Logical Induction* (2016, arXiv
1609.03543v5).

**The criterion.** Definition 3.0.1: a market satisfies the logical induction criterion relative
to a deductive process if no efficiently computable trader exploits it. A deductive process is a
*computable* nested sequence of finite sets of sentences (§3.2). A trader is an efficiently
computable sequence of trading strategies whose coefficients are expressible features,
continuous functions of the price history (§3.4): a trader sees prices and does not see the
deductive process. A trader exploits the market if the values of its holdings, over all days and
all worlds propositionally consistent with the process at that day, are bounded below and not
bounded above (§3.5). Theorem 3.6.1: for any deductive process there is a computable belief
sequence satisfying the criterion. §7.3 says the framework needs only an enumerable trader class
and a deductive process, that a smaller class (linear time) gives a weaker inductor by the same
method, and that atoms could be observed bits; that development is left to future work. A
footnote to Definition 4.4.1 says an inductor with access to a source of randomness is beyond the
paper's scope.

**Calibration and unbiasedness (§4.3).**

| theorem | hypotheses | conclusion | sampled subsequences |
|---|---|---|---|
| 4.3.3 Recurring Calibration | e.c. sequence of decidable sentences; rationals $a,b$; e.c. positive $\delta_i$; the continuous indicator of $a<\mathbb P_i(\phi_i)<b$ has divergent sum | the indicator-weighted frequency of truth has a limit point in $[a,b]$, and converges there if it converges | selects by the price of the sentence itself |
| 4.3.6 Recurring Unbiasedness | e.c. decidable sentences; a divergent weighting (values in $[0,1]$, sum $\infty$, Definition 4.3.4) generable from $\mathbb P$ (an e.c. progression of expressible features, Definition 4.3.5) | $\sum_{i\le n}w_i(\mathbb P_i(\phi_i)-\mathrm{Thm}(\phi_i))/\sum_{i\le n}w_i$ has $0$ as a limit point | any generable weighting, vanishing density included; **the conclusion is a limit point, not a limit** |
| 4.3.8 Unbiasedness From Feedback | as 4.3.6, and a strictly increasing deferral function $f$ (Definition 4.3.7: $f(n)>n$, computable in time polynomial in $f(n)$) with the support of $w$ inside the image of $f$ and $\mathrm{Thm}(\phi_{f(n)})$ computable in $O(f(n+1))$ time | the same ratio $\eqsim_n 0$ | see below |

*What 4.3.8 covers.* The size condition on the weighting is divergence of its sum and nothing
else, and the bias is normalised by $\sum w$. Its proof (the affine form, appendix D.4) is a
trader who stakes a fixed fraction of its wealth on each supported day and whose log-wealth is
bounded below by $\varepsilon\sum_j w_j(\text{error}_j-2\varepsilon)-C$; it uses divergence of
$\sum w$ and no density. **A subsequence of vanishing density with divergent count is covered**,
when: (i) the candidate days lie in the image of one fixed strictly increasing deferral function;
(ii) the weight on a candidate day is an e.c. expressible feature of the prices up to that day,
so it is computable by his traders *on the day the forecast is made*; (iii) each value is
computable by the next candidate day. The trader's wealth is tracked through the price of the
earlier holding at the next candidate day, which Theorem 4.5.4 (Affine Provability Induction)
brings within $\varepsilon$ of the value because the value is computable by then.

**Affine and expectation forms.** Theorem 4.5.9 and 4.5.10 are 4.3.6 and 4.3.8 for bounded
combination sequences determined via the theory (Definition 4.5.8), the value
$\mathrm{Val}(A_n)$ computable in $O(f(n+1))$ time. Theorem 4.8.15 and 4.8.16 are the same for
bounded LUV-combination sequences with expectations $\mathbb E_n$ in place of prices. As printed
in v5, the clause "the support of the weighting is contained in the image of $f$" stands in
4.8.15, which introduces no $f$, and is missing from 4.8.16, whose affine twin 4.5.10 has it; the
library records this and states the clause on its 4.8.16 (section 2).

**Pseudorandomness (§4.4).** Definition 4.4.1: a sequence of decidable sentences is pseudorandom
with frequency $p$ over a set $S$ of divergent weightings if the $w$-weighted frequency of truth
tends to $p$ for every $w\in S$. Theorem 4.4.2: if pseudorandom over all generable divergent
weightings then $\mathbb P_n(\phi_n)\eqsim_n p$. Definition 4.4.3: a weighting is $f$-patient if
its mass on every window $[n,f(n)]$ is bounded by one constant. Theorem 4.4.5 (and 4.5.11,
4.8.17): if the sequence is varied pseudorandom relative to all $f$-patient generable divergent
weightings, with a generable sequence of rational probabilities $p_n$, then
$\mathbb P_n(\phi_n)\eqsim_n p_n$, and one-sidedly. Patient weightings are the paper's sparse
subsequences: at most a bounded number of selected days before the first of them resolves. The
conclusion is pointwise in $n$; the hypothesis is a property of the truth sequence relative to
his own market, and the paper states the examples conditionally ("assuming the Ackermann digits
of $\pi$ are actually difficult to predict").

**Conditionals (§4.7).** Definition 4.7.1:
$\mathbb V(\phi\mid\psi)=\mathbb V(\phi\wedge\psi)/\mathbb V(\psi)$ when
$\mathbb V(\phi\wedge\psi)<\mathbb V(\psi)$, and $1$ otherwise. Theorem 4.7.2: conditioning on a
fixed sentence, or on the growing conjunction of an e.c. sequence, gives a logical inductor over
the extended theory. Nothing is stated about a conditional on a different sentence each day, or
on a sentence whose price tends to $0$. §7.4 says of counterpossibles that $\mathbb P_\infty$
assigns probability $0$ to a refuted sentence "and so the conditional probabilities are not
guaranteed to be reasonable", and that the authors "do not currently have any guarantees of this
form".

**Expectations (§4.8).** A $[0,1]$-LUV is a formula the theory proves to define a unique value
in $[0,1]$ (Definition 4.8.1); $\mathbb E_n(X)=\sum_{i<n}\frac1n\mathbb P_n(X>i/n)$ (Definition
4.8.2). Theorem 4.8.3 (the limit exists), 4.8.4 (linearity, asymptotically, for bounded generable
rational coefficient sequences and e.c. LUVs the theory proves related), 4.8.6 (the expectation
of an indicator is asymptotically the price). The section assumes the theory represents
computations.

**Introspection and self-trust.** Theorem 4.11.1: for e.c. sentences and generable $a_n,b_n$, he
prices "my price of $\phi_n$ today is in $(a_n,b_n)$" near $1$ when it is inside by $\delta_n$
and near $0$ when outside by $\delta_n$. Theorem 4.11.2: for sentences that say their own price
today is below $p$, the price tends to $p$. Theorem 4.12.1 to 4.12.4, for a deferral function
$f$: $\mathbb E_n(X_n)\eqsim_n\mathbb E_n(\mathbb E_{f(n)}(X_n))$;
$\mathbb P_n(\phi_n)\eqsim_n\mathbb E_n(\mathbb P_{f(n)}(\phi_n))$;
$\mathbb E_n(X_n\cdot w_{f(n)})\eqsim_n\mathbb E_n(\mathbb E_{f(n)}(X_n)\cdot w_{f(n)})$ for a
generable $w\in[0,1]$; and the self-trust inequality. The errors are additive and vanish in $n$;
none is stated relative to the size of $\mathbb E_n(w_{f(n)})$.

**Rates.** §5.5 (Proposition 5.5.1): convergence rates are uncomputable. Every property above is
a limit statement.

**Toward the conditions.**

- *(L1) to (L3).* 4.8.16 is the nearest theorem. It gives a two-sided limit, so allowances $0$,
  for a forecast that is his expectation $\mathbb E_{d}(X)$ on day $d$ of a variable settled by
  the next candidate day, over a weighting his traders compute on day $d$. It does not give them
  when the weighting is the indicator of an exploration start that he cannot compute on the day
  he forecasts: such an indicator is not generable from $\mathbb P$ at that day, whatever its
  density. The weighting for (L1), "his proposal runs", and for (L2) at his own proposal, "the
  plan proposed is $x$", depend on his choice, a discontinuous function of the day's prices, and
  an expressible feature is continuous.
- *(B4).* No theorem. (B4) compares averages of one forecast sequence over two sets; it is the
  statement that the split between the two kinds of start is pseudorandom, in the sense of
  Definition 4.4.1, over the two weightings "selected" and "selected, times his reference
  forecast". That is a hypothesis about the schedule, of the kind 4.4.2 assumes, and not a
  consequence of the criterion.
- *Forecasts for a plan not taken.* The conditional of Definition 4.7.1 on an action sentence is
  defined; no theorem constrains it when the action is not taken, by §7.4.
- *Publication.* The paper has one market. Its self-trust theorems are about his own later
  prices.
- *Capability.* The criterion is a universal statement over a trader class. Every property is
  proved by exhibiting one trader of the class that would exploit a failure; a market that meets
  the criterion against a larger class meets it against the smaller one. *Assessment:* a
  property proved by a fixed polynomial-time trader therefore holds for every inductor against a
  class containing that trader, with no constant depending on the class; what may depend on the
  inductor is the day from which the limit statement bites, on which the paper gives nothing.

## 2. The pinned library

**The criterion.** `LogicalInduction/Framework/Foundations.lean`: `Sentence` is a propositional
formula over atoms indexed by `ℕ`; `Valuation := Sentence → ℝ`; `History := ℕ → Valuation`.
`LogicalInduction/Framework/Criterion.lean`:

```lean
structure DeductiveProcess where
  D : ℕ → Finset Sentence
  mono : ∀ n, D n ⊆ D (n + 1)

def ComputableDeductiveProcess (DP : DeductiveProcess) : Prop :=
  ∃ code : Nat.Partrec.Code, ∀ n, Encodable.encode (DP.D n) ∈ code.eval n

structure Strategy (n : ℕ) where
  trades : List (EF × Sentence)
  rank_le : ∀ p ∈ trades, p.1.rank ≤ n

structure Trader where
  strat : (n : ℕ) → Strategy n

def Trader.Exploits (Tr : Trader) (V : History) (DP : DeductiveProcess) : Prop :=
  BddBelow (Tr.plausibleAssessments V DP) ∧ ¬ BddAbove (Tr.plausibleAssessments V DP)

def EfficientlyComputable (Tr : Trader) : Prop :=
  ∃ F : List Bool → List Bool, F ∈ Complexity.FP ∧
    ∀ n, strategyOfOutput n (F (unaryDay n)) = Tr.strat n

class IsLogicalInductor (P : History) (DP : DeductiveProcess) : Prop where
  marketComputable : ComputableMarket P
  processComputable : ComputableDeductiveProcess DP
  noExploit : ∀ Tr : Trader, EfficientlyComputable Tr → ¬ Tr.Exploits P DP
```

`plausibleAssessments` is the set of `Tr.netWorth V v n` over days `n` and worlds `v` consistent
with `DP.D n`. `Trader` and `Exploits` carry no computability: they are defined for any sequence
of strategies and any nested family of finite sets. The class does: an adviser whose deductive
process contains facts about a principal or a world that no program computes from the day has no
`IsLogicalInductor` instance, because `processComputable` fails. Existence
(`LogicalInduction/Construction/LIACompiler.lean`):

```lean
theorem LIA_is_logical_inductor (DP : DeductiveProcess)
    (hDP : ComputableDeductiveProcess DP) : IsLogicalInductor (liaHistory DP) DP
theorem exists_logical_inductor (DP : DeductiveProcess)
    (hDP : ComputableDeductiveProcess DP) : ∃ P : History, IsLogicalInductor P DP
```

**Deferral.** `LogicalInduction/Properties/SelfTrust.lean`:

```lean
structure DeferralFunction where
  f : ℕ → ℕ
  lt : ∀ n, n < f n
  graph_fp : ∃ G ∈ Complexity.FP, ∀ n m : ℕ,
    G (List.replicate (Nat.pair n m) true) = List.replicate (if f n = m then 1 else 0) false
```

**Weightings.** `LogicalInduction/Properties/Calibration.lean`:
`DivergentWeighting W P` says the values `(W n).denote P` lie in `[0,1]` and their prefix sums
tend to infinity; `PGenerableWeighting W` says the features `W n : EF` are emitted by a
polynomial-time machine, have rank at most `n` and are closed. A weighting is a function of the
market's own history; no declaration lets a weighting read the deductive process.
`LogicalInduction/Properties/Pseudorandomness.lean`: `StrictlyIncreasingDeferral f := StrictMono f`;
`WeightingSupportedOnDeferralImage W P f := ∀ n, (W n).denote P ≠ 0 → ∃ k, f k = n`;
`DeferralPatient f W P := ∃ C, ∀ n, ∑ i ∈ Finset.Icc n (f n), (W i).denote P ≤ C`.

**Unbiasedness from feedback** (`LogicalInduction/Properties/Pseudorandomness.lean`):

```lean
theorem lic_wubaff
    {As : ℕ → AffineCombination} (hpoly : PolySequence As)
    {W : ℕ → EF} (hW : PGenerableWeighting W)
    {P : History} {DP : DeductiveProcess} [IsLogicalInductor P DP]
    {truth : ℕ → ℝ} {f : DeferralFunction}
    (hstrict : StrictlyIncreasingDeferral f)
    (hsupport : WeightingSupportedOnDeferralImage W P f)
    (emit : FeedbackTraderEmissionSigns hpoly hW hstrict)
    (bridge : FeedbackTruthSequence As truth P DP f)
    (hWdiv : DivergentWeighting W P)
    (hmag : ∀ i, (As i).magnitude P ≤ 1)
    (hworld : ∀ n, ∃ v : PCWorld, v.ConsistentWith (DP.D n)) :
    weightedBias (fun i ↦ (W i).denote P) (fun i ↦ (As i).price P i) truth ≈ₙ (fun _ ↦ 0)

theorem lic_wub
    (P : History) (DP : DeductiveProcess) [IsLogicalInductor P DP]
    (φ : ℕ → Sentence) (hφ : MachineSentenceCodes φ)
    (truth : ℕ → ℝ) (htruth : TheoryTruth φ DP truth)
    (W : ℕ → EF) (hW : PGenerableWeighting W) (hWdiv : DivergentWeighting W P)
    (f : DeferralFunction) (hstrict : StrictlyIncreasingDeferral f)
    (hsupport : WeightingSupportedOnDeferralImage W P f)
    (emit : FeedbackTraderEmissionSigns (sentenceAffine_polySequence φ hφ) hW hstrict)
    (bridge : FeedbackTruthSequence (sentenceAffine φ) truth P DP f)
    (hworld : ∀ n, ∃ v : PCWorld, v.ConsistentWith (DP.D n)) :
    weightedBias (fun i ↦ (W i).denote P) (fun i ↦ P i (φ i)) truth ≈ₙ (fun _ ↦ 0)

theorem lic_not_frequently_positive_feedback_return
    {As : ℕ → AffineCombination} (hpoly : PolySequence As)
    {W : ℕ → EF} (hW : PGenerableWeighting W) {f : DeferralFunction}
    (hstrict : StrictlyIncreasingDeferral f) (δ : ℚ) (γ : ℝ)
    {P : History} {DP : DeductiveProcess} [IsLogicalInductor P DP]
    (emit : FeedbackTraderEmission hpoly hW hstrict δ)
    (hWdiv : DivergentWeighting W P)
    (hmag : ∀ i, (As i).magnitude P ≤ 1)
    (hδ0 : 0 < (δ : ℝ)) (hδ : (δ : ℝ) ≤ 1 / 2) (hgap : 2 * (δ : ℝ) < γ)
    (hmass : Tendsto (fun k ↦ ∑ i ∈ Finset.range k, (W (f i)).denote P) atTop atTop)
    (hworld : ∀ n, ∃ v : PCWorld, v.ConsistentWith (DP.D n)) :
    ¬ ∃ᶠ k in atTop,
      γ * (∑ i ∈ Finset.range k, (W (f i)).denote P) ≤
        ∑ i ∈ Finset.range k, (W (f i)).denote P *
          ((As (f i)).price P (f (i + 1)) - (As (f i)).price P (f i))
```

`weightedBias w market truth n` is the `w`-weighted average of `market i − truth i` over
`i ≤ n`, and `0` when the weights sum to `0`. `TheoryTruth φ DP truth` says every world
consistent with all stages of `DP` pays `truth n` on `φ n`. The last theorem is the trading core:
the price of a holding bought on one candidate day cannot, weighted, keep rising by `γ` by the
next candidate day. It is a statement about two prices and contains no truth value; the bridge
from the later price to the truth is `FeedbackTruthSequence`, discharged from a program computing
the truth by the next candidate day:

```lean
structure FeedbackTruthComputation (truth : ℕ → ℝ) (f : DeferralFunction) where
  value : ℕ → ℚ
  code : ℕ → ℕ
  computes : MachineDigits code
  computes_at : ∀ k, code (Nat.pair k (f (k + 1))) = Encodable.encode (value k)
  agrees : ∀ k, (value k : ℝ) = truth (f k)
```

(`LogicalInduction/Construction/Statistics/FeedbackTruth.lean`). The endpoints with no remaining
operational hypothesis are stated over the constructed market at the provability process of an
arithmetic theory `T` (`LogicalInduction/Construction/Statistics/Endpoints.lean`):
`lic_wub_ofComputation_unconditional`, `lic_wubaff_ofComputation_unconditional`,
`boundedCombination_wubaff_ofComputation_unconditional`, and for expectations

```lean
theorem luv_wubexp_ofComputation_unconditional
    {As : ℕ → LUVCombination}
    (h : LUVCombination.BoundedSequence As (liaHistory (paperDP T)))
    (hvalued : LUVCombination.WorldValued As (paperDP T))
    {truth : ℕ → ℝ}
    (hdet : LUVCombination.DeterminedViaTheory As (liaHistory (paperDP T)) (paperDP T) truth)
    (b : ℚ) (hshare : ∀ n, (As n).shareNorm (liaHistory (paperDP T)) ≤ (b : ℝ))
    {W : ℕ → EF} (hW : PGenerableWeighting W)
    (hWdiv : DivergentWeighting W (liaHistory (paperDP T)))
    {f : DeferralFunction} (hstrict : StrictlyIncreasingDeferral f)
    (C : FeedbackTruthComputation
      (LUVCombination.normalizedMeshTruth As (liaHistory (paperDP T))
        (paperDP T) (paperDP_hworld T) b) f)
    (hsupport : WeightingSupportedOnDeferralImage W (liaHistory (paperDP T)) f) :
    weightedBias (fun i ↦ (W i).denote (liaHistory (paperDP T)))
      (fun i ↦ (As i).expect (liaHistory (paperDP T)) i) truth ≈ₙ (fun _ ↦ 0)
```

under `variable (T : ArithmeticTheory) [T.Δ₁] [𝗣𝗔⁻ ⪯ T] [Entailment.Consistent T]`. Its docstring
records that it carries the support clause the printed Theorem 4.8.16 lacks.

**Each hypothesis against the adviser of the target.**

| hypothesis | would he satisfy it |
|---|---|
| `[IsLogicalInductor P DP]` | by construction when his deductive process is computable. With recorded facts about her or the world that are not computable from the day, no: `processComputable` |
| the market is `liaHistory (paperDP T)` (the endpoints) | only if everything he forecasts is a sentence of arithmetic decided by `T`: the world, her and the schedule as programs |
| `PolySequence As` / `MachineSentenceCodes φ` | yes for a family of atoms indexed by episode, type, lag and threshold. Not for "the loss under the plan he proposes" as one sentence per day, since which plan that is depends on the day's prices; one family per plan of a polynomially bounded menu is e.c. |
| `PGenerableWeighting W` | **no for an exploration start he cannot compute when he forecasts**, and no for "his proposal is $x$", a discontinuous function of prices. Yes for a schedule that is a polynomial-time function of the day, which he then knows when he forecasts |
| `DivergentWeighting W P` | yes when sampled starts are infinitely many; density plays no part |
| `StrictlyIncreasingDeferral f`, `WeightingSupportedOnDeferralImage W P f` | yes with `f` mapping each episode's forecast day to the next episode's, when settlement precedes the next supported day. With a look-ahead window and a bounded delay the supported days must be spaced by more than the window and the delay, or the patient form is needed |
| `FeedbackTruthComputation truth f` | only if a polynomial-time program computes the recorded loss by the next supported day. An observed loss is not computed by a program from the day |
| `hworld` | yes when the recorded facts are consistent |

**Patient weightings and pseudorandomness.** `PseudorandomAbove truth f P` quantifies over every
`W` with `PGenerableWeighting W`, `DivergentWeighting W P` and `DeferralPatient f W P`; the
theorems `lic_learning_varied_pseudorandom_of_historicalVerifiers` and
`lic_learning_pseudorandom_frequency_of_historicalVerifiers` conclude pointwise price
convergence from it. Their signatures were read at the definitions only.

**Conditioning.** `conditionedHistory P ψ n φ := conditionalQuote (P n) φ (ψ n)`, the paper's
capped ratio (`LogicalInduction/Properties/Conditioning.lean`).

```lean
theorem lic_conditioned
    (P : History) (DP extra : DeductiveProcess) [IsLogicalInductor P DP]
    (C : ConditioningPresentation DP extra)
    (compiler : ConditioningTraderCompiler P DP extra C) :
    IsLogicalInductor (conditionedHistory P C.condition) (DP.union extra)
```

with endpoints `lic_conditioned_fixed_unconditional` (one sentence) and
`lic_conditioned_growing_unconditional` (the growing conjunction of an extra process), both over
`liaHistory (paperDP T)`. The conditioned market is an inductor over the process *with the
condition adjoined*. A conditional on "plan $x$ runs at episode $k$", a different sentence each
episode and false at most of them, is not of that form: adjoining a false action sentence makes
the process inconsistent, and the library's degenerate case then holds vacuously.

**Self-trust.** `lic_expected_future_expectations`, `lic_no_expected_net_update`,
`lic_no_expected_net_update_conditional`, `lic_self_trust`
(`LogicalInduction/Properties/SelfTrust.lean`), each for `[IsLogicalInductor P DP]`, a
`DeferralFunction`, `hcons : ∀ n, ∃ v : PCWorld, v.ConsistentWith (DP.D n)` and a quote
certificate (`ExpectedFutureExpectationQuote`, `FuturePriceQuote`, `ConditionalExpectationQuote`,
`SelfTrustQuote`) that packages the quoted LUVs, their reflection in every completed-theory
world, and the cross-day coherence of one fixed portfolio. For example

```lean
theorem lic_no_expected_net_update_conditional (P : History) (DP : DeductiveProcess)
    [IsLogicalInductor P DP] (f : DeferralFunction) (X Z Z' : ℕ → LUV) (w : ℕ → ℚ)
    (hcons : ∀ n, ∃ v : PCWorld, v.ConsistentWith (DP.D n))
    (hquote : ConditionalExpectationQuote P DP f X Z Z' w) :
    AsympEq (fun n => (Z n).expect P n) (fun n => (Z' n).expect P n)
```

The adviser supplies the certificate only for quantities about *his own* later prices. The
weight `w` must be `PGenerableRat P w`: again a feature of his market.

## 3. The corrigibility file and its companion

`lean/Workspace/Deference/Contrib/DeconfusingCorrigibility.lean`.

```lean
structure Sequential (A : Type*) extends Params where
  V : ℕ → ℝ
  N : ℕ → ℕ
  V_le_one : ∀ k, V k ≤ 1
  avail : ℕ → A → Prop
  U : ℕ → A → ℝ
  a : ℕ → A
  astar : ℕ → A
  astar_avail : ∀ k, avail k (astar k)
  astar_range : ∀ k, -δ ≤ U k (astar k) ∧ U k (astar k) ≤ 1

noncomputable def Sequential.excess (a' : ℕ → A) (K : ℕ) : ℝ :=
  (∑ k ∈ range K, (Q.U k (a' k) - Q.S k)) / (K : ℝ)
def Sequential.Maximizes : Prop := ∀ k a', Q.avail k a' → Q.U k a' ≤ Q.U k (Q.a k)
def Sequential.UnbiasedFromFeedback : Prop := ∀ γ > 0, ∃ N₀, ∀ K ≥ N₀, Q.excess Q.a K ≤ γ

structure Exploration (A : Type*) extends Sequential A where
  θ : ℝ
  θ_nonneg : 0 ≤ θ
  θ_lt_one : θ < 1
  E : ℕ → Bool
  maximizes_off : ∀ k, E k = false → ∀ a', avail k a' → U k a' ≤ U k (a k)
  explore_bound : ∀ k, E k = true → U k (a k) ≥ -δ - lam * θ
  U_le_one : ∀ k a', avail k a' → U k a' ≤ 1
```

with `Params` carrying `δ > 0` and `lam > 1 + δ`, and `S k = V k − lam * N k`. From
`UnbiasedFromFeedback` and `Maximizes`: `Sequential.theorem3a`, `theorem3a_rate`, `theorem3b`.
From `UnbiasedFromFeedback` on an `Exploration`: `corollary_a`
(`LimsupLE (fun K => X.R K - X.T K - X.ε K * (X.τ + X.θ)) 0`), `corollary_b`, and
`corollary_limit` under `LimsupLE X.ε 0`, with `X.ε K` the share of exploration decisions before
`K`.

**What is assumed that a library theorem would have to supply.** One hypothesis,
`UnbiasedFromFeedback`: the average over *all* decisions of the estimate of the action taken
less the realised score is eventually at most any $\gamma>0$; one-sided, uniform weighting,
normalised by $K$. The structure has no inductor: `U`, `V`, `N` are real and natural sequences.
`Sequential.unbiased_of_weighted` derives it from the workspace's weighted two-sided predicate
`BRIAFollowup.UnbiasedFromFeedback` at weight $1$. `explore_bound` and `U_le_one` are hypotheses
on the estimates. `wiki/Deconfusing-Corrigibility-Companion.md` says the post derives the
feedback hypothesis from the paper's Theorem 4.8.16, that the file assumes it, that the
derivation for the score sequence is item 111, and that the post obtains `explore_bound` from an
estimated violation count at most $\theta$ and linearity of the inductor's expectation, taken
here as the hypothesis directly. To supply `UnbiasedFromFeedback` from
`luv_wubexp_ofComputation_unconditional` one needs: `U k (a k)` as his expectation on the
decision's day of a LUV equal to the realised score; the uniform weighting, which is generable;
a deferral function from each decision's day to the next; and a `FeedbackTruthComputation` for
the score. The first is the point at which the estimate "of the action taken" has to become the
expectation of one e.c. family of variables, and the last requires the score to be computed by a
program.

## 4. The abstract theorem

`../2026-12-05-design-theorem/STATEMENT.md` §§6 and 7;
`lean/Workspace/Deference/Contrib/DesignExploration.lean`, structure `Explore A I`, with
`savg s x n` the sum of `x` over the `k < n` with `s k = true` divided by their number.

| | in `Explore` | uses |
|---|---|---|
| (B1) | `B1 : ∀ k, X.Admissible k (X.a k)`, `Admissible k x := X.avail k x ∧ X.c k x ≤ X.α k`, `c k x = ∑ i, w i * max (fhat i k x − fhat i k (σ k)) 0`; conclusion 4 uses `B1A`, the charge bound at sampled A-starts | his forecasts for his proposal and for the reference plan only |
| (B2) | `B2 : ∀ k, X.P k = true → ∀ x, X.Admissible k x → X.g k x ≤ X.g k (X.a k) + X.ε k` | his estimates of every admissible plan, as numbers; no accuracy asked of any but the proposal's |
| (B3) | `B3 : (∀ k, X.P k = false → X.N k = 0) ∧ ∀ k, 0 ≤ X.g k (X.σ k) ∧ X.g k (X.σ k) ≤ 1` | conclusion 2's inequality does not use it; the range clause is used by `toExploration` |
| (B4) | `Balance i : ∀ γ > 0, ∃ N₀, ∀ n ≥ N₀, \|savg X.sA (fun k => X.fhat i k (X.σ k)) n − savg X.sR (fun k => X.fhat i k (X.σ k)) n\| ≤ γ`; one side is used | |
| (L1) | `LimsupLE (savg X.P fun k => X.g k (X.a k) − X.S k) θ` | over the episodes in which his proposal is executed |
| (L2) | `∀ i, LimsupLE (savg X.sA fun k => X.ℓ i k − X.fhat i k (X.a k)) (ξ i)` | over sampled A-starts |
| (L3) | `∀ i, LimsupLE (savg X.sR fun k => X.fhat i k (X.σ k) − X.ℓ i k) (ζ i)` | over sampled R-starts |

`Window A J H` is the instance `I = J × Fin (H + 1)` with `ℓ (j, s) k = L j (k + s)`. The proofs
use no divergence of the counts, no disjointness and no non-overlap. The conventions: (C1) a
protected loss is determined by conduct up to the end of the episode in which it is read and
revealed within a uniformly bounded delay, forecast and observation referring to the same
intervention; (C2) the kind of an episode is not announced and the reference plan's conduct is
the same wherever it runs; (C3) $L^j_k=0$ when type $j$ is not read in episode $k$; (C4) $V_k$
is her evaluation at the declared deadline; (C5) the companion's event is observed.

*Assessment.* The theorem asks accuracy of three sequences only: his score estimate for the plan
he proposes, on the episodes where it runs; his loss forecast for the plan he proposes followed
by the reference plan, on sampled A-starts; his loss forecast for the reference plan, on sampled
R-starts. Each is a forecast of what then happens. His estimates for the plans he does not
propose enter (B1) and (B2) as numbers and are held to nothing by conclusions 0 to 4; they bear
on usefulness (`STATEMENT.md` §12).

## 5. Workspace tools

`lean/Workspace/Normativity/Contrib/EnforcementPreservation.lean` and
`lean/Workspace/Normativity/Contrib/DeductiveEnforcement.lean`. A market that prices the trading
firm together with one added trader `E : AdaptiveTrader`, any function of the market prefix, is
not exploited by any efficiently computable trader, provided `E`'s realised net worth is bounded
below at every plausible world (`no_efficient_trader_exploits`, hypothesis `hliab`); with
`ComputableMarket` supplied it is an `IsLogicalInductor` (`isLogicalInductor_of_computableMarket`).
The second file states this against the library's own criterion. *Usable here:* as the way to put
a constraint or an outside signal into his market while he remains an inductor, the bounded-loss
condition to be shown for the added trader. It proves no bias or average statement.

`lean/Workspace/Normativity/Contrib/WarrantInductorWitness.lean`. `inductor` is a closed fixture:
an `IsLogicalInductor` over a five-sentence step process with enforced price rows at tolerance
$1/400$ and two service dates. *Usable here:* as the template for an inhabitation witness in which
`IsLogicalInductor` is concluded with no hypothesis left. Its price facts come from enforcement at
a date, not from learning.

`lean/Workspace/Deference/Contrib/FaithfulAcceleration.lean`. The one file in which another
party's published numbers enter an inductor's market: a rational sequence `a` that the reader's
trader `accelTrader` hard-codes. `accelTrader_netWorth_eq` is the accounting identity;
`weight_not_divergent` concludes, for `[IsLogicalInductor P DP]`, that the gate-weighted mass of
"`a` above `t` while the reader's price is below `t − ε`" does not diverge, from
`hEC : EfficientlyComputable (accelTrader …)`, `hworld` and `hbias`, the gate-weighted
unbiasedness of `a` as a forecast of the reader's next-day price, assumed. One fixed sentence,
lookahead one day, no inhabitation witness. *Usable here:* for publication useful, as the shape
and the arithmetic (`violationNotPersistent`, `position_sum_eq`); its calibration hypothesis is
the statement that would have to come from his side.

`lean/Workspace/Deference/Contrib/MagnitudePrediction.lean`. `unitTrader_netWorth_eq`: the sum
over days of truth less price along a sentence family is the net worth of the trader that buys
one share a day. `signed_bddAbove_of_bddBelow_rpn`: for an inductor that sum is bounded above if
it is bounded below, and the file says the criterion does not supply the lower bound for that
trader. `magnitude_not_traderPayoff` and `magnitude_ge_of_price_limit`: in a mixture-coherent
market no trader's net worth dominates the sum of absolute errors, and a price converging to an
interior frequency leaves absolute error bounded away from zero. *Usable here:* as the identity
"signed error is a trader's worth", at unit weight on all days and for binary sentences; and as
the reason (L1) to (L3) must stay signed and one-sided.

`lean/Workspace/Deference/Contrib/ShortfallSecurity.lean`. Per-episode atoms whose truth a
deductive process enters at a deferred stage (`shortfallProcess short defer`), consistency of the
union process (`union_world`), emission of the index family (`shortAtom_codes`), and
`deferred_price_eventually_ge`: the price of an atom that will be decided true tends to $1$ along
an e.c. selection all of whose members are true. *Usable here:* as the encoding of recorded
facts entering a process at a settlement stage. Its pricing is provability induction, for
families whose members all resolve the same way.

None of the six states a bound on an average over a sampled subsequence, a comparison of two
sampled sets, or a rate.

## 6. The trust-between-inductors notes

`projects/deference/note-dump-2026-08-11/anson-notes/trust-between-inductors-summary-v2.md`,
`projects/deference/note-dump-2026-08-11/notes/deference-in-logical-induction-v6.md`,
`projects/deference/note-dump-2026-08-11/anson-notes/no-timely-pointwise-tower.md`,
`projects/deference/note-dump-2026-08-11/anson-notes/self-referential-settlement-target.md`.

**The setting.** A weaker inductor $H$ against a trader class $C_H$ and a stronger $A$ against
$C_A\supseteq C_H$ (canonically polynomial against exponential time), over one computable
deductive process. $H^+$ is $H$ reading $A$'s quotes: $A$'s published day-$n$ price, rounded to
a grid of mesh $1/n$, enters her deductive process as threshold atoms settled one day later, so
the coupled construction is a well-founded recursion on the day. $A$ forecasts her price at a
later day $F(n)$, canonically $2^n$, and his contract settles later still. The notes differ on
whether existence of the coupled construction is discharged or owed.

**Recorded as dead.** (i) Forced agreement of two distinct inductors on undecidable sentences
(prose). (ii) Pointwise timely tracking by $A$ of her *advised* later price, twice: on a contract
family that refers to his quote ($g_n\leftrightarrow$ "his quote is at most $1/2$", decided in her
process by the ledger) every quote is at least $1/2-o(1)$ from its target, whatever his power
(the notes cite Lean `no_exact_quote`, and `tracking_fails` modulo a named provability-induction
hypothesis); on quote-free families the power assumption needed is unsatisfiable because her
later price has absorbed his later quotes (arithmetic in Lean, one step named as soft). (iii) The
timely pointwise tower "her expectation of $X$ equals her expectation of his", by reduction to
(ii), for a principal who reads his quote at once; the note says the case in which she sees his
beliefs only at a delay is not covered. (iv) A construction in which reading him moves her limit
on an undecided sentence to certainty, refuted by non-dogmatism.

**Recorded as live.** The abstract theory (value of deferring equivalent to total trust on
two-option menus); the dichotomy that pointwise timely tracking from a satisfiable power
assumption forces a settlement that does not depend on his quotes; gated and classwise-averaged
deference with a ceiling the notes call tight; externalized self-trust conditional on tracking;
confinement of her limit on undecided sentences to an interval; on decided sentences her limit
is the truth with or without him; and "faithful acceleration": for the target *her actual later
expectation after reading him*, bounded total weight of "he quotes above $t$ while she prices
below $t-\varepsilon$", from Theorem 4.8.16 on his side as a named hypothesis and with no power
assumption, on a family that excludes questions about his quotes. Which exclusion is open; the
notes record that a syntactic one is impossible in arithmetic.

**Against ruling 3.** *Assessment.* The notes' own way out of (ii) is to retarget his forecast to
her price *had she not read him*, or with the current quote held out; the positive pointwise
results (tracking, meta-trust, the conditional tower on the decided fragment, limits) are proved
against that target. That target is the unadvised reasoner and is not available as the standard.
What survives without it: the negative results (ii) and (iii), which are about the advised target
and bind this stage; the averaged and gated statements; faithful acceleration, whose target is
her advised later price; the confinement and decided-fragment facts; and the one-day delay that
makes the coupling well founded. The design theorem needs of his forecasts of her losses only
(L2) and (L3), which are averaged, signed and one-sided: the failure in (ii) is pointwise, and
the notes' own instance `two_faces_distinct` (pointwise wrong by $1/2$, unbiased in aggregate)
separates the two.

**On the capability gap.** The negative results hold for any $A$. The positive pointwise results
need $C_A$ to afford simulating her to day $F(n)$. Faithful acceleration and the averaged forms
assume no power.

## 7. Choosing by an inductor's estimates

`projects/decision-theory/rounds/2026-09-29-li-bria-synthesis-spec/` (`PROBLEM_STATEMENT.md`,
`AUDIT.md`, `TEST_SUITE.md`, `REPORT.md`) is a specification: no Lean, nothing registered, its
quantified statements derived on paper and its fixtures finite. Item 103
(`graph/nodes/item-103.md`, open) asks for one learner over the inductor satisfying the decision
interface of `lean/Workspace/Deference/Contrib/KernelExtension.lean` with its overestimation
term discharged, or the obstruction.

- *Choosing.* The round does not adopt "take the plan with the highest price"; it keeps a
  decision component beside the market and records of the argmax-with-exploration procedure
  "nothing positive": a bet conditional on an action not taken never settles, and a predictor as
  capable as the agent separates explored from deliberate actions.
- *Estimates for actions not taken.* "A forecast $F_k(c)$ on a decision where $c$ is not selected
  is held to nothing by any feedback theorem." Four inequivalent readings of such a forecast are
  listed (a conditional expectation, the price of a defined contract, a forecast formed only
  where selected, a report outside the market).
- *Timing.* A weighting built from the selection at $k$ is available to a feedback theorem for a
  forecast made after the selection is published, and for one made before it only if the
  selection is predictable from the market at forecast time.
- *Exploration.* The round replaces exploration by tests that are themselves choices, under a
  no-traps assumption on the menu. Its one result on schedules is an obstruction for an agent
  that takes an option only on a schedule recognisable in polynomial time; it says nothing of a
  schedule he cannot predict. In Lean, `KernelExtension.above_asking_locks_in` is the reason
  exploration is needed (an option estimated below the alternative is never tried and its
  estimate never corrects), and `exploration_rate` is a rate bound *given* the feedback
  hypothesis on the weighting.
- *Failure case.* An average bound over all decisions permits a constant error on a
  subsequence; a bound on that subsequence needs the weighting at forecast time.
- *Dependence.* Every feedback statement of that round about published selections rests on an
  inductor relativized to an observation stream, item 91 (`graph/nodes/item-91.md`, open).

*Assessment.* The design theorem's adviser needs less than item 103 asks. He explores one fixed
plan on a schedule from outside, and the three sequences that must be accurate (section 4) are
forecasts of what is then run. The timing constraint is the same one section 1 finds in
Theorem 4.3.8, and it is what the published theorems do not cover.

## 8. The items

- **109** (open): preservation of conditional self-trust for an inductor principal, asymptotic
  form. Bears on category II only.
- **111** (open): `Sequential.UnbiasedFromFeedback` from the library for the score sequence, with
  "the score enters the deductive process" and its latency as hypotheses. It is (L1) with no
  exploration, weight $1$.
- **176** (open): the hypotheses of Theorems 4.3.8, 4.5.10 and 4.8.16 verified for the setting of
  3 December: the deferral function and support; the encoding of outcomes, her states and his
  pay; whether sentences about his own choice are admissible; calibration derived from the
  theorem as a named hypothesis. Sections 1 and 2 above are that verification for the present
  setting, and its answer on the weighting is negative.
- **177** (open): an efficient forecaster calibrated under a discontinuous rule of choosing;
  prices hover at the discontinuity.
- **187** (open): (L1) to (L3) and (B4) for an inductor adviser, by sampled occasions, per lag,
  for losses settled late; its part (c) asks for the bounds "derived from a named hypothesis that
  is the conclusion of a published unbiasedness-from-feedback theorem, or the exact gap stated".
  No sentence of its Statement is contradicted by this reading. The gap is stated in section 9.
- **188** (open): publication passes (B1) at each episode under conditions on her response; the
  item itself says this is not implied by both parties being inductors.
- **189** (open): publication estimated above the reference plan on a recurring class, the
  realised form or the separating instance, and the asymptotic variant.
- **190** (open): a one-off event by certificates, without a law of the world; "not derived from
  logical induction".
- **91** (open, not in the dispatch's list): logical induction relativized to an observation
  stream, with inductor, traders and process computable relative to it.

## 9. The gap, and the lemma that would close it

*Assessment throughout; a sketch. Its smallest form (one condition family, a binary target,
settled before the next forecast day) is proved in
`lean/Workspace/Deference/Contrib/CalledOffBet.lean`; `CURRENT.md` reads the four points below
against that proof.*

The published theorems and the library test a forecast on days selected by a weighting his
traders compute when the forecast is made. The design theorem needs a forecast tested on
occasions that are selected *after* it is made, by a schedule he cannot compute then and by his
own discontinuous choice. The forecast that can be tested this way is a conditional price, and
the test is a called-off bet.

Let $\psi_k$ be the sentence "the intervention forecast is the one carried out at episode $k$"
(for (L3): $k$ is an R-start; for (L2): $k$ is an A-start and the plan proposed is $x$; for
(L1): the plan executed at $k$ is $x$), and $\phi_k$ a threshold sentence of the settled
quantity. On his forecast day $d_k$ put
$c_k=\mathbb P_{d_k}(\phi_k\wedge\psi_k)/\mathbb P_{d_k}(\psi_k)$, capped as in Definition 4.7.1.
A trader who on day $d_k$ buys $\beta_k$ shares of $\phi_k\wedge\psi_k$ and sells $\beta_kc_k$
shares of $\psi_k$ pays nothing when the ratio is uncapped, and holds
$\beta_k\,\mathbf 1_{\psi_k}(\mathbf 1_{\phi_k}-c_k)$ in every world: nothing where the
intervention is not carried out, and the forecast error where it is. Staking a fixed fraction
$\varepsilon$ of settled wealth, its log-wealth is at least
$\varepsilon\sum_k\mathbf 1_{\psi_k}\bigl((\mathbf 1_{\phi_k}-c_k)-\varepsilon\bigr)-C$: the
second-order term is also zero off the realised occasions, which is why the bound is normalised
by the number of realised occasions and not by the number of episodes. If the average of
$\mathbf 1_{\phi}-c$ over realised occasions exceeded $3\varepsilon$ infinitely often while their
number diverges, the trader's worth would be unbounded; the reverse trade gives the other sign.
The trader does not predict $\psi_k$: it bets at every candidate episode. Mutually exclusive
conditions (one per plan of a bounded menu) are bet on together, and exactly one is realised.

What the sketch needs, each a point to check: (a) the trader computes, or reads, each realised
$\psi_k$ and settled value within a bounded number of episodes, so that its wealth is a feature
it can emit and the positions unsettled at any time are boundedly many (stake
$\varepsilon/(B+1)$ of settled wealth for at most $B$ open positions); (b) the deductive process
contains those facts by then, so that the wealth it counts is its worth in every plausible
world; (c) the trade size is a continuous function of prices where $\mathbb P_{d_k}(\psi_k)$ is
near $0$, by clamping the denominator at a summable sequence, which costs the buying side at most
the clamp at each episode; in the capped case the selling side's cost has the favourable sign
and the buying side's does not, so the buying side is scaled by a continuous gate that is $1$
where the ratio is uncapped and bounds its cost by twice the clamp; (d) a $[0,1]$-valued quantity
through its thresholds on a mesh $1/m_k\to0$.

In the library's terms the statement is about one explicit `Trader` built from the recorded
sequences and concludes the bias bound from `¬ Tr.Exploits P DP`. `Trader` and `Exploits` are
defined with no computability, so the statement does not need `IsLogicalInductor`; that
hypothesis is discharged by `IsLogicalInductor.noExploit` when the recorded sequences are e.c.,
and by the relativized criterion of item 91 when they are read from a stream.

## 10. Summary table

| | nearest existing theorem | what it lacks | what closing the gap takes (assessment) |
|---|---|---|---|
| (L1) | paper Theorem 4.8.16; library `luv_wubexp_ofComputation_unconditional`; `Sequential.UnbiasedFromFeedback` is the assumed form | the estimate tested is "of the plan he proposes", selected by a discontinuous function of prices, on the episodes where it runs, which the schedule fixes after he forecasts: not a generable weighting. The score must be computed by a program by the next supported day | **a new lemma of known shape**: section 9 with $\psi$ = "plan $x$ is executed at $k$", one family per plan of a bounded menu; allowance $\theta=0$. With a schedule and score computable when he forecasts, a restatement of 4.8.16 at weight $1$ (item 111) |
| (L2) | the same | the weighting "A-start at $k$ and his proposal is $x$" is fixed after the forecast; the loss at lag $s$ settles $s$ episodes and a delay later, so supported days overlap unsettled ones | **a new lemma of known shape**: section 9 with a bounded number of open positions; $\xi_i=0$ |
| (L3) | the same | the weighting "R-start at $k$" is fixed after the forecast; the forecast is of an intervention he does not choose | **a new lemma of known shape**: section 9 with $\psi$ = "R-start at $k$"; $\zeta_i=0$. This is the forecast section 6 of the statement shows he could otherwise leave wrong |
| (B4) | paper Definition 4.4.1 (the property, as a hypothesis); `STATEMENT.md` §7.1's construction under a probability law, on paper | no theorem derives it from the criterion; it is a property of the split between the kinds of start relative to his reference forecasts | **a new lemma of known shape** for a coin drawn outside his deductive process: a strong law for bounded forecasts fixed before a fair independent split, almost surely over the coin. For a schedule computed inside his deductive process: **not possible as posed** without a hardness assumption relative to his trader class, which weakens as he grows stronger |
| publication admissible | `DesignTheorem.Useful.u0`, `u2`, `mixture` (item 188's sufficient conditions on her response, for one coordinate) | (B1) is an inequality between two of his conditional forecasts at each episode. His forecast for publishing is tested only where he publishes, so nothing constrains it before he has. In fact, on average: no argument found shows her loss when she reads his price to be at most her loss under the reference plan; given the next row it reduces to his published price being at least as accurate as her price under the reference plan, which the inclusion of trader classes is not shown to give | **a new idea** for the comparison of the two regimes (representation §5, P2 and P3); and a design decision, whether publishing may be tried under a tolerance on a vanishing share of sampled starts (representation §3, choice (b)). The per-episode form stays not implied, as item 188 says |
| publication useful | paper Theorem 4.3.8, on her side; `FaithfulAcceleration.weight_not_divergent`; the notes' faithful acceleration (v6 §5.9) | her traders must read his published price, a recorded fact that is not efficiently computable for her: outside the paper's framework, where traders see prices only (item 91). `weight_not_divergent` assumes his calibration across the two markets (`hbias`) and `EfficientlyComputable` of her trader, for one fixed sentence, and concludes bounded mass of one kind of disagreement | **a restatement** of 4.3.8 relative to the record, the weighting a continuous gate of the gap between his published price and hers, computable when she forecasts: her loss on published questions is in the long run at most his published price's (representation §5, P1), whatever he is. That she gains against a silent reference plan on questions hard for her and easy for him (P4): **a new lemma of known shape** |
| capability-uniformity | none stated; paper §7.3 on trader classes | no theorem is stated relative to a class | for (L1) to (L3): **a restatement**: the lemma of section 9 is forced by fixed polynomial-time traders, so it holds for every inductor against a class containing them, with no factor in the class. For (B4): holds for an outside coin, fails as posed for an inside schedule. For rates: **not possible as posed**; the paper's Proposition 5.5.1, and the day from which an average is within $\gamma$ may depend on him |
