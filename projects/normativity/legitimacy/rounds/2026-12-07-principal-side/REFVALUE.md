# Her judgment under the reference plan: a long-run bound on what any rule of hers could gain over acting on her report

**Standing.** A design on paper; proofs here, checked by no machine (`run.py` recomputes every exact
number and tests the pointwise bounds on finite grids); outside review 71 read the version before
this one (`REVIEWS.md`); this version is unread; `ci-only`; names provisional. The pointwise
inequalities, the facts about projection and regularisation, and every step from the hypothesis (N)
to a conclusion assume nothing of her: (N) is a property of a price sequence, stated as a
hypothesis. Only the step from her being a market to (N), through membership and Theorem C, is
**category II** (`../2026-12-05-two-inductor-representation/REPRESENTATION.md` §1), the idealisation
of ruling 2 of 2026-12-07.

**In plain words.** The question is whether acting on her report under the reference plan can be
beaten, in the long run, by a rule she could have run herself from what she had at the time. The
main form: her price is rounded at random to one of the two adjacent grid points, with
probabilities that keep its mean. Then no rule of a declared class beats the decision taken on that
report by more than `H/(4G)`, a quarter of the largest switch size over the grid count, for the
mixture's utility and, almost surely, for the realised acts when the rounding coin is independent of
the answer (§3). One who can use her exact price instead gets an error equal to the smoothing of a
continuous response, which can be taken to zero (§4). A deterministic grid report is a remark: it
carries a margin term that cannot be dropped where the answer may depend on her price (§5). "What
she had" means her record, earlier prices and continuous functions of the day's prices (§6). The
hypothesis is that her market is not exploited by one explicit trader per rule and decision
problem; that a logical inductor's class contains them is a **target** (§12). Nothing here is about
a single occasion, her own expectation of her later judgments (§13), her say, or her values.

**Notation.** Episodes `k`; question `Z_k` with answer `y_k ∈ {0,1}` settled in her stage within
`ℓ` episodes; her **reading day** `ρ_k` (`TWOINDUCTOR.md` writes it `r_k` and her price `p_k`;
here her price is `r_k := ℍ_{ρ_k}(Z_k)` and her report `p_k`). Grid `j/G`; for `r` in the cell
`[j/G, (j+1)/G]`, `p_lo = j/G`, `p_hi = (j+1)/G`, `w_lo(r) = G(p_hi − r)`, `w_hi(r) = G(r − p_lo)`.
Acts: a finite set `A`; `u(a, y)` rational; `D_y := max_a u(a,y) − min_a u(a,y)`. For acts or
mixtures: `Δ_y(a; b) := u(a,y) − u(b,y)`, `h(a; b) := Δ_1(a; b) − Δ_0(a; b)`. A **selector**
`a*_k(p)` best-responds to `p` at each grid point and may read her observation (§9). A **rule** `δ_k`
is an act or mixture chosen from her observation (§6), its utility the expected one. A **sample**
`𝒮`: an infinite set of episodes whose membership is a literal in her stage by day `ρ_k`;
`⟨·⟩_n` averages over `𝒮 ∩ [0,n)`; `N(n) := |𝒮 ∩ [0,n)|`. For a decision `d_k` taken on her
judgment, `ε_R(u, δ; d) := limsup_n (⟨u(δ_k,y_k)⟩_n − ⟨u(d_k,y_k)⟩_n)_+`.

## 1. What is available

From `../2026-12-05-two-inductor-representation/`; Lean names under `lean/Workspace/Deference/Contrib/`.
- **The coupled pair** (`TWOINDUCTOR.md` §1, Theorem C; *paper*): along admissible generated
  records no trader of the class `𝒞_E` of `EXISTENCE.md` (D2) exploits her market (E1′ (a)).
  **Used** as the source of (N), given membership.
- **The account layer** (*Lean*): `TwoInductor.Quest.Hyp.stake_sum_le`: for a stake `C_k`, a feature
  of rank `≤ ρ_k` in `[−1, 1]`, if none of the `ℓ+1` accounts at fraction `ε ≤ 1/6` exploits her
  market, `ε Σ_{k<n} C_k(y_k − r_k) ≤ B_ε + 4ε² M_μ(n)`; with `WeightedBet.SubLin.of_eps`,
  `WeightedBet.SubLin.avg`: `limsup ⟨C(y − r)⟩ ≤ 0`. **One sign and a sequence of fractions
  `ε_j → 0` suffice**: `⟨C(y−r)⟩_n ≤ B_ε/(ε N(n)) + 4ε`. Both signs are needed only in §9.
- **Reception, P1** (*Lean*, `Quest.Hyp.P1`) and its gated traders (stake `(q_k − r_k)_±`): used in
  §§5, 7; the stake `b − r` of §5 is a gated trader with `q_k :≡ b`.
- **The weighted lemma** (`USEFULNESS.md` §4A, *Lean* `WeightedBet.weighted_unbiased`): not used;
  every bet here is on `Z_k` at her price with a gate in her stage, so no label condition arises.
- **Thin legitimacy's value clause** (*Lean*, `ThinLegitimacy.value_of_correct_sufficient`): the
  finite, prior-based model of what is proved here in the long run without a prior.

## 2. The pointwise inequality

**Lemma 1** *(paper)*. If `a` is a best response to `p` against `δ`, that is
`Δ_0(δ; a) + p h(δ; a) ≤ 0`, then with `h := h(δ; a)`, for `y ∈ {0,1}` and any real `r`,
`u(δ,y) − u(a,y) ≤ h(y − r) + |h||r − p|`, and `|h| ≤ D_0 + D_1`.

*Proof.* `Δ_y = Δ_0 + y h`, so `Δ_y = (Δ_0 + p h) + h(y − r) + h(r − p)`; and
`|h| ≤ |Δ_1| + |Δ_0| ≤ D_1 + D_0`. □ Used of `a`: best response at `p` against `δ_k`, nothing else;
mixtures are covered (`Δ`, `h` are affine). **Degenerate cases.** If `D_0 + D_1 = 0` every act has
the same utility at each answer, every `ε_R` is `0`, and the normalised stake below is set to `0`.
If `h = 0` the inequality reads `Δ_y ≤ 0`, and the comparison stake is `0` on that occasion.

The **comparison stake** of a decision `d_k(r)` (a mixture depending on the day's price) is
`c_k(r) := 𝟙_𝒮(k) h(δ_k; d_k(r))/(D_0 + D_1) ∈ [−1, 1]`; it is a trader's stake only if it is a
feature, continuous in the day's prices (`EXISTENCE.md` §1). **(N) for `d`**: no account of one
sign, at the `ℓ+1` settlement accounts and a sequence of rational fractions `ε_j ↓ 0`, of the stake
`c` exploits her market; by §1 it gives `limsup ⟨c(y − r)⟩ ≤ 0`. **(R)**: `Quest.Hyp` along her
stages (prices in `[0,1]`; every world consistent with her stage of day `ρ_{k+ℓ+1}` gives `Z_k` the
value `y_k`; every stage consistent). **(S)**: the sample as above.

## 3. The main theorem: the randomised report

Her report is drawn from `{p_lo, p_hi}` with probabilities `w_lo(r_k)`, `w_hi(r_k)` (at a grid point
one weight is `1`). The decision taken on it is `a*_k(p_k)`; its **mixture** is
`σ_k(r) := w_lo(r) a*_k(p_lo) + w_hi(r) a*_k(p_hi)`. Write `a_lo, a_hi` for the two acts and
`H_j := h(a_hi; a_lo) ∈ [0, D_0 + D_1]` (best response at both ends), `H := sup_{k,j} H_j`.

**Lemma 2** *(paper)*. `u(δ,y) − u(σ(r),y) ≤ h(δ; σ(r))(y − r) + G(p_hi − r)(r − p_lo) H_j`, and
`G(p_hi − r)(r − p_lo) ≤ 1/(4G)`. `h(δ_k; σ_k(r))` is continuous and piecewise affine in `r`.

*Proof.* `Δ_y(δ; σ) = Σ_a w_a (Δ_0 + p_a h_a) + Σ_a w_a h_a (r − p_a) + h(δ; σ)(y − r)`; the first
sum is `≤ 0`; `w_lo(r − p_lo) = −w_hi(r − p_hi) = G(p_hi − r)(r − p_lo)`, so the second is that
factor times `h(δ;a_lo) − h(δ;a_hi) = H_j`. At a grid point both one-sided weights agree. □

**Theorem R (mixture)** *(paper; sequence level)*. Under (R), (S) and (N) for `σ`: for every covered
`u` and every `δ ∈ 𝒞` (§6), `ε_R(u, δ; σ) ≤ H/(4G) ≤ (D_0 + D_1)/(4G)`.

*Proof.* Average Lemma 2 over `𝒮 ∩ [0,n)`; (N) gives `limsup ⟨c(y−r)⟩ ≤ 0`; limsup is subadditive
and `(·)_+` monotone. □ Covered: finite `A`, rational utilities, consequences a function of `y_k`.

**Theorem R′ (realised acts)** *(paper)*. On a probability space carrying the outside inputs, let
`ℱ_k^−` be everything generated before the report draw of episode `k`. It determines `r_k`, the
weights, `a*_k` at the grid points, `δ_k` and `𝟙_𝒮(k)`; and, by settlement within `ℓ` and the
draw being recorded, `y_j` and `p_j` for every `j ≤ k − ℓ − 1`. **Condition (RC)**: conditional on
`ℱ_k^−` and `y_k`, `p_k = p_hi` with probability `w_hi(r_k)`. Under Theorem R's hypotheses and (RC),
almost surely `⟨u(a*_k(p_k), y_k)⟩_n − ⟨u(σ_k(r_k), y_k)⟩_n → 0`, so the realised `ε_R(u, δ; a*(p))`
equals the mixture's and is at most `H/(4G)`.

*Proof.* `X_k := u(a*_k(p_k), y_k) − u(σ_k(r_k), y_k)`; `|X_k| ≤ D := max(D_0, D_1)`, and by (RC)
`E[X_k | ℱ_k^−, y_k] = 0`, hence `E[X_k | ℱ_k^−] = 0`. Fix a residue `c` mod `ℓ+1` and list its
episodes `k_i = c + i(ℓ+1)`. Put `𝒢_i := ℱ^−_{k_{i+1}}`, `Y_i := 𝟙_𝒮(k_i) X_{k_i}`, and `N^c_i` the
number of sampled `k_{i'}`, `i' ≤ i`. Then `Y_i` is `𝒢_i`-measurable (`k_i ≤ k_{i+1} − ℓ − 1`),
`𝟙_𝒮(k_i)` and `N^c_i` are `𝒢_{i−1}`-measurable, and `E[Y_i | 𝒢_{i−1}] = 0`. The martingale
`Σ_i Y_i/(1 + N^c_i)` has `Σ_i E[Y_i²/(1+N^c_i)²] ≤ D² Σ_{j≥1} j^{−2} < ∞`, so it converges almost
surely; by Kronecker's lemma (weights `1 + N^c_i`, non-decreasing), on `{N^c → ∞}`,
`Σ_{i' ≤ i} Y_{i'}/N^c_i → 0`. Over all `n`: `Σ_{k<n, k∈𝒮} X_k = Σ_c Σ_{class c} Y`. Classes with
`N^c → ∞` contribute `o(N(n))`, since `N^c(n) ≤ N(n)`; classes with finitely many sampled episodes contribute a
bounded sum, `o(N(n))` since `N(n) → ∞`. Divide by `N(n)`. □

**(RC) is needed** *(exact)*. `u = 𝟙[a = y]`, `G = 1`, `r_k ≡ 1/2`, `a*(0) = 0`, `a*(1) = 1`, and
the answer entered after the draw as `y_k := 1 − a*(p_k)`: mixture utility `1/2`, realised `0`.
With `G = 2`, `r_k ≡ 1/3` (calibrated: `y_k = 1` exactly when the draw gives `0`, with probability
`w_lo = 1/3`) and the tie at `1/2` broken to `1`: the fixed act `0` earns `2/3` realised against
`0`, above `H/(4G) = 1/4`; against the mixture (`4/9`) it gains `2/9 ≤ 1/4`.

## 4. The form for her exact price: a continuous response

**Proposition C** *(paper)*. Let `σ_k(r)` be a mixture, continuous in `r`, with
`Σ_y r(y) u(σ_k(r), y) ≥ max_a Σ_y r(y) u(a, y) − η_k` (`r(1) = r`). Then
`u(δ_k, y_k) − u(σ_k(r_k), y_k) ≤ η_k + h(δ_k; σ_k(r_k))(y_k − r_k)`; the stake
`h(δ_k; σ_k(r))/(D_0+D_1)` is continuous with no repair; under (R), (S), (N) for `σ`:
`ε_R(u, δ; σ) ≤ limsup ⟨η⟩_n`.

*Proof.* `Δ_y(δ;σ) = (Δ_0 + r h) + h(y − r)`, and `Δ_0 + r h` is the `r`-expected advantage of `δ`
over `σ(r)`, at most `η_k`. Average and apply (N). □

**An explicit response: quadratic regularisation** *(paper)*. With `v_a(r) := (1 − r)u(a,0) + r u(a,1)`,
`σ_θ(r) := argmax_{π ∈ Δ(A)} Σ_a π_a v_a(r) − (θ/2) Σ_a π_a²`, `θ > 0`.
- *Unique*: the objective is strictly concave on a compact convex set. Completing the square, it is
  `−(θ/2)‖π − v(r)/θ‖² + const`, so `σ_θ(r) = Proj_Δ(v(r)/θ)`, the Euclidean projection.
- *Continuous*: projection onto a closed convex set is 1-Lipschitz and `v` is affine, so
  `‖σ_θ(r) − σ_θ(r′)‖₂ ≤ |r − r′| ‖u(·,1) − u(·,0)‖₂/θ`.
- *Within `θ/2` of best*: comparing with the vertex at a best act `a⁺`,
  `Σ σ v ≥ v_{a⁺} − (θ/2)(1 − ‖σ‖²) ≥ max_a v_a − θ/2`.
- *As a feature*: with `x = v(r)/θ`, `σ_a = max(0, x_a − τ)` and
  `τ = max_{∅ ≠ S ⊆ A} (Σ_{a∈S} x_a − 1)/|S|` (each `S` gives `Σ_S (x_a − τ*) ≤ 1`; the support
  attains it). Maxima and sums of affine functions of the price of `Z_k`: piecewise affine, a
  feature of rank `ρ_k` with `O(2^{|A|}|A|)` nodes for a fixed finite `A`.

So with rational `θ_k → 0`, `ε_R(u, δ; σ_θ) ≤ limsup ⟨θ/2⟩ = 0`. **What the one deferring needs**: her
price `r_k`, or the mixture `σ_θ(r_k)` computed by someone who has it; a grid report does not
determine either. An act drawn from the mixture needs (RC) for that draw, as in Theorem R′.

## 5. The deterministic report: a remark

Kept for an interface that forces a single grid report `p_k = round_G(r_k)` (midpoints rounded up
here). A **switch point** is a cell midpoint `b = (j+½)/G` with `a*_k(p_lo) ≠ a*_k(p_hi)`; there
`h(δ_k; a*_k(round_G(r)))` jumps, and its stake is no feature.

**Repair A** *(paper)*. Interpolate the stake linearly across `[b − m, b + m]`, `0 < m < 1/(2G)`:
`h^m_k(r) := h(δ_k; a*_k(0)) + Σ_b λ_b(r)[h(δ_k; a_hi) − h(δ_k; a_lo)]`,
`λ_b(r) := max(0, min(1, (r − b + m)/(2m)))`. Off the margins it equals `h_k`; inside, the gap is
`λ H_j ≤ ½H_j` below `b` and `(1 − λ)H_j ≤ ½H_j` above. With Lemma 1 and `|r − p| ≤ 1/(2G)`:
`ε_R(u, δ; a*(p)) ≤ (D_0+D_1)/(2G) + ½ H φ_m`, `φ_m := limsup ⟨𝟙{dist(r_k, J_k) < m}⟩_n`.
A **tapered stake** (ramped to `0` in the margins) loses the whole `h_k(y_k − r_k)` there, so it costs
`(D_0 + D_1) φ_m`, not `H φ_m` *(exact)*: eleven acts `u(a_j, y) = 2x_j y − x_j²`, `x_j = j/10`,
`G = 10`; `δ = a_0`, price `19/20` reported `1`, `y = 0`: the gap is `1`, against `1/10 + 1/5` with
`H_j = 1/5`, and within `1/10 + 2`.

**Proposition N (the margin term cannot be dropped)** *(paper)*. A fresh atom `Z_k` each episode;
on day `ρ_k`, after her price, the record enters `y_k := 𝟙[r_k < b]`, `b = 11/20`, with `ℓ = 0`;
`𝒮` = all episodes; `G = 10`; the bet `u(bet, y) = y − 11/20`, `u(pass, ·) = 0`. Suppose her market
is not exploited by the accounts of the stakes `b − r` (one sign) and `±1`. Then:
1. `(b − r)(y − r) ≥ min(b, 1 − b)|r − b|`: for `r < b`, `y = 1` and `(b−r)(1−r) ≥ (b−r)(1−b)`; for
   `r ≥ b`, `y = 0` and `(r − b)r ≥ (r − b)b`. So `⟨|r − b|⟩ → 0`.
2. The constant stakes give `⟨y − r⟩ → 0`, so `⟨y⟩ → b`.
3. The selector passes at `1/2` and bets at `3/5`; with midpoints up it bets exactly when `r ≥ b`,
   that is exactly when `y = 0`. Its average is `−(11/20)⟨1 − y⟩ → −99/400`; passing always earns
   `0`: `ε_R(pass; a*(p)) = b(1 − b) = 99/400`, against the rounding term `1/20`.
4. For every `m > 0`, the share with `|r_k − b| ≥ m` is at most `⟨|r − b|⟩/m → 0`: `φ_m = 1`.

*What it settles*: where the answer may depend on her price, the deterministic report's bound needs
the margin term, and `φ_m` admits no bound below `1` for any margin, for a market unexploited by the
whole class (given membership of these three accounts, §12). *What it does not*: questions whose
answer cannot depend on her price; there the term's necessity is open. *The randomised report is
untouched*: `w_hi(r_k) → 1/2` in average, the mixture's average `⟨w_hi(y − 11/20)⟩ → 0`, and
(RC) holds because `y_k` is a function of `r_k`, fixed before the draw.

**Admissibility** *(paper)*. The world is admissible in the sense of `TWOINDUCTOR.md` §1: the record
rule of step 6 of day `ρ_k` is a total, single-valued function of what precedes it, her prices of that
day included, as that order allows (a comparison of her rational price with `11/20`); `Z_k` is fresh
and gets one literal, so no stage becomes inconsistent; and for the three families used, the true
literal of `Z_k` is in `D^H_{ρ_k + 1}` and its opposite in no stage, which is (R4). So Theorem C gives
non-exploitation by `𝒞_E` along this record. The stakes `b − r` and `±1` are P1's gated traders with
`q_k :≡ b`, `1`, `0` up to sign gating, and their membership is P1's representation lemma, unproved.

## 6. What is compared with what

**The class `𝒞`** (ruling 4): rules whose mixture is computed from her record, the ledger and her
earlier prices, and continuous functions of the prices of day `ρ_k`, in time polynomial in `ρ_k`;
so `h(δ_k; σ_k(r))` is a feature. Not arbitrary tests of the current price *(exact)*: in §5's world
the rule "bet iff `r_k < b`" knows the answer, earns `⟨(9/20)y⟩ → 99/400` and beats the selector
by `99/200`; its comparison stake jumps at `b`. The randomised report's mixture `σ_k(r)` is itself in
`𝒞`; the deterministic report's selector is not.

**The bound is for each fixed rule.** For each `δ` the limsup is at most the bound; the class is
countable, so the statements hold for all `δ` at once at sequence level and almost surely, but the
rate depends on `δ` (through `B_ε` of each account), and nothing is said of
`limsup_n sup_δ (⟨u(δ,y)⟩_n − ⟨u(d,y)⟩_n)`.

## 7. What he publishes

His published price `q_k` is a rational in her ledger before `ρ_k` at the publication episodes `𝒦`
(a ledger literal). The rule `δ^q_k :=` a best response to `q_k` is in `𝒞` when `q_k` is decoded in
time polynomial in `ρ_k`. **Corollary Q** *(paper)*: under Theorem R with `𝒮 = 𝒦`, acting on her
randomised report is not beaten, in the long-run average over `𝒦`, by acting on what he published,
by more than `H/(4G)`. Nothing is assumed of `q_k`. **Relation to P1**: with
`ℓ_t(x,y) := (1−t)𝟙{x ≤ t}` if `y = 1`, `t𝟙{x > t}` if `y = 0`, `∫_0^1 ℓ_t dt = (x−y)²/2`: P1 averages
decision regrets over bet thresholds and adds the disagreement `(q−p)²`; Corollary Q is per decision
and per rule. **Where his prices are accurate** (a consequence): if `⟨(q−y)²⟩^𝒦 → 0`, then
`⟨max_a u(a,y) − u(δ^q,y)⟩^𝒦 → 0` (Lemma 1 at `r = p = q`), so acting on her report comes within
`H/(4G)` of the value of knowing the answer.

## 8. Approximate deference

**Proposition 6** *(paper)*. If the one deferring takes a mixture `σ_k`, a known function of her
report and observation, within `η_k` of best at her report, the randomised form gives
`ε_R ≤ limsup ⟨η⟩ + H_σ/(4G)` (Lemma 2 with `Δ_0 + p h ≤ η`; `H_σ := sup |h(σ_hi; σ_lo)|`), the
deterministic form adds `(D_0+D_1)/(2G) + ½ H_σ φ^σ_m`. Linear in `η`. Proposition C is the
exact-price form, with `η` the only error.

## 9. Ties

**Proposition 7** *(paper)*. `τ`, `τ′` two selectors on the deterministic report differing only in tie
rules, `τ` reading her observation, `τ′` fixed; `T` the grid points where they can differ. Stake:
`𝟙_𝒮(k) h(τ′_k; τ_k) χ_k(r)/(D_0+D_1)`, with the sample gate in the stake and `χ_k` equal to `1` on
the rounding cells of `T` outside margin `m` and ramping to `0` at **every boundary of every such
cell**, so that it vanishes wherever `h(τ′_k; τ_k)` can change. If no account of either sign exploits
her market,
`limsup |⟨u(τ′,y) − u(τ,y)⟩_n| ≤ (D_0+D_1)(limsup ⟨|r − p| 𝟙{p ∈ T}⟩_n + φ^T_m)`.
*Proof.* On `p_k ∈ T` both acts are best at `p_k`, so the difference is `h(y − r) + h(r − p)`; else
`0`. Replace `h𝟙{p∈T}` by `hχ`, at cost `|h|` on the margins; apply §1 with each sign. □
*Instance* (exact): a bet at `1/2`, `G = 2`, `r_k ≡ 3/10` (report `1/2`, a tie; `1/20` from the cell
boundary `1/4`), answers of period 20 with ones at `0, …, 5`: `τ` betting at even episodes loses
`1/10` against never betting, "always bet" loses `1/5`; the bound is `1/5`. The loss is rounding.
Under the randomised report a tie at a grid point has weight `1` only at that point, and ties matter
on a set of prices of measure zero in each cell.

## 10. Several answers

Answers `y ∈ Y`, `|Y| = K`; her atom prices `r(y) ∈ [0,1]`, not assumed to sum to one;
`D_max := max_y D_y`; `g(y) := u(δ,y) − u(a,y)`.

**Projection** *(paper)*. `π := Proj_Δ(r)`. For `r ≥ 0`: if `Σ r ≥ 1` then `τ ≥ 0`, `π ≤ r`
coordinatewise and `‖r − π‖₁ = Σ r − 1`; if `Σ r < 1` then `τ < 0`, nothing is clipped,
`π = r − τ𝟙` and `‖r − π‖₁ = 1 − Σ r`. So `‖r − π‖₁ = |Σ_y r(y) − 1|`.

**Proposition 8** *(paper)*. If `a` is best at a probability vector `p` against `δ`,
`g(y_k) ≤ Σ_y g(y)(𝟙{y_k = y} − r(y)) + D_max |Σ_y r(y) − 1| + Σ_y D_y |π(y) − p(y)|`.
*Proof.* `g(y_k) = Σ g(y)(𝟙{y_k=y} − r(y)) + Σ g(y)(r(y) − π(y)) + Σ g(y)(π(y) − p(y)) + Σ g(y)p(y)`;
the last is `≤ 0`, the second at most `max|g| ‖r − π‖₁`. □ The first term is the gain of positions
`g(y)` in each atom; with (R) for each atom, §1 applies atom by atom. **The incoherence error is
driven to zero** by the traders holding `(1 − Σ_y r(y))/K` shares of every atom: exactly one atom
pays, so each gains `(1 − Σ r)²/K ≥ 0`, and non-exploitation gives `⟨(1 − Σ r)²⟩ → 0`, hence
`⟨|1 − Σ r|⟩ → 0`. *Instance* `r = (1, 1)`: `π = (1/2, 1/2)`; no probability vector is within `1/G`
of `r` in every coordinate (`Σ_y |r(y) − p(y)| ≥ 1`), so a rounding term without the projection
fails for incoherent prices, and the incoherence error here is `D_max`.

**Deterministic rounding** of `π` (largest remainder, each coordinate within `1/G`) gives the
rounding term `Σ_y D_y/G` and a margin cost as in Repair A over a partition of unity of the cells.
**The randomised form** *(paper)*. In cumulative coordinates `c_j = G Σ_{i≤j} π(i)`, `j < K`, the
Kuhn (Freudenthal) triangulation of `{0 ≤ c_1 ≤ … ≤ c_{K−1} ≤ G}` has the simplex grid as vertices;
the barycentric weight of a vertex `v` is the hat function
`max(0, 1 − max(0, max_j z_j) + min(0, min_j z_j))`, `z = c − v`: a feature, continuous in `r`,
weights summing to `1` with mean `π` and support on vertices with each coordinate within `2/G` of
`π`. Draw the report from these weights. The mixture `σ = Σ_v w_v a*(v)` satisfies
`g_σ(y_k) ≤ Σ_y g_σ(y)(𝟙{y_k=y} − r(y)) + D_max|Σ r − 1| + 2Σ_y D_y/G`: subtract from
`Σ_v w_v g_v·(π − v)` the term `g_{v₀}·Σ_v w_v(π − v) = 0` and use `|g_v(y) − g_{v₀}(y)| ≤ D_y`.
No margin; the constant is crude. The realised form needs (RC) for this draw.
**Costs**: `d` binary questions need `2^d` joint atoms; the simplex grid has
`C(G + K − 1, K − 1)` points (`286` for `K = 4`, `G = 10`). Her side does not need the restriction to
one binary question; it needs prices on, and settlement of, every atom.

## 11. Exact instances

**(i) A principal who is exploited.** `u = 𝟙[a = y]`; `y_k = 1` iff `k` even, in her stage before
`ρ_k`; `r_k = p_k = 0`; `δ_k := y_k` from the record: `ε_R = 1/2`. The comparison trader buys one
share at price `0` on every even episode, gains `1` each time, never loses: it exploits her.
**(ii) The rounding term.** A bet at `11/20`, `r_k ≡ 3/5` accurate, `G = 2`. Deterministic report
`1/2`, pass: `ε_R(bet) = 1/20` (the term `1/4` is not attained; `r = 3/4 − m` gives `1/4 − m`).
Randomised: the bet is taken with probability `w_hi = 1/5`; `ε_R(bet; σ) = (4/5)(1/20) = 1/25`,
within Lemma 2's `2/25` and `H/(4G) = 1/8`.
**(iii) Class relativity.** `𝒞` := fixed acts; `r_k ≡ 1/2`, `y_k = 1` iff `k` even, `u = 𝟙[a=y]`,
`G` even, `a*(1/2) = 0`; **`ℓ = 0`, one account** (with `ℓ + 1` even, the account of even episodes
gains `c/2` at each of its occasions and exploits her). Each comparison stake is a constant `c`, and
the partial sums of `c(y_k − 1/2)` alternate between `c/2` and `0`: unexploited by the family of `𝒞`,
`ε_R = 0` on `𝒞`; the parity rule, outside `𝒞`, has `ε_R = 1/2`.

## 12. Membership as a compiler (target)

**Target M.** One machine that maps a declaration (a covered `u` with rational entries, a rule `δ`
given as a clocked program on her observation, a selector, a sample literal, `G`, the report form, a
rational fraction `ε`, an account `j ≤ ℓ`, a sign) to an index in `𝒞_E` whose trader, on every
admissible record, is the comparison account. It must produce: the decoding of reading days and the
sentence of `Z_k` (`EXISTENCE.md` (R1), (R3)); the sample gate and the rule's inputs read from her
stage through queries, with (R4) for their literals; her earlier prices, as price leaves of earlier
days; the rule's continuous dependence on the day's prices, as a feature; the stake `h(δ_k;σ_k(r))/(D_0+D_1)`
(`O(G)` nodes for the randomised report, `O(2^{|A|}|A|)` for §4); the `ℓ+1` accounts with their
settled wealth (S2), (S3); encodings of the rationals; rank `≤ ρ_k`; size and time polynomial in
`ρ_k`. **What Proposition 4 already covers**: the account structure, the day decoding, sentence
computation, reading stage literals, the rank argument and the polynomial bounds for unit lists of
the `TBet` form. **Not covered**: a stake coefficient that is a feature of the day's price (the
representation lemma P1 already needs); reading earlier prices (Proposition 4's machine asks no
price); a rule given as a program, run inside the emitter within the clock; uniformity in the
declaration. Not claimed.

## 13. By her own lights (target)

Not shown. **The lemma needed**: for the comparison stakes, her current expectation of the future
comparison gain is asymptotically non-positive, `ℰ_n[c_k(Z_k − ℍ_{ρ_k}(Z_k))] ≤ o(1)` for `n < ρ_k`,
in the sense of a logical inductor's expectations (Garrabrant, Benson-Tilsen, Critch, Soares and
Taylor, *Logical Induction*, 2016, whose self-trust properties are the nearest; whether they give
this is not checked). **"No expected net update" is not enough** *(exact)*: today her later price is
`1/4` or `3/4`, each with probability `1/2`, and the answer is `1` exactly when it is `1/4`. Her
expected later price is `1/2`, her price today. For `u = 𝟙[a = y]` acting on the later price is
always wrong (expected utility `0`), a fixed act earns `1/2`, and the comparison gain she expects is
`h(1;0)(1 − 1/4)/2 = 3/4 > 0`.

## 14. The strongest true sentence

Given membership, admissible generation, (RC), and a sample `𝒮` recognisable to her trader at
reading time: **on `𝒮`, whatever plans ran (his included), acting on her randomised report is
beaten by no rule of `𝒞` by more than `H/(4G)` in the long-run average, almost surely for the
realised acts.** Theorem R reads only her market along her stages; it holds on the A-starts as on
the R-starts, wherever either is recognisable. With the merged preservation result
(`../2026-12-07-composition/TRUST.md` Proposition T4) and `𝒮` the R-starts, the comparison of her
decisions under his plans with a rule of `𝒞` under the reference plan carries `κ_q(u)ᾱ + H/(4G)`
(`FIT.md` §3). **What still separates it from ruling 1 of `PROMPT.md`**: the class is narrowed by
ruling 4 and to polynomial time; the guarantee is a long-run average on a sample, not each occasion;
it is observed frequency, not her own expectation (§13); membership is a target; it is for the
randomised report or her exact price, not a deterministic report; and it is relative to her class:
what neither she nor her rules can see, such as information he withheld, is preservation's
business, not this bound's.

## 15. What this does not give

Each with the nearest true statement.
- **Her own expectation of her later judgments**: the observed average is not beaten (§13).
- **A single occasion**: a long-run average over a sample her stage identifies.
- **A rule beyond `𝒞`** (instance (iii), §6): every rule of §6's class, once membership holds.
- **A question depending on what he publishes or on her report**: Theorems R and R′ hold for any
  admissible question meeting (R), (N) and, for realised acts, (RC); §5's world is such a question.
- **The deterministic report without its margin term**, where the answer may depend on her price (§5).
- **A principal who is not a market**: any price sequence meeting (N) is covered.
- **Her say**, **her evaluations and values**: not treated (ruling 3).

## 16. Inputs and standards

| input | who provides it | how one would know | what fails without it | why it can be asked |
|---|---|---|---|---|
| she is a market (idealisation) | ruling 2 | stated | (N) has no source | accepted by ruling 2; **no argument it is natural for a person** |
| (N), via membership | E1′, Theorem C, Target M | the compiler (**target**) | instance (i): `ε_R = 1/2` | E1′ covers every polynomial-time family at once |
| (R) settlement within `ℓ` | the record design | the record protocol | the trader is not paid | **a restriction of domain**: unbounded settlement is outside every statement |
| the randomised report and its coin | the reading protocol | declared | the margin term returns (§5) | a design choice, at no cost to the merged result (`FIT.md` §1) |
| (RC), the coin independent of the answer | **the environment** | that the answer is fixed before the draw, or moved by nothing after it | §3: `2/3` against `1/4` | holds where nothing reads the drawn report before settlement |
| covered `u` | the one deferring | declared | the bound speaks of another decision | what "bears on `Z_k`" means |
| `𝒞` | the declaration, ruling 4 | polynomial time; continuous in the day's prices | instance (iii); §6's test of the price | ruling 1 as narrowed |
| `𝒮` recognisable at reading time | the record design | a literal in her stage by `ρ_k`, through an efficient interface | an unrecognised sample cannot be gated | decisions are taken at known occasions; for the R-starts see `FIT.md` §2 |
| `a*` (or `σ`) known, computable | the one deferring | declared | `h` not computable | ruling 3 |
| a small margin, deterministic report | nobody | after the fact | Proposition N: `φ_m = 1` | **not improvable for an inductor** where the answer may depend on her price; avoided by §3 |

| standard | verdict | what decides it |
|---|---|---|
| the behaviour defined | yes | `ε_R`, ruling 1 as narrowed by ruling 4 |
| a decomposition | yes | Lemma 2: trading gain plus `H/(4G)`; Theorem R′ adds a martingale term |
| conditions more basic than the conclusion | partly | (N) is one hypothesis per `(u, δ)`, close kin to the conclusion; more basic only through E1′'s uniform coverage, given Target M |
| no condition quantifying over what he might do | yes | nothing in (R), (S), (N), (RC) mentions him |
| hypotheses defensible and not redundant | yes for (N), (RC), `𝒞`, the margin term; partly for (S) | instances (i), §3, (iii), §6, Proposition N; (S) for the R-starts depends on a record design (`FIT.md` §2) |
| approximations with a quantity someone can improve | yes | `G` (randomised), `θ_k → 0` (exact price), `η` |
| feasibility | on paper, conditional | Theorem C (*paper*); Target M |
| composition | partly | `FIT.md`: the randomised report keeps every statement of the merged result; the join needs the R-starts recognisable |
| honest scope | yes | §§13 to 15 |
