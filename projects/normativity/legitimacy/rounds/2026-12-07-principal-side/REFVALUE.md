# Her judgment under the reference plan: a long-run bound on what any rule of hers could gain over acting on her report

**Standing.** A design on paper; proofs here, checked by no machine (`run.py` recomputes the
instances and tests the pointwise bounds on finite grids); read by nobody outside; `ci-only`; names provisional. Every statement is **category II**
(`../2026-12-05-two-inductor-representation/REPRESENTATION.md` §1): it assumes she is a market,
an idealised principal (ruling 2 of 2026-12-07).

**In plain words.** The question is whether acting on her report under the reference plan can be
beaten, in the long run, by some rule she could have run herself from what she had at the time,
including what he published. The answer proved here at sequence level: no rule in a declared class
beats it by more than two error terms, a **rounding term** `(D_0+D_1)/(2G)` from reporting on a
grid and a **margin term** from her price sitting near a point where the selected act switches.
The second disappears if her report is rounded at random. The hypothesis is that her market is not
exploited by one explicit family of traders, one per rule and decision problem. That a logical
inductor's class contains that family (so that the hypothesis follows from her being an
inductor) is a **target**, not shown. Nothing here is about a single occasion, her own
expectation of her later judgments, her say, or her values (§10).

**Notation.** Episodes `k`; question `Z_k` with answer `y_k ∈ {0,1}` settled in her stage within
`ℓ` episodes; her **reading day** `ρ_k` (written `r_k` in `TWOINDUCTOR.md`, where her price is
`p_k`; here, following the dispatch, her price is `r_k := ℍ_{ρ_k}(Z_k)` and her report
`p_k := round_G(r_k)`, `|r_k − p_k| ≤ 1/(2G)`). Acts: a finite set `A`; `u(a, y)` rational;
`D_y := max_a u(a,y) − min_a u(a,y)`. For acts (or mixtures) `a, b`:
`Δ_y(a; b) := u(a,y) − u(b,y)`, `h(a; b) := Δ_1(a; b) − Δ_0(a; b)`. A **selector** `a*_k(p)`
best-responds to `p` at each grid point; it may depend on `k` and on her observation (tie rules,
§7). A **rule** `δ_k` is a function of her observation `(D^H_{≤ρ_k}, ℍ_{<ρ_k})` (her record, the
ledger, her earlier prices), possibly a mixture; it does not read the prices of day `ρ_k`. A
**sample** `𝒮`: an infinite set of episodes whose membership is a literal in her stage by day
`ρ_k`. `⟨·⟩_n` averages over `𝒮 ∩ [0,n)`.
`ε_R(u, δ) := limsup_n ( ⟨u(δ_k,y_k)⟩_n − ⟨u(a*_k(p_k),y_k)⟩_n )_+`.

## 1. What is available

All from `../2026-12-05-two-inductor-representation/`; Lean names are under
`lean/Workspace/Deference/Contrib/`.

- **The coupled pair** (`TWOINDUCTOR.md` §1, Theorem C; *paper*). The one-day delay makes each
  market's stage a function of earlier days' prices, so `EXISTENCE.md` Theorem E1′ (a) (*paper*)
  applies to her market: no trader of the clocked polynomial-time class `𝒞_E` of (D2) exploits it
  along her stages, for admissible generation rules. **Used**, as the source of the hypothesis.
- **Reception, P1** (`TWOINDUCTOR.md` §2; *Lean*, `TwoInductor.Quest.Hyp.P1`): over publication
  episodes `limsup ⟨(p−z)² − (q−z)² + (q−p)²⟩ ≤ 0`, nothing assumed of `q`. **Used** in §5 only.
- **The gated and known-answer traders** (*Lean*, `Quest.coef`, `Quest.NoExploit`; known-answer
  *paper*, average form `Quest.Hyp.knows`). **Used**: §3's trader is a gated trader with another
  stake; instance (i) is the known-answer trader.
- **The account layer.** `TwoInductor.Quest.Hyp.stake_sum_le` (*Lean*): for **any** stake
  `C_k`, a feature of rank `≤ ρ_k` with value in `[−1, 1]`, if none of the `ℓ+1` staking
  accounts at fraction `ε ≤ 1/6` exploits her market, then
  `ε Σ_{k<n} C_k(y_k − r_k) ≤ B + 4ε² M_μ(n)` for any mass `μ` bounding the squared gains; with
  `WeightedBet.SubLin.of_eps` and `WeightedBet.SubLin.avg` (*Lean*) this gives
  `limsup ⟨C(y−r)⟩ ≤ 0` over a sample of diverging count. **Used**: it is the lemma §3 needs.
- **The weighted lemma** (`USEFULNESS.md` §4A, Lemma W; *Lean*, `WeightedBet.weighted_unbiased`):
  called-off bets, weight in `[0, 1]`, label condition (LB, §4B). **Not used** (§3).
- **Thin legitimacy's value clause** (*Lean*, `ThinLegitimacy.value_of_correct_sufficient`): in a
  finite model, `Correct` and `Sufficient` give `Value`, best response to her credence at least as
  good by her prior as every rule on the reference. Theorem R is a long-run, prior-free analogue
  for a market: non-exploitation in place of `Correct`, a class in place of every rule.

## 2. The pointwise inequality

**Lemma 1** *(paper)*. If `a*` is a best response to `p` against the act `δ`, that is
`Δ_0(δ; a*) + p h(δ; a*) ≤ 0`, then with `h := h(δ; a*)`, for `y ∈ {0,1}` and any real `r`,
`u(δ,y) − u(a*,y) ≤ h(y − r) + |h||r − p|`, and `|h| ≤ D_0 + D_1`.

*Proof.* `Δ_y = Δ_0 + y h` for binary `y`. So
`Δ_y = (Δ_0 + p h) + h(y − r) + h(r − p) ≤ h(y − r) + |h||r − p|`. And
`|h| ≤ |Δ_1| + |Δ_0| ≤ D_1 + D_0`. □

**Used of `a*`:** only best response at `p` against `δ_k`; not uniqueness, a tie rule,
monotonicity, or one function for all `k`. Mixtures are covered (`Δ`, `h` are affine). **Sharper
form** (§9): with `δ` best at `r`, the expected regret is `h(r − t)`, `t` the indifference point.

## 3. The comparison trader, the continuity obstacle, and its repair

**The trader.** At `ρ_k`, for `k ∈ 𝒮`, hold `c_k := h_k/(D_0+D_1)` shares of `Z_k` bought at her
price `r_k`, settlement accounts and stake fractions as for the gated traders. Realised gain
`c_k(y_k − r_k)`, in `[−1,1]`. By Lemma 1 and `|r_k−p_k| ≤ 1/(2G)`,
`u(δ_k,y_k) − u(a*_k(p_k),y_k) ≤ (D_0+D_1) c_k(y_k − r_k) + (D_0+D_1)/(2G)`: a persistent
advantage of `δ` beyond the rounding term is a persistent positive average gain of this trader,
hence, at a small stake fraction, unbounded wealth from bounded-below holdings.

**The obstacle.** `h_k = h(δ_k; a*_k(round_G(r_k)))`. `δ_k` reads only the observation, so its
utilities are constants on day `ρ_k`; but `a*_k(round_G(r))` changes value where `r` crosses a
**switch point** `b ∈ J_k`, a rounding boundary `(j+½)/G` at which
`a*_k(j/G) ≠ a*_k((j+1)/G)`. There `h_k` jumps, and a trader's stake must be a feature, continuous
in the day's prices (`EXISTENCE.md` §1). `|J_k| ≤ G`.

**Repair A: interpolate the stake** *(paper)*. Fix a rational margin `0 < m < 1/(2G)`. At a
switch point `b` let `a_lo := a*_k(j/G)`, `a_hi := a*_k((j+1)/G)`,
`λ_b(r) := max(0, min(1, (r − b + m)/(2m)))`, and
`h^m_k(r) := h(δ_k; a*_k(0)) + Σ_{b∈J_k} λ_b(r) [h(δ_k; a_hi) − h(δ_k; a_lo)]`.
The sum telescopes: outside every margin `h^m_k(r_k) = h_k`. `h^m_k` is built from constants and
the price of `Z_k` by sum, product and max (`min(1,x) = −max(−1,−x)`), so it is a feature of rank
`ρ_k` with `O(G)` nodes, and `|h^m_k| ≤ D_0 + D_1` (a convex combination of two values of `h`).
Put `c_k := h^m_k(r_k)/(D_0+D_1)`. Inside the margin of `b`,
`|h_k − h^m_k| ≤ ½ H_b`, `H_b := h(a_hi; a_lo) = h(δ; a_lo) − h(δ; a_hi)`, and
`0 ≤ H_b ≤ D_0 + D_1`: best response at `j/G` and at `(j+1)/G` give
`Δ_0(a_hi;a_lo) + (j/G)H_b ≤ 0 ≤ Δ_0(a_hi;a_lo) + ((j+1)/G)H_b`. With `|y − r| ≤ 1`:

`u(δ_k,y_k) − u(a*_k(p_k),y_k) ≤ (D_0+D_1) c_k(y_k−r_k) + (D_0+D_1)/(2G) + ½ H 𝟙{dist(r_k, J_k) < m}`,

`H := sup_{k,b} H_b ≤ D_0 + D_1`. **Cost:** `½ H φ_m`, `φ_m := limsup_n ⟨𝟙{dist(r_k,J_k) < m}⟩_n`
(her price within `m` of a switch point). A **tapered stake** (ramp `h_k` to `0` there) costs `H φ_m`.

**Repair B: round at random** *(paper)*. If the report is drawn from the two grid points around
`r`, `p = j/G` with probability `w_lo = G((j+1)/G − r)` and `(j+1)/G` with probability
`w_hi = G(r − j/G)`, the selector applied to it is the mixture `σ_k = w_lo a_lo + w_hi a_hi`. Its
`h(δ_k; σ_k) = w_lo h(δ;a_lo) + w_hi h(δ;a_hi)` is continuous and piecewise linear in `r` (at a
grid point one weight is `1` from both sides): a feature, with no margin. And
`Δ_y(δ;σ) = Σ_a w_a(Δ_0 + p_a h_a) + Σ_a w_a h_a(r − p_a) + h(δ;σ)(y − r)`; the first sum is
`≤ 0`; since `w_lo(r − j/G) + w_hi(r − (j+1)/G) = 0`, the second equals
`G((j+1)/G − r)(r − j/G) H_b ≤ H_b/(4G)`. **Cost:** none for continuity, and the rounding term
halves: `H/(4G) ≤ (D_0+D_1)/(4G)`, for the mixture's utility. For realised acts the coin must be
independent of `y_k` given the past, and a strong law for bounded martingale differences
(`USEFULNESS.md` §4B, Lemma T, *paper*) would close the gap almost surely; not written out.

**Which lemma, and the weight's conditions.** `TwoInductor.Quest.Hyp.stake_sum_le` with
`C_k := 𝟙_𝒮(k) c_k`, `μ :≡ 𝟙_𝒮`, then `SubLin.of_eps` and `SubLin.avg`: the chain of
`Quest.Hyp.gain_subLin` and `Quest.Hyp.P1` with one sign and another stake. Conditions: `C_k` a
feature of rank `≤ ρ_k` (met: `δ_k`, `a*_k` at grid points and `𝟙_𝒮(k)` are constants from the
observation, `r_k` a price of day `ρ_k`); `|C_k| ≤ 1` (met; signed, unlike Lemma W's weight);
squared gain `≤ μ_k` (met); `Quest.Hyp`. **No label condition arises:** the bet is on `Z_k` at
her price, not called off, and `𝒮` is a literal of her stage. **No new lemma is needed at
sequence level**; one sign suffices here, both in §7.

## 4. The theorem

**Hypotheses.** (R) `Quest.Hyp` for her market along her stages: prices in `[0,1]`, every world
consistent with her stage of day `ρ_{k+ℓ+1}` gives `Z_k` the value `y_k`, every stage consistent.
(S) `𝒮` infinite, membership a literal of her stage by `ρ_k`. (N) For a declared class `𝒞` of
rules, every covered `u` (finite `A`, rational utilities, consequences a function of `y_k` alone),
every `δ ∈ 𝒞`, and the margin `m`: no staking account (`ℓ+1` accounts, both signs, rational
`ε ∈ (0, 1/6]`) of the stake `𝟙_𝒮 c` of Repair A exploits her market. The grid `G`; the margin
`m < 1/(2G)`.

**Theorem R** *(paper; at sequence level from the consequence of (N))*. Under (R), (S), (N): for
every covered `u` and every `δ ∈ 𝒞`,

`ε_R(u, δ) ≤ (D_0+D_1)/(2G) + ½ H φ_m ≤ (D_0+D_1)(1/(2G) + ½ φ_m)`.

With the randomised report of Repair B and (N) for its stake, for the mixture's utility:
`ε_R(u, δ) ≤ H/(4G)`.

*In words:* no rule of the class, run from everything she had at the reading occasion including
what he published, does better on a decision her judgment bears on than acting on her report,
in the long-run average over the sampled occasions, except by the cost of the grid and, with a
deterministic report, the share of occasions on which her price sits near a switch of the selected
act.

*Proof.* (N) and §3's chain give `limsup ⟨c(y − r)⟩_n ≤ 0`; average Repair A's (or B's) pointwise
bound over `𝒮 ∩ [0,n)`, using subadditivity of limsup and monotonicity of `(·)_+`. □

**Proved and target.** *On this page:* Lemma 1, both repairs, Theorem R from the consequence
`limsup ⟨c(y−r)⟩ ≤ 0`. *Kernel-checked pieces:* (N) to that consequence (`stake_sum_le`,
`SubLin.of_eps`, `SubLin.avg`; not assembled as one declaration). *Target:* **membership** of
each comparison trader in E1′'s class `𝒞_E` at her clocks, so that (N) follows from Theorem C:
`EXISTENCE.md` Proposition 4's emitter with the stake `𝟙_𝒮 c`, needing (R1), (R3), (R4) for her
questions and reading days, `𝒮` decidable from her stage, `u`, `G`, `m` fixed rationals, and
`a*_k` at the grid points and `δ_k` computable from her observation in time polynomial in `ρ_k`.
**So `𝒞` is restricted to rules computable from her observation in time polynomial in the reading
day**, and so are record-reading selectors. The family over all rational `u`, such `δ` and rational
`m` is countable, one machine each, so the uniform E1′ would cover it at once.

**The margin term is needed for the consequence of (N)** *(paper; instance)*. `G = 10`, a bet at
`11/20` (`u(bet,y) = y − 11/20`, `u(pass,·) = 0`), switch point `11/20`. On 11 of every 20 occasions `r_k = 11/20 − 1/(100k+1000)` and `y_k = 1`; on the rest
`r_k = 11/20 + 1/(100k+1000)` and `y_k = 0`. The selector passes below and bets above.
`δ ≡ pass`: `ε_R = (9/20)(11/20) = 99/400`, above the rounding term `1/20`. For every margin `m`,
`r_k` ends inside it, `c_k` tends to a constant and `⟨c(y−r)⟩ → 0` (`⟨y⟩ = 11/20`): the
consequence holds for every `m`, `φ_m = 1`. A market unexploited by the stakes `(11/20 − r)/m`
excludes this sequence (each gain positive, of order `1/k`). **Open:** whether the margin term can
be dropped for a market unexploited by `𝒞_E` itself.

## 5. What he publishes

His published price `q_k` (`TWOINDUCTOR.md` §1) is a rational in her ledger before `ρ_k` at the
publication episodes `𝒦`, and membership of `𝒦` is a ledger literal. The rule
`δ^q_k :=` an exact best response to `q_k` in `u` reads the ledger only; it is in `𝒞` when `q_k`
is decoded in time polynomial in `ρ_k` (mesh `M_k` polynomial in the day: `M_k` queries).

**Corollary Q** *(paper)*. Under Theorem R's hypotheses with `𝒮 = 𝒦` and `δ^q ∈ 𝒞`:
`limsup ( ⟨u(δ^q,y)⟩^𝒦_n − ⟨u(a*(p),y)⟩^𝒦_n ) ≤ (D_0+D_1)/(2G) + ½ H φ_m`. She does, in decisions,
at least as well as acting on what he published, up to the two terms. Nothing is assumed of
`q_k`: not that it is his price, accurate, or honest.

**Relation to P1.** For a bet at threshold `t` with regret `ℓ_t(x,y) := (1−t)𝟙{x ≤ t}` if `y=1`,
`t𝟙{x > t}` if `y=0`, `∫_0^1 ℓ_t(x,y) dt = (x−y)²/2`: P1 averages decision regrets over bet
thresholds and adds the disagreement `(q−p)²`; Corollary Q is per decision and per rule, with a
grid. Neither is derived from the other here.

**Where his prices are accurate** (a consequence, not a hypothesis). If
`⟨(q−y)²⟩^𝒦_n → 0`: with `b(y)` an act best for `y`, Lemma 1 with `r = p = q` gives
`u(b(y_k),y_k) − u(δ^q_k,y_k) ≤ (D_0+D_1)|y_k − q_k|`, whose average tends to `0` (mean absolute
error at most the root of the mean square). So
`limsup ⟨max_a u(a,y) − u(a*(p),y)⟩^𝒦_n ≤ (D_0+D_1)/(2G) + ½ H φ_m`: acting on her report comes
within the two terms of the value of knowing the answer.

## 6. Approximate deference

**Proposition 6** *(paper)*. Let the one deferring pick `σ_k` (an act or a mixture, a known
function of `p_k` and her observation) with `Σ_y p_k(y) u(σ_k, y) ≥ max_a Σ_y p_k(y) u(a,y) − η_k`
(`p_k(1) = p_k`). Then under Theorem R's hypotheses with `σ` in place of `a*` (the comparison
stake built from `σ_k` at the grid points):
`ε_R(u,δ) ≤ limsup ⟨η⟩_n + (D_0+D_1)/(2G) + ½ H_σ φ^σ_m`, with `H_σ ≤ D_0 + D_1` and `φ^σ_m` the
margin share at the switch points of `σ`.

*Proof.* Lemma 1's best-response step becomes `Δ_0 + p h ≤ η_k`; `H_b ≥ 0` may fail, so
`|h − h^m| ≤ ½|h(σ_hi; σ_lo)|` is used. □ Randomising near thresholds is a mixture `σ_k`, covered
when within `η` of best; Repair B's unbiased report improves the bound. The loss is linear in `η`.

## 7. Ties

**Proposition 7** *(paper)*. Let `τ` and `τ'` be two selectors differing only in how they break
ties (each best-responds to `p`), `τ` reading her observation, `τ'` fixed. Let `T` be the set of
grid points at which they can differ. If her market is unexploited, on both signs, by the staking
accounts of `h(τ'_k; τ_k) χ_k(r_k)/(D_0+D_1)`, where `χ_k` is `1` on the rounding cells of `T`
outside margin `m` and ramps to `0` across the margins of the cells' boundaries, then
`limsup |⟨u(τ',y) − u(τ,y)⟩_n| ≤ (D_0+D_1)(limsup ⟨|r − p| 𝟙{p ∈ T}⟩_n + φ^T_m)`, `φ^T_m` the
margin share at those boundaries.

*Proof.* Where `p_k ∈ T` both acts are best at `p_k`, so `Δ_0 + p h = 0` and the difference is
`h(y − r) + h(r − p)`; elsewhere it is `0`. Replace `h𝟙{p∈T}` by `hχ`, at cost `|h|` on the
margins; apply the chain of §3 with each sign. □

**Verdict.** A record-reading tie rule cannot lose in the long run against a fixed one except
through the rounding gap and the margin share; where her price at tie occasions is the tie grid
point itself and stays off the margins, the difference tends to `0`. *Instance* (exact): a bet at
`1/2`, `G = 2`, `r_k ≡ 3/10` (report `1/2`, a tie; `3/10` is `1/20` from the boundary `1/4`, so
`φ^T_m = 0` for `m < 1/20`), answers of period 20 with ones at `0,1,2,3,4,5`, frequency `3/10` on
each parity. `τ` bets at even episodes, `τ'` never bets: `τ` loses `1/10`; the fixed rule "always
bet" loses `1/5`; the bound is `1 · 1/5`. The loss comes from rounding, not from reading the
record.

## 8. Beyond one yes-or-no question

**Proposition 8** *(paper)*. Answers `y ∈ Y`, `|Y| = K`, her prices `r_k(y)` of the atoms
"`Y_k = y`" (or of the joint atoms of two questions, `K = 4`), not assumed to sum to one; a
report `p_k`, a probability vector on the grid; `a*` best at `p_k` against `δ_k`;
`g(y) := u(δ,y) − u(a*,y)`. Then
`g(y_k) = Σ_y g(y)(𝟙{y_k = y} − r_k(y)) + Σ_y g(y)p_k(y) + Σ_y g(y)(r_k(y) − p_k(y))`, the middle
sum `≤ 0`, so `g(y_k) ≤ Σ_y g(y)(𝟙{y_k=y} − r_k(y)) + Σ_y D_y|r_k(y) − p_k(y)|`. The first term is
the realised gain of the trader holding `g(y)` shares of each atom at her price. *Proof:* algebra
and best response; no coherence of her prices is used. □

Repair A extends: a continuous partition of unity `ψ_c` over the simplex grid's rounding cells,
`ψ_c = 1` on cell `c` off an `m`-neighbourhood of its boundary, stake `Σ_c ψ_c g_c`; since
`|g(y) − g_c(y)| ≤ D_y`, the margin cost is `≤ 2 max_y D_y` per margin occasion (coherent
prices), and the rounding term `≤ Σ_y D_y/G` (largest-remainder rounding, each coordinate within
`1/G`). **Her side does not need the restriction to one binary question** that the adviser's side
needs: it needs her prices on, and settlement of, every atom; the rounding term and the stake grow
with `K`. Repair B over a triangulation of the cell is not worked out.

## 9. Exact instances

**(i) A principal who is exploited.** `u(a,y) = 𝟙{a = y}`, `A = {0,1}`; `y_k = 1` iff `k` even;
`y_k` in her stage before `ρ_k`; `r_k = p_k = 0`. `a*(0) = 0`; `δ_k := y_k` read from the record.
`⟨u(δ,y)⟩ = 1`, `⟨u(a*,y)⟩ = 1/2`: `ε_R = 1/2`, against a bound of `1/G` that (N) would give
(`φ_m = 0`). The comparison trader: `h_k = 2` when `y_k = 1`, else `0`; it buys one share of
`Z_k` at price `0` on every even episode and gains `1` each time, never losing: it exploits her.

**(ii) The rounding term.** A bet at `11/20`; `r_k ≡ 3/5`, answers of period 5 with three ones;
`G = 2`, report `1/2`. `a*(1/2) = pass` (`1/2 < 11/20`); `δ ≡ bet`. `ε_R = 3/5 − 11/20 = 1/20`; the
comparison trader (stake `1`) gains `⟨y − 3/5⟩ → 0`; switch point `3/4` is `3/20` away, so
`φ_m = 0`. The positive value is the regret of Lemma 1's sharper form,
`h(r − t) = 3/5 − 11/20`. Theorem R's rounding term here is `1/4`, and `|h||r−p| = 1/10`. So
this instance shows the term is needed; it does not attain it. **Near-attainment:** a bet at `1/2`,
`r_k ≡ 7/10`, frequency `7/10`, `G = 2`, report `1/2` (a tie, broken to pass): `ε_R = 1/5`; the
switch point `3/4` is `1/20` away. In general `r = 3/4 − m` gives `1/4 − m` with `φ_{m'} = 0`
for `m' < m`: the rounding term is sharp as a supremum.

**(iii) Class relativity.** `𝒞` := rules that ignore the record (a fixed act). `r_k ≡ 1/2`,
`y_k = 1` iff `k` even, `u = 𝟙{a=y}`, `G` even, `a*(1/2) = 0`. Each comparison stake is a constant
`c`, gaining `c⟨y − 1/2⟩ → 0` with bounded partial sums: unexploited by the family of `𝒞`, and
`ε_R(u,δ) = 0` for `δ ∈ 𝒞`. The parity rule `δ_k := 𝟙{k even}`, outside `𝒞`, has `ε_R = 1/2`.

## 10. What this does not give

Each with the nearest true statement.
- **That she expects her later judgments to be good**: the observed long-run average of decisions
  on her report is not beaten by a rule of `𝒞`; nothing about her prices of her own later prices.
- **A single occasion**: a long-run average over a sample her stage identifies; finitely many or
  sparse failures are allowed.
- **A rule beyond her class** (instance (iii)): every rule computable from her observation in time
  polynomial in the reading day, once membership holds.
- **A question depending on what he publishes or on her report**: Theorem R holds for any
  admissible question meeting (R) and (N), and Corollary Q assumes nothing of `q`; the accurate
  consequence of §5 fails for `TWOINDUCTOR.md` §5's adversarial question, and Repair B's realised
  form needs the coin independent of `y_k`, which a question about her report breaks.
- **A principal who is not a market**: Theorem R holds of any price sequence meeting the
  consequence of (N); nothing here says when a person's does.
- **Her say**: none; the selector is the instrument of whoever defers (ruling 3).
- **Her evaluations and values**: only prices of resolving questions, under decision problems whose
  consequences depend on the answer alone.
- **Targets**: membership, existence at her clocks, Theorem C in Lean, Repair B's realised form and
  its form for more than two answers.

## 11. Inputs and standards

| input | who provides it | how one would know | what fails without it | why it can be asked |
|---|---|---|---|---|
| she is a market (idealisation) | the modelling choice, ruling 2 | stated | everything category II | ruling 2 accepts it; **no argument it is natural for a person** |
| (N), via membership | E1′ and Theorem C, given membership | membership lemma (**target**) | instance (i): `ε_R = 1/2` | E1′ covers every polynomial-time family at once |
| (R) settlement within `ℓ`, consistency | the record design | the record protocol | the trader is not paid; the consequence fails | as for P1 |
| `G`, the rounding rule, the report coin | the reading protocol | declared | no report; Repair B | a design choice |
| covered `u` | the one deferring | declared | the bound speaks of the wrong decision | it is what "bears on `Z_k`" means |
| `𝒞` | the declaration, within her resources | declared; polynomial in the reading day | instance (iii) | ruling 1 |
| `𝒮` decidable from her stage | the one deferring | a literal in her stage | an outcome-selected sample cannot be gated | decisions are taken at known occasions |
| `a*` (or `σ`) known and computable | the one deferring | declared | the trader cannot compute `h` | ruling 3 |
| `φ_m` small, deterministic report | the run, not anyone | observed only after the fact | the margin instance: `99/400` against `1/20` | **no argument it is small for an inductor**; avoidable by Repair B |

| standard | verdict | what decides it |
|---|---|---|
| the behaviour defined | yes | `ε_R` and ruling 1 |
| a decomposition | yes | Lemma 1: trading gain + rounding + margin |
| conditions more basic than the conclusion | partly | (N) is a property of her procedure, one per `(u, δ)`, close kin to the conclusion; it is more basic only through E1′'s uniform coverage, conditional on membership |
| no condition quantifying over what he might do | yes | nothing in (R), (S), (N) mentions him; `q` is arbitrary |
| hypotheses defensible and not redundant | yes for (N), `G`, `𝒞` | instances (i), (ii), (iii); the margin instance for the margin term |
| approximations with a quantity someone can improve | yes | `G`, `m`, `η`; Repair B removes `φ_m` and halves the grid term |
| feasibility | on paper, conditional | E1′, Theorem C (*paper*); membership (*target*) |
| composition | not done | the reference deficiency enters the adviser's conclusions additively; that composition is the companion round's |
| honest scope | yes | §10 |
