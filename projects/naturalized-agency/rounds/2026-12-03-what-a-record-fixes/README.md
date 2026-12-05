# What a record fixes about a fallible-belief agent

**Verdict.** PROVED-ON-PAPER-NOTHING-REGISTERED — for an agent whose acts are a function of a persistent setting and of a fallible report of a world fact, observed in at least four contexts: one description has the least total excess; every description of least total excess keeps each world fact out of posits that reach another context and gives the same weights to the posits inside a context; and the setting's weight routed through acts is at least the information those acts carry about the setting given the world facts. The proofs rest on a certificate verified exactly at four contexts and by a counting formula up to sixty. Reading the setting as a goal and the report as a belief is not established here. Every component is open.

Nothing here is registered; the support of each statement is named beside it.

Rerun: `python3 tests/run.py` from this directory (28 tests, about six seconds,
standard library, exact rationals throughout).

All names in this document are **provisional**.

## 1. Descriptions and their cost (`src/certificates.py`)

`N` is a finite set of observables, `n = |N|`, with a joint law; `h(S) = H(X_S)` for
`S ⊆ N`. A *posit* is a nonempty subset of `N`. A *description* `w` gives each posit `B`
a weight `w_B ≥ 0`. Its *coverage* of `S` is

    c_w(S) = Σ { w_B : B ∩ S ≠ ∅ }.

`w` is *adequate* when `c_w(S) ≥ h(S)` for every nonempty `S`. Its *total excess* is
`Σ_S (c_w(S) − h(S))` over nonempty `S`. Since `Σ_S c_w(S) = Σ_B w_B cost(B)` with

    cost(B) = 2^n − 2^(n−|B|),

the number of nonempty sets meeting `B`, a description of least total excess is a
solution of the linear program: minimise `Σ_B w_B cost(B)` subject to adequacy.

## 2. Certificates

A *certificate* gives each nonempty `S` a weight `ρ_S ≥ 0`. It is *valid* when for
every posit `B`

    Σ { ρ_S : S ∩ B ≠ ∅ } ≤ cost(B).

The difference is the *slack* at `B`; `B` is *tight* when the slack is zero.

**2.1** If `ρ` is valid then every adequate `w` has
`Σ_B w_B cost(B) ≥ Σ_S ρ_S h(S)`. *Proof.*
`Σ_B w_B cost(B) ≥ Σ_B w_B Σ_{S∩B≠∅} ρ_S = Σ_S ρ_S c_w(S) ≥ Σ_S ρ_S h(S)`. ∎

**2.2** The gap in 2.1 is
`Σ_B w_B · slack(B) + Σ_S ρ_S (c_w(S) − h(S))`, a sum of nonnegative terms. So if an
adequate `w` puts weight only on tight posits and `c_w(S) = h(S)` wherever `ρ_S > 0`,
then `w` has least total excess, and every other description `w'` of least total
excess has `w'_B = 0` at every posit with positive slack and `c_w'(S) = h(S)` wherever
`ρ_S > 0`.

**2.3 (random-set form)** Taking `B = N` in the validity condition gives
`Σ_S ρ_S ≤ 2^n − 1`. So `ρ` defines a random subset `T` of `N` by
`P(T = S) = ρ_S / 2^n` for nonempty `S`, the rest on the empty set, and validity reads:
for every posit `B`,

    P(T ∩ B = ∅) ≥ 2^(−|B|),

with equality exactly at tight posits. The right side is the probability that a
uniformly random subset of `N` misses `B`. The bound of 2.1 is `2^n E[h(T)]`.
Checked: `RandomSetForm` in `tests/test_certificates.py`.

## 3. Composition

**3.1** Let `N = N1 ⊔ N2` and let `T1`, `T2` be random subsets of `N1`, `N2`, each
valid on its own ground set, and independent. Then `T = T1 ∪ T2` is valid on `N`, and
a posit `B` is tight for `T` exactly when `B ∩ N1` is tight or empty for `T1` and
`B ∩ N2` is tight or empty for `T2`. *Proof.* With `B_i = B ∩ N_i`,
`P(T ∩ B = ∅) = P(T1 ∩ B1 = ∅) P(T2 ∩ B2 = ∅) ≥ 2^(−|B1|) 2^(−|B2|)`, both factors
positive, with equality exactly when both factors attain their bounds; an empty part
contributes the factor one. ∎ Checked on four pairs of certificates, `Composition`.

## 4. A certificate on pairs (`pairs_and_transversals`)

Observables `R_1, F_1, …, R_K, F_K`. Put `M = 2^K`,

    p = M (M − 4) / (4 (K − 1)),      q = (M (3K − 4) + 4) / (2K (K − 1)),

and let `Q` be the random set with, out of total weight `4^K`: weight `p` on each pair
`{R_k, F_k}`; weight `q` on each set formed of one pair together with one of `R_j`,
`F_j` for every `j ≠ k`; the rest on the empty set.

**4.1** For every `K ≥ 4`, `Q` is valid; its tight posits are exactly the `K` pairs and
the `2^K` full transversals (one of `R_j`, `F_j` for every `j`); the empty set has
weight `M`; and each single observable has slack `4^K (M (K − 4) + 4) / (8KM) > 0`.

*Proof.* `K p + K 2^(K−1) q = M² − M` gives the empty weight. For a posit `B` let `a`,
`b`, `c` count the contexts it meets in both observables, in one, in neither. Exactly
`c` pairs miss `B`. A set of the second kind misses `B` only if `a = 0` and its pair
lies in one of the `c` unmet contexts, the other unmet contexts being free:
`c 2^(c−1)` sets. So

    4^K P(Q ∩ B = ∅) = M + c p                        (a ≥ 1),
                     = M + c p + c 2^(c−1) q          (a = 0),

and the requirement is `4^K 2^(−|B|) = 2^(b+2c)`.

*Case `a ≥ 1`.* Then `b ≤ K − c − 1`, so the requirement is at most `M 2^(c−1)`. With
`x = c/(K−1)`, convexity of `2^t` on `[0, K−1]` gives
`2^(c−1) ≤ (1−x)/2 + x 2^(K−2)`, while `(M + c p)/M = (1−x) + x 2^(K−2)`. The second
exceeds the first unless `c = K − 1`, where `a = 1`, `b = 0` and equality holds: the
pairs.

*Case `a = 0`.* The requirement is `M 2^c`; put
`D(c) = M + c p + c 2^(c−1) q − M 2^c`, `0 ≤ c ≤ K − 1`. `D(0) = 0`: the full
transversals. For `1 ≤ c ≤ K − 3`, `(2^c − 1)/c` is the mean of `1, 2, …, 2^(c−1)` and
so increases with `c`, hence
`(2^c − 1)/c ≤ (2^(K−3) − 1)/(K − 3) ≤ (2^(K−2) − 1)/(K − 1) = p/M`, the second
inequality being `(K − 5) 2^(K−3) + 2 ≥ 0`; so `M + c p ≥ M 2^c` and `D(c) > 0`. For the
last two values, `q − M/(K−1) = (M (K−4) + 4)/(2K (K−1)) > 0` and
`M + (K−1) p = M²/4` give `D(K−1) = (M/4)((K−1) q − M) > 0` and
`D(K−2) = −p + ((K−2) M / 8) q > M ((K−4) M + 8)/(8 (K−1)) > 0`. ∎

The proof was supplied by an outside model in reply to the executor's brief
(`PROVENANCE.md`). Checked: the counting formula against enumeration at `K = 4, 5, 6`;
validity and the list of tight types from the formula for `4 ≤ K ≤ 60`; validity and
the tight posits by enumeration at `K = 4, 5`; the single-observable slack for
`4 ≤ K < 40` (`PairsAndTransversals`).

**4.2** The construction is not valid at `K = 2` or `3`: a single observable belongs to
`Q` with probability `9/16`, `25/48`, above `1/2`. Valid certificates exist at every
size (the uniformly random set); 4.2 concerns this construction only.

## 5. The agent and the theorem (`src/agent.py`)

*Hypotheses.* A *setting* `G`; for each context `k = 1..K` a pair `(E_k, R_k)`, the
*world fact* and the *report*, with any joint law; the `K` pairs and `G` mutually
independent; an *act* `F_k = f(G, R_k)` with

- (H1) `(R_k, F_k)` determines `G`, for every value of `G`;
- (H2) `(G, F_k)` determines `R_k`.

Observables: `E_k`, `R_k`, `F_k`, so `n = 3K`. `K ≥ 4`.

Let `D` be the description with weight `H(G)` on `{F_1, …, F_K}` and, for each `k`,
weight `I(E_k; R_k)` on `{E_k, R_k, F_k}`, `H(R_k | E_k)` on `{R_k, F_k}`,
`H(E_k | R_k)` on `{E_k}`.

**Theorem 5.**
(i) `D` is adequate and has least total excess.
(ii) In every description of least total excess: no posit contains `E_k` together
with an observable of another context; the only posits containing `E_k` that carry
weight are `{E_k}`, with weight `H(E_k | R_k)`, and `{E_k, R_k, F_k}`, with weight
`I(E_k; R_k)`; the posits `{R_k}`, `{F_k}`, `{E_k, R_k}`, `{E_k, F_k}` carry none; and
every other posit carrying weight is a pair `{R_k, F_k}` or a full transversal of the
`(R_j, F_j)`.

*Proof.* Write `A(S) = H(X_S | G)`. Given `G` the contexts are independent, and by
(H2) and the definition of `F_k` the report and the act determine each other, so a
context contributes to `A(S)`: `H(E_k)` if `S` holds `E_k` only; `H(R_k)` if it holds
`R_k` or `F_k` or both and not `E_k`; `H(E_k, R_k)` if it holds `E_k` and at least one
of `R_k`, `F_k`. Then `c_D(S) = A(S) + H(G) · [S contains an act]`, by inspection of
the four kinds of posit, and `h(S) = A(S) + I(X_S; G)`.

*Adequacy.* If `S` contains an act, `I(X_S; G) ≤ H(G)`. If not, `X_S` is a function
of the `(E_k, R_k)`, independent of `G`, and `I(X_S; G) = 0`.

*Certificate.* Let `T` be the union of a uniformly random subset of
`{E_1, …, E_K}` and an independent copy of `Q` on the `(R_k, F_k)`. By 3.1 and 4.1,
`T` is valid and a posit is tight exactly when its report-and-act part is empty, a
pair, or a full transversal. Every posit of `D` is of that kind. A set in the support
of `T` either holds only world facts, and is independent of `G`, or contains some
pair `{R_k, F_k}`, and then determines `G` by (H1) and contains an act; in both cases
`c_D(S) = h(S)`. By 2.2, (i).

*Every optimum.* Let `w'` have least total excess; by 2.2 it is exact on the support
of `T` and zero off the tight posits. For `j ≠ k` the sets `{E_k}`,
`P_j = {R_j, F_j}` and `{E_k} ∪ P_j` are in the support, so the weight of posits
containing `E_k` and meeting `P_j` is
`c(E_k) + c(P_j) − c({E_k} ∪ P_j) = I(E_k; R_j, F_j) = 0`; likewise with `{E_j}` for
`P_j`. So no posit contains `E_k` and an observable of another context. Among posits
inside context `k` that contain `E_k`, the tight ones are `{E_k}` and
`{E_k, R_k, F_k}`. Exactness on `{E_k}`, `P_k`, `{E_k} ∪ P_k` gives the second weight
`I(E_k; R_k, F_k) = I(E_k; R_k)`, and exactness on `{E_k}` the first. The remaining
tight posits are those listed. ∎

Checked at `K = 4` (`tests/test_theorem.py`): `T` valid on all 4095 posits and tight
exactly as stated; `D` exact on every support set, as an identity of linear forms in
`H(G)`, `H(E)`, `H(R)`, `H(E,R)`; the bound of 2.1 equal to `D`'s cost as such an
identity; the coverage formula for `D` on every set; the three identities used for
"every optimum"; and, on two exact joint laws with two contexts (a biased binary
agent and a three-symbol agent), that sets without an act are independent of `G` and
that a report with its act fixes `G`.

## 6. Reports and acts

**6.1** Under the hypotheses of Theorem 5, in every description of least total
excess: the full transversals carry total weight `H(G)`; each pair `{R_k, F_k}`
carries `H(R_k | E_k)`; and for every set `J` of contexts, the transversals that
contain `F_k` for some `k ∈ J` carry at least `I(F_J; G | E_J)`.

*Proof.* Let `m_k` be the weight on `{R_k, F_k}` and `L` the total on transversals.
Exactness on `P_k` gives `I(E_k; R_k) + m_k + L = H(G) + H(R_k)`. Exactness on a
support set made of one pair and a transversal of the others, which meets every pair,
triple and transversal, gives `Σ_k (I(E_k; R_k) + m_k) + L = H(G) + Σ_k H(R_k)`.
Summing the first over `k` and subtracting the second, `(K − 1) L = (K − 1) H(G)`. So
`L = H(G)` and `m_k = H(R_k | E_k)`. Adequacy on `E_J ∪ F_J`:
`Σ_J H(E_k) + Σ_J H(R_k | E_k) + L_F(J) ≥ H(E_J, F_J) = Σ_J H(E_k) + Σ_J H(R_k | E_k) + I(F_J; G | E_J)`. ∎

The converse, that every assignment of `H(G)` to transversals meeting these
inequalities has least total excess, is not shown.

## 7. Adequacy under every law of the setting

**7.1** Keep the laws of the `(E_k, R_k)` and the rule `f`; require adequacy for
every law of `G` on its alphabet, `|alphabet| = d`. Then Theorem 5 and 6.1 hold with
`log d` in place of `H(G)` and `sup over laws of I(F_J; G | E_J)` in 6.1. *Proof.*
`A(S)` does not depend on the law of `G`. A set with no act is independent of `G`
under every law; a set with an act has `I ≤ log d`; on the support of `T` the uniform
law attains `A(S) + log d` on every set containing a pair at once. A description
adequate for every law is adequate for the uniform law, for which `D` with `log d`
has least total excess, and that `D` is adequate for every law. ∎

(H1) is needed for every value of `G`, not almost surely under one law: with `G`
constant under the reference law and every observable constant, (H1) holds almost
surely and the weight `log d` is not needed.

## What is not shown

- That the setting is a goal, the report a belief, or the system an agent. A device
  with a configuration bit, a test input and an output satisfies the hypotheses. The
  theorem locates a partition of the observables by what they carry about a
  persistent variable.
- Anything about what the setting is a setting *for*: no order on outcomes, no sign,
  no magnitudes.
- Whether (i) or (ii) holds at `K = 2` or `3`. 4.2 shows only that this certificate
  is unavailable there.
- Necessity of (H1), (H2) or of the independence of the pairs from `G`. No witness
  is given.
- Robustness. Forcing weight `μ` onto posits that join a world fact to another
  context costs `μ · 2^(n−K−1)`, whatever the error rate, in floating-point runs at
  `K = 4, 5` that are not part of this directory; relative to the total excess this
  falls off as `2^(−K)`. Part (ii) is exact and is not claimed to be stable.
- Dependence on the cost. All statements are for the total excess over all nonempty
  sets with equal weight.
- The case without an observed report. With only world facts and acts observed, the
  hypotheses fail and nothing here applies.
- The proofs are not machine-checked.

## Sources read for this round

- Garrabrant, Herrmann and Lopez-Wild, "Cartesian Frames", arXiv:2109.10996, §§2.1–2.4.1
  and the conclusion. Not used in any statement above.
- Armstrong and Mindermann, "Occam's razor is insufficient to infer the preferences of
  irrational agents", NeurIPS 2018: read earlier in the line; the first item of *What
  is not shown* is the form their result takes here.
