# Order, error and target, in an exact class

**Verdict.** PROVED-ON-PAPER-NOTHING-REGISTERED — for a system whose reading is a world fact plus an independent error and whose act is a setting minus the reading: the order world fact, reading, act holds in every finite factored set that reproduces the record's independences; the setting is the common part of the reading-and-act pairs across situations; the error, and from behaviour alone the outcome, is the unique finest partition independent of the world fact when no two sets of its values are equally likely; and the value of the outcome a setting is for is the one whose indicator satisfies the no-improving-switches inequalities, which happens exactly when the reading outweighs the prior. Each step fails when its exact hypothesis does: a uniform world fact, an act with its own noise, accuracy that depends on the world fact, equally likely errors, a prior that outweighs the reading. Every component is open.

Nothing here is registered; the support of each statement is named beside it.

Rerun: `python3 tests/run.py` from this directory (31 tests, about three seconds, standard
library, exact rationals throughout).

All names in this document are **provisional**.

## 1. The class and the record

Values in `Z_m`, `m ≥ 2`. Independent variables: a *setting* `G`, and in each situation
`k` a *world fact* `W_k` and an *error* `N_k`. In each situation

    reading  R = W + N,      act  A = G − R,      outcome  O = W + A = G − N.

The record is the joint law of `(W_k, R_k, A_k)` over situations, with the three
variables named and the situations marked. `G = A + R` and `N = R − W` are functions of
the record. §4 uses only that `n ↦ R` is one-to-one for each world fact.

## 2. Order (`src/factored.py`)

The definitions are Garrabrant's ("Temporal Inference with Finite Factored Sets",
arXiv:2109.11513, Definitions 16–19 and 26–27): the *history* of a variable is the
smallest set of factors that determines it; `X` is *before* `Y` when its history is
contained in `Y`'s, *orthogonal* to `Y` when the histories are disjoint.

**Lemma 1.** In a finite factored set, let `X` and `V` be orthogonal and not constant,
`X` a function of `(Y, V)` and `V` a function of `(X, Y)`. Then `X` and `V` are strictly
before `Y`. *Proof.* The history of a pair is the union of the histories, and a function
of a variable has a smaller history. So `h(X) ⊆ h(Y) ∪ h(V)`, and `h(X) ∩ h(V) = ∅`
gives `h(X) ⊆ h(Y)`; likewise `h(V) ⊆ h(Y)`. Both are non-empty and disjoint, so both
inclusions are strict. ∎ This is the argument of that paper's Proposition 34.

**Proposition 2.** Let a factored set with a map onto the record's sample space
reproduce these facts of the record: `W` independent of `N`; `G` independent of `R`;
`N`, `W`, `G`, `R` not constant. Then in it `W` is strictly before `R`, and `R` and `G`
strictly before `A`. *Proof.* Lemma 1 with `(X, V, Y) = (W, N, R)` and `(G, R, A)`; the
functional relations hold on the sample space and so in any model. ∎

In the factored set with factors `G`, `W`, `N`, also: `O` is orthogonal to `W`, with
history `{G, N}`; and `W` is orthogonal to `A` given `R`.

Checked: Lemma 1 on every triple of partitions of the factored sets `2 × 2` and `2 × 3`
and on random instances in four-factor sets; the histories; on fifteen pairs of the six
named variables under eight conditionings, orthogonality in the three-factor set
coincides with independence under the laws used in the tests. That those laws have no
independence among *all* partitions beyond the orthogonal ones is not checked; it holds
for all laws outside a set of measure zero, by that paper's Theorem 3.

**2.1 A uniform world fact.** Then `R` is uniform and independent of `N`, and `W` is a
function of `(R, N)`: Lemma 1's hypotheses hold for `(W, N, R)` and for `(R, N, W)`,
whose conclusions contradict each other. No factored set reproduces the record's
independences and no order follows. Checked.

## 3. Setting (`src/shape.py`, `common_part`)

The *common part* of a family of observables is the finest variable that is a function
of each.

**Proposition 3.** With at least two situations, the common part of the pairs
`(R_k, A_k)` is `G`. *Proof.* `G = A_k + R_k` is a function of each pair. Two points with
the same `G` are linked through a point agreeing with the first in situation 1 and the
second in situation 2, which has positive probability. ∎

Checked for two situations: the pairs `(R_k, A_k)` and the triples `(W_k, R_k, A_k)` have
common part `G`; the pairs `(W_k, A_k)` and the acts alone have a constant common part.
With an act `A = G − R + ` an independent noise of full support, the pairs `(R_k, A_k)`
have a constant common part.

## 4. Error and outcome (`finest_independent`)

**Theorem 4.** Let `(X, Y)` have law `P(x, y) = μ(x) κ(c(x, y))`, where `c(x, ·)` is
one-to-one from the possible values of `Y` given `x` onto the support of `κ`, and no two
different sets of values have equal `κ`-probability. Then the partitions of the possible
pairs that are independent of `X` are exactly the coarsenings of `c`. Without the last
hypothesis `c` is still independent of `X` and no independent partition is strictly
finer. *Proof.* For a block `B` and a value `x` let `S_x = {c(x, y) : (x, y) ∈ B}`; then
`P(B | x) = κ(S_x)`. Independence makes `κ(S_x)` the same for every `x`, hence `S_x` the
same set `S`, and `B = c⁻¹(S)`. A block strictly inside a class of `c` contains the
class's one pair for some `x` and not for another. ∎

Three uses:

| pair | within | `c` | `κ` |
|---|---|---|---|
| `(W, R)` | the whole record | the error `N` | the law of `N` |
| `(W, A)` | one value of `G` | the error `N` | the law of `N` |
| `(W, A)` | the whole record | the outcome `O` | the law of `G − N` |

The third needs no reading and no setting.

Checked by enumerating all partitions of the nine possible pairs, `m = 3`: each of the
three uses returns exactly one finest partition, the stated one; so does a reading
that is an arbitrary one-to-one table of the error for each world fact. Errors with
probabilities `4/5, 1/10, 1/10`: four finest partitions. `1/2, 3/10, 1/5`: more than
one. A uniform setting: more than one for the third use. No errors, or accuracy
`9/10, 4/5, 7/10` depending on the world fact: no non-constant independent partition.

## 5. Target (`nias`)

Caplin and Martin ("A testable theory of imperfect perception", *Economic Journal* 125,
2015, Definition 2) call a utility `U` on prizes consistent with a prior `μ` over states
and choice frequencies `q` when, for all acts `a, b`,

    Σ_w μ_w q(a | w) U(prize(w, a))  ≥  Σ_w μ_w q(a | w) U(prize(w, b)),

strictly for some pair; their Theorem 1 is that such a `U` exists iff the frequencies are
those of a Bayesian expected-utility maximiser with some private information.

**Proposition 5.** Fix a value `g` of the setting, take the prize to be the outcome
`w + a`, and `U_c` the indicator of outcome `c`. Then `U_c` is consistent iff, with
`n = g − c`,

    μ_w ν_n ≥ μ_{w−d} ν_{n+d}      for all w and all d ≠ 0,

strictly somewhere, `ν` the law of the error. For `c = g` this reads
`ν_0 / ν_d ≥ μ_{w−d} / μ_w`: the reading outweighs the prior. If two values `c` and
`c − e` are both consistent then `μ` is unchanged by the shift `w ↦ w − e`; so for prime
`m` and a world fact that is not uniform, at most one `c` is consistent. *Proof.* The
left side of the inequality for `(a, b)` is `μ_{g−a−c} ν_{g−c}`, the right side
`μ_{g−b−c} ν_{g−c+b−a}`; put `w = g − a − c`, `d = b − a`. If `n` and `n + e` both
satisfy the condition, taking `d = e` for the first at `w` and `d = −e` for the second
at `w − e` gives `μ_w ν_n = μ_{w−e} ν_{n+e}` for all `w`. The ratio `μ_w / μ_{w−e}` is
then constant in `w`, and its product around the cycle generated by `e` is one, so it
is one. ∎

So each value of the setting is matched to one value of the outcome, and the matching is
`g ↦ g`: no error gives `O = G`.

Checked, `m = 3`: with the laws of the tests exactly `c = g` is consistent and its
negative is not; with prior `7/10, 1/5, 1/10` and errors `2/5, 7/20, 1/4` no `c` is;
the inequalities and the displayed condition agree on 900 random cases, in none of
which two values are consistent for a world fact that is not uniform.

## 6. What consumes what

§2 needs `N` and `G` as variables of the record. §3 supplies `G` from readings and acts;
§4 supplies `N` from world facts and readings, and the outcome from world facts and acts
alone. §5 needs the outcome of §4 as its prize and the setting of §3 to condition on, and
returns the matching between them. §2 uses nothing from §§3–5 beyond those two
variables, and nothing in §§3–5 uses the order.

## 7. Each exact hypothesis, and what replaces it

| hypothesis | used in | when it fails | an approximate version needs |
|---|---|---|---|
| the act is a one-to-one function of setting and reading | §§2, 3 | an act with noise of its own: no common part | agreement of estimates of the setting between batches of situations |
| the error is independent of the world fact | §§2, 4 | accuracy depending on the world fact: no independent partition | a partition least dependent on the world fact, and a reason to prefer it |
| the world fact is a function of reading and error | §2 | a reading that merges world facts | not known |
| no independence beyond the orthogonal ones | §2 | 2.1 | a bound on how near to uniform the laws may be |
| distinct probabilities for distinct sets of errors | §4 | several finest partitions | a margin between subset probabilities |
| the reading outweighs the prior | §5 | no outcome value is consistent | not known |

None of the right-hand column is attempted here.

## What is not shown

- Anything about a system outside the class. The class has one world fact, one reading
  and one act per situation, no dynamics, no cost of acting and no limit on what the act
  can bring about.
- That the three named variables can be found in a record that does not name them, or
  which of them belong to the system.
- A correspondence between two factored sets that both reproduce the record. Proposition
  2 gives relations that hold in each.
- That the setting is a goal. Proposition 5 matches each of its values to an outcome
  value under one family of utilities, the indicators; other utilities on outcomes are
  not examined.
- Whether Theorem 4 is known. Ashby's account of regulation has an essential variable
  shielded from disturbance; it was not consulted.
- The proofs are not machine-checked.

## Sources read for this round

- Garrabrant, arXiv:2109.11513: §§1–6 through a reader's verbatim extracts, §7.1 from
  "Inferring time without orthogonality" and §§7.2–7.3 directly.
- Caplin and Martin (2015), in full.
- Kenton et al., "Discovering agents" (arXiv:2208.08345), and Orseau, McGill and Legg,
  "Agents and devices" (arXiv:1805.12387), through a reader's extracts of the full
  texts. Neither is used in a statement above.
- Eisenstat, "Condensation: a theory of concepts" (draft of July 2025), as read for the
  round `2026-12-04-from-a-record-to-a-reward`. Its Corollary 4.6 is the reason for §3's
  definition; no theorem of it is used.
