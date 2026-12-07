# (B4) from the coin: the schedule is balanced with probability one

**Standing.** Proofs on paper. No machine has checked them. Two outside mathematical readings
(reviews 62 and 63, `REVIEWS.md`), each of an earlier text with identifiers replaced by `[ref]`.
The second found no hole in the probability theorems. Neither checked the library's
declarations or the identification of the run's sequences with the fields of `Learner`, on
which the application in §2 is conditional; nobody outside has read the present text.
Provenance `ci-only`.
Nothing here is a registered claim. The setting is the coupled run of `EXISTENCE.md` (D1) to
(D4), and the one fact taken from that file is its Lemma 3 (measurability, §4, check 7). The
probability used is elementary and proved here in full: no theorem is cited by a label. All
names are provisional.

**Almost surely on an event.** "With probability one, on the event $G$, $Q$" means
$\Pr(G\cap\{Q\text{ fails}\})=0$. Nothing is conditioned on $G$; when $\Pr(G)=0$ the statement
holds and says nothing. The null set depends on the environment and on the sequence
weighted; countably many such statements hold together outside one null set, and no single null
set is claimed for all environments or all adapted sequences.

## 1. The probability space

$(\Omega,\mathcal A,\Pr)$ carries the coupled run.

**(H0)** Every object the run generates is a random element: the stages $D_{\le n}$ take values
in the countable set $\mathcal O$, and the environment's rule is a measurable function of what
precedes it and of its own randomness.

The within-day order of `EXISTENCE.md` (D1) on a forecast day $d_k$ is: prices, proposal $a_k$,
selection indicator $s_k\in\{0,1\}$, coin $C_k\in\{0,1\}$, execution, record. Two
$\sigma$-algebras per episode:

- $\mathcal H_k$: everything generated before $s_k$. It contains the stages $D_{\le d_k}$, the
  prices through day $d_k$, the proposal $a_k$, the indicators and coins $s_j,C_j$ of all
  earlier episodes $j<k$ **whether or not the record has revealed them yet**, and whatever
  randomness the environment has used.
- $\mathcal F_k:=\sigma(\mathcal H_k,s_k)$: everything generated before the coin of episode $k$.

So $\mathcal H_k\subseteq\mathcal F_k\subseteq\mathcal H_{k+1}$, and $C_k$ is
$\mathcal H_{k+1}$-measurable; put $C_k:=0$ where $s_k=0$ (no coin is tossed). $\mathcal F_k$ is
the representation's "everything available immediately before the coin of episode $k$", with
"available" read as *generated*: the revealed prefix alone need not contain the coins of the
last $\Delta-1$ episodes, and the sums below are then not adapted to it.

**(H1) Selection.** Episode $k$ is **eligible**, $e_k=1$, if it lies outside every stretch and
$a_k\ne0$; $e_k$ is a function of $a_k$ and of the earlier starts, so it is
$\mathcal H_k$-measurable. The selection probability $p_k\in[0,1]$ is $\mathcal H_k$-measurable;
it may depend on the whole past. $s_k\le e_k$ and $\Pr(s_k=1\mid\mathcal H_k)=e_kp_k$. The
representation asks more, that $p_k$ be fixed before the proposal; $\mathcal H_k$ contains the
proposal, so measurability does not say that, and no proof below uses it.

**(H2) The coin.** $\Pr(C_k=1\mid\mathcal F_k)=\tfrac12$ on $\{s_k=1\}$.

(H2) is a hypothesis of its own. The order within the day makes $s_k$ and the forecasts
$\mathcal F_k$-measurable; it does not make the coin fair. A coin tossed after them can still be
biased or correlated with what came before.

Episode $k$ is a sampled A-start if $s_kC_k=1$ and a sampled R-start if $s_k(1-C_k)=1$. Counts
before $n$: $N_n:=\sum_{k<n}s_k$, $N^{\mathrm A}_n:=\sum_{k<n}s_kC_k$,
$N^{\mathrm R}_n:=N_n-N^{\mathrm A}_n$.

## 2. The statement

For a Boolean sequence $\mathsf s$ and reals $x_k$, $\mathrm{savg}\,\mathsf s\,x\,n$ is the sum
of $x_k$ over the $k<n$ with $\mathsf s_k$ true, divided by their number, and $0$ when there is
none (`savg` of `lean/Workspace/Deference/Contrib/DesignExploration.lean`).

**Theorem B.** Assume (H0) and (H2). Let $x_k\in[0,1]$ be $\mathcal F_k$-measurable for every $k$. Then with probability one, on the
event $\{N_n\to\infty\}$:

1. $N^{\mathrm A}_n/N_n\to\tfrac12$ and $N^{\mathrm R}_n/N_n\to\tfrac12$; so
   $N^{\mathrm A}_n\to\infty$, $N^{\mathrm R}_n\to\infty$ and
   $N^{\mathrm A}_n/N^{\mathrm R}_n\to1$;
2. for every $\gamma>0$ there is $N_0$ such that for all $n\ge N_0$,
   $\bigl|\mathrm{savg}\,\mathsf s^{\mathrm A}\,x\,n-\mathrm{savg}\,\mathsf s^{\mathrm R}\,x\,n\bigr|\le\gamma$,
   where $\mathsf s^{\mathrm A}_k$ is "$k$ is a sampled A-start" and $\mathsf s^{\mathrm R}_k$
   "$k$ is a sampled R-start".

**Corollary (the Lean hypotheses).** Fix a coordinate $i$ and take $x_k:=\hat\ell_{k,i}(0)$, his
reference forecast, which in `Learner` is `fhat i k ref` $=$ `(bR i).forecast mkt k`. Statement 2
is then, word for word, `DesignExploration.Explore.Balance i` for `X.toWindow.toExplore`, the
hypothesis `h4` of `Learner.T1` at $i$. Statement 1 gives the hypotheses `hA` and `hR` of
`Learner.T1` (for every $C$ the counts `cnt sA n`, `cnt sR n` are eventually at least $C$).

`Learner.T1`'s third count is `hP : ∀ C : ℝ, ∃ N₀, ∀ n ≥ N₀, C ≤ cnt X.P n`, where `X.P k` is
"his proposal is executed in episode `k`" and `cnt` is the number of such `k < n`
(`DesignExploration.cnt_eq_card`). `Learner` has the field `sA_runs : ∀ k, sA k = true → P k = true`:
a sampled A-start executes the proposal. So `cnt X.sA n ≤ cnt X.P n` for every `n`, and `hA`
gives `hP`. That one-line step is on paper; no Lean declaration states it. For the coupled run
the field is the execution law of `EXISTENCE.md` (E-e), a condition on the execution rule:
Theorem B does not give it, and an accurate record does not either.

The coordinates are finitely many, so with probability one, on $\{N_n\to\infty\}$, `h4` holds
for every $i$ together with `hA`, `hR` and `hP`. This is the representation's "balanced" over
the weightings "selected" and "selected, times his reference forecast at coordinate $i$". The
identification of `sA`, `sR` and `fhat i k ref` with the run's indicators and forecasts is a
reading of the Lean definitions; the remaining hypotheses of `Learner.T1` are conditions on the
record and the market (`EXISTENCE.md`, Corollary 5).

*The measurability the forecast needs.* $x_k$ must be $\mathcal F_k$-measurable and in $[0,1]$.
It is in $[0,1]$ as an average of capped ratios of nonnegative prices. By `EXISTENCE.md`
Lemma 3 it is a function of $D_{\le d_k}$, hence $\sigma(D_{\le d_k})$-measurable, and
$\sigma(D_{\le d_k})\subseteq\mathcal H_k\subseteq\mathcal F_k$. The reason is the within-day
order: the forecast of episode $k$ is computed from the prices of day $d_k$, which are fixed
before the coin of episode $k$ is tossed and are a function of what was revealed before them.
Nothing is assumed about how he computes. Lemma 3 gives measurability of a function of the
prefix; that this function is the library's forecast is the reading above.

## 3. Two lemmas

**Lemma 1 (a martingale with summable variances converges).** Let $(\mathcal E_k)_{k\ge0}$ be an
increasing sequence of $\sigma$-algebras and $Z_k$ random variables with $|Z_k|\le1$, $Z_k$
$\mathcal E_{k+1}$-measurable, $\mathbb E[Z_k\mid\mathcal E_k]=0$ and
$\sum_k\mathbb E[Z_k^2]<\infty$. Then $M_n:=\sum_{k<n}Z_k$ converges to a finite limit with
probability one.

*Proof.* $M_m$ is $\mathcal E_m$-measurable and bounded by $m$. For $m\le N$,
$$\mathbb E[M_N-M_m\mid\mathcal E_m]=\sum_{m\le k<N}\mathbb E\bigl[\mathbb E[Z_k\mid\mathcal E_k]\bigm|\mathcal E_m\bigr]=0.\tag{1}$$
*Orthogonality.* For $j<k$, $Z_j$ is bounded and $\mathcal E_k$-measurable, so
$\mathbb E[Z_jZ_k]=\mathbb E[Z_j\,\mathbb E[Z_k\mid\mathcal E_k]]=0$. Hence for $n<N$,
$\mathbb E[(M_N-M_n)^2]=\sum_{n\le k<N}\mathbb E[Z_k^2]\le r_n:=\sum_{k\ge n}\mathbb E[Z_k^2]$,
and $r_n\to0$.

*A maximal inequality.* Fix $n<N$ and $\varepsilon>0$. For $n<m\le N$ let $G_m$ be the event
that $|M_m-M_n|\ge\varepsilon$ and $|M_l-M_n|<\varepsilon$ for $n<l<m$. The $G_m$ are disjoint,
$G_m\in\mathcal E_m$, and their union is $\{\max_{n<m\le N}|M_m-M_n|\ge\varepsilon\}$. On each,
$$(M_N-M_n)^2\ \ge\ (M_m-M_n)^2+2(M_m-M_n)(M_N-M_m).$$
$\mathbf 1_{G_m}(M_m-M_n)$ is bounded and $\mathcal E_m$-measurable, so by (1) the expectation
of $\mathbf 1_{G_m}(M_m-M_n)(M_N-M_m)$ is $0$. Therefore
$\mathbb E[(M_N-M_n)^2\mathbf 1_{G_m}]\ge\varepsilon^2\Pr(G_m)$, and summing over $m$,
$$\Pr\Bigl(\max_{n<m\le N}|M_m-M_n|\ge\varepsilon\Bigr)\le\frac{r_n}{\varepsilon^2}.$$
*Convergence.* Letting $N\to\infty$, the events increase, so
$\Pr(\sup_{m>n}|M_m-M_n|>\varepsilon)\le r_n/\varepsilon^2$. The event "for every $n$,
$\sup_{m>n}|M_m-M_n|>\varepsilon$" is contained in each of these, so its probability is at most
$\inf_nr_n/\varepsilon^2=0$. Applying this to $\varepsilon=1/j$, $j=1,2,\dots$: with probability
one, for every $j$ there is $n$ with $|M_m-M_n|\le1/j$ for all $m>n$. So $(M_n)$ is a Cauchy
sequence. $\square$

**Lemma 2 (Kronecker).** Let $0<b_0\le b_1\le\cdots$ with $b_n\to\infty$ and let $a_k$ be reals
such that $\sum_ka_k/b_k$ converges. Then $b_n^{-1}\sum_{k\le n}a_k\to0$.

*Proof.* Put $S_n:=\sum_{k\le n}a_k/b_k$, $S_{-1}:=0$, $S:=\lim S_n$. Summing by parts,
$$\sum_{k\le n}a_k=\sum_{k\le n}b_k(S_k-S_{k-1})=b_nS_n-\sum_{k<n}(b_{k+1}-b_k)S_k.$$
Divide by $b_n$. The weights $w_{n,k}:=(b_{k+1}-b_k)/b_n$, $k<n$, are nonnegative, sum to
$1-b_0/b_n\to1$, and each tends to $0$ as $n\to\infty$. For any $K$,
$\bigl|\sum_{k<n}w_{n,k}(S_k-S)\bigr|\le\sum_{k<K}w_{n,k}|S_k-S|+\sup_{k\ge K}|S_k-S|$; the
first term tends to $0$ with $n$ and the second is small for $K$ large. So
$\sum_{k<n}w_{n,k}S_k\to S$ and $b_n^{-1}\sum_{k\le n}a_k\to S-S=0$. $\square$

## 4. The strong law over selected episodes

**Lemma 3.** Assume (H0) and (H2). Let $y_k$ be
$\mathcal F_k$-measurable with $|y_k|\le1$, and $\zeta_k:=s_k(2C_k-1)$. Then with probability
one, on $\{N_n\to\infty\}$,
$$\frac1{N_n}\sum_{k<n}\zeta_ky_k\ \longrightarrow\ 0 .$$

*Proof.* Put $b_k:=\max(1,N_{k+1})$, where $N_{k+1}=N_k+s_k$ is the number of selected episodes
up to and including $k$. It is $\mathcal F_k$-measurable, because the selection of episode $k$
is known before its coin. Put $Z_k:=\zeta_ky_k/b_k$ and $\mathcal E_k:=\mathcal F_k$.

- $|Z_k|\le1$, and $Z_k$ is $\mathcal F_{k+1}$-measurable, since $C_k$ is
  $\mathcal H_{k+1}$-measurable.
- $\mathbb E[Z_k\mid\mathcal F_k]=(s_ky_k/b_k)\,\mathbb E[2C_k-1\mid\mathcal F_k]=0$: on
  $\{s_k=1\}$ by (H2), and on $\{s_k=0\}$ because of the factor $s_k$.
- $Z_k^2\le s_k/b_k^2$, and $\sum_ks_k/b_k^2\le\sum_{m\ge1}1/m^2\le2$ along every path: at the
  $m$-th selected episode $k$, $b_k=N_{k+1}=m$. So $\sum_k\mathbb E[Z_k^2]\le2$.

By Lemma 1, $\sum_kZ_k$ converges with probability one. On the intersection of that event with
$\{N_n\to\infty\}$, $b_k$ is nondecreasing and tends to infinity, and Lemma 2 with
$a_k:=\zeta_ky_k$ gives $b_n^{-1}\sum_{k\le n}\zeta_ky_k\to0$; for $n$ large $b_n=N_{n+1}$.
$\square$

**Proof of Theorem B.** Let $U_n:=\sum_{k<n}\zeta_k=N^{\mathrm A}_n-N^{\mathrm R}_n$,
$X_n:=\sum_{k<n}\zeta_kx_k$ and $T_n:=\sum_{k<n}s_kx_k\in[0,N_n]$. By Lemma 3 with $y_k=1$ and
with $y_k=x_k$, outside a null set, on $\{N_n\to\infty\}$: $U_n/N_n\to0$ and $X_n/N_n\to0$.

1. $N^{\mathrm A}_n=(N_n+U_n)/2$ and $N^{\mathrm R}_n=(N_n-U_n)/2$, so both ratios tend to
   $\tfrac12$.
2. The sum of $x_k$ over sampled A-starts before $n$ is $(T_n+X_n)/2$, over sampled R-starts
   $(T_n-X_n)/2$. For $n$ large both counts are positive, and
   $$\mathrm{savg}\,\mathsf s^{\mathrm A}\,x\,n-\mathrm{savg}\,\mathsf s^{\mathrm R}\,x\,n=\frac{T_n+X_n}{N_n+U_n}-\frac{T_n-X_n}{N_n-U_n}=\frac{2\bigl(X_n/N_n-(T_n/N_n)(U_n/N_n)\bigr)}{1-(U_n/N_n)^2}\ \longrightarrow\ 0,$$
   since $T_n/N_n\in[0,1]$. $\square$

## 5. The adversary, and the selection probability

The environment may be adversarial and may use everything generated so far, the coins of
earlier episodes included, in choosing its record entries, in what it lets him observe, and so
in his later proposals and forecasts. All of that is inside $\mathcal F_k$ at episode $k$, and
(H2) is fairness *given* $\mathcal F_k$: what the environment cannot do is see the coin of
episode $k$ before it is tossed. After the toss it may react to it freely; the later terms
$\zeta_{k'}y_{k'}$ remain martingale differences because $y_{k'}$ and $s_{k'}$ need only be
$\mathcal F_{k'}$-measurable. The within-day order excludes two things that would break the
proof: a selection indicator fixed after the coin (then $b_k$ and $s_k$ are not
$\mathcal F_k$-measurable, and selecting only where the coin shows A makes every count
one-sided), and a forecast computed after the coin. Conditional fairness is essential; any
violation of (H2), a constant bias different from $\tfrac12$ included, can invalidate the
conclusion, and nothing but (H2) excludes one.

What Theorem B uses is that $s_k$ and $x_k$ are $\mathcal F_k$-measurable, that $C_k$ is
$\mathcal F_{k+1}$-measurable, and (H2). The selection probability plays no part in it: $p_k$
may depend on the past in any measurable way, may vanish, and need not be known to him or
hidden from him. Proposition C uses that $e_k$ and $p_k$ are $\mathcal H_k$-measurable and
$\Pr(s_k=1\mid\mathcal H_k)=e_kp_k$.

**Another filtration.** The proof of Theorem B stands with any increasing $(\mathcal G_k)$ in
the place of $(\mathcal F_k)$ for which $s_k$, $N_{k+1}$ and $x_k$ are $\mathcal G_k$-measurable,
$C_k$ is $\mathcal G_{k+1}$-measurable and (H2) holds given $\mathcal G_k$. The revealed prefix
alone does not meet the measurability conditions when a coin is revealed later than the next
episode; and fairness given the revealed prefix does not give fairness given a $\sigma$-algebra
that also contains the selection or other unrevealed information.

**Proposition C.** Assume (H0) and (H1). With probability one, on the event
$\{\sum_ke_kp_k=\infty\}$, $N_n\to\infty$.

*Proof.* Put $q_k:=e_kp_k$, $b_k:=1+\sum_{j\le k}q_j$, $b_{-1}:=1$, both
$\mathcal H_k$-measurable, and $Z_k:=(s_k-q_k)/b_k$, $\mathcal E_k:=\mathcal H_k$. Then
$|Z_k|\le1$, $Z_k$ is $\mathcal H_{k+1}$-measurable, $\mathbb E[Z_k\mid\mathcal H_k]=0$ by (H1),
and $\mathbb E[Z_k^2\mid\mathcal H_k]=q_k(1-q_k)/b_k^2\le q_k/b_k^2$. Along every path
$$\sum_k\frac{q_k}{b_k^2}\le\sum_k\frac{b_k-b_{k-1}}{b_kb_{k-1}}=\sum_k\Bigl(\frac1{b_{k-1}}-\frac1{b_k}\Bigr)\le1,$$
so $\sum_k\mathbb E[Z_k^2]\le1$. By Lemma 1, $\sum_kZ_k$ converges with probability one. Where
moreover $\sum_kq_k=\infty$, $b_k\to\infty$ and Lemma 2 gives
$b_n^{-1}\sum_{k\le n}(s_k-q_k)=(N_{n+1}-b_n+1)/b_n\to0$, so $N_{n+1}/b_n\to1$ and
$N_n\to\infty$. $\square$

## 6. What is not shown

- **That infinitely many episodes are selected.** Proposition C reduces it to
  $\sum_ke_kp_k=\infty$, which depends on him: on his proposal differing from slot $0$ at
  infinitely many episodes outside every stretch, with selection probabilities there that are
  not summable. An adviser who from some episode on proposes only the reference plan has
  $N_n$ bounded, and Theorem B then says nothing; nor do (L2), (L3).
- **A statement along every realisation.** The conclusion holds outside a null set, which
  depends on the environment and on the weight sequence, in contrast with `EXISTENCE.md`
  Theorem E1′, which holds along every realisation.
- **Weights not measurable before the coin, and all weights at once.** The theorem is for each
  $\mathcal F$-adapted sequence $x$ separately, hence for countably many together; it fails for
  $x_k:=C_k$.
- **A rate**, and anything about the density of the selected episodes.
- **That a physical coin satisfies (H2).** (H0) to (H2) are the model of the coin.
- **The identification with `Learner`.** That the selected A- and R-indicators and the forecast
  sequences of the run are the fields `sA`, `sR` and `fhat` is read off the Lean definitions
  and checked by no machine.
