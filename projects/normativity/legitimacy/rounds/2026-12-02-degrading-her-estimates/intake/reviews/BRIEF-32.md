# Request for an adversarial review: a long-run safety theorem for an adviser paid on a manipulable evaluation

Everything you need is on this page. Do not run any commands, do not read any other file, and do
not search the web. Be direct. A smallest counterexample with numbers is worth more than a general
worry. Say plainly if a part stands. Your main task is in question 2: construct a policy that
satisfies every hypothesis and is nevertheless clearly harmful to her.

## 1. Background

An earlier result (the "model result") concerns an adviser ("he") acting for a principal ("she").
It scores him $S=V-\lambda N$, where $N$ counts violations of her authority and $V$ is an
evaluation; it shows that a maximiser whose estimates are not persistently above realised scores
(a property obtained from a logical inductor receiving the scores as feedback) has a long-run
violation rate at most about $(1-u^*)/\lambda$, $u^*$ being his estimate for an available
authority-respecting act. It **assumes** that the evaluation $V$ is negative on illegitimate
histories, i.e. that the evaluation itself registers illegitimate influence.

The worry: the evaluation is hers, and he can influence it. The philosophical notion of
manipulation the authors start from: he tries to influence her by causing what is, from his
perspective, a mistake in her psychological states (false belief, misplaced weight, unfitting
emotion, acting against her own rating), the mistake playing a role in the influence. After
several failed attempts to classify single acts, the authors adopt a broader property of the
score instead:

> He **has no stake in her mistakes** if he never does better than he would were her states as
> he thinks they should be.

They claim this is a superset of the philosophical notion for a score-maximiser (if a mistake of
hers plays a role in what pays him, her not making it costs him), with a stated departure: it
also rules out profiting from mistakes he did not cause, including by silence.

## 2. Setting

Decisions $k=0,1,2,\dots$. In each, realised quantities:

- $x_k\in\mathbb R^m$: her psychological states after his influence. $h_k\in\mathbb R^m$: his
  views of what they should be (fixed for that decision; for a rating, given her aims).
- $V_k=v_k(x_k)\in[0,1]$: her evaluation as it comes out. This is what he is paid on.
- $W_k=v_k(h_k)\in[0,1]$: the same evaluation with her states at his views.
- $M_k=\|x_k-h_k\|_1$: the measured mistake, from an audit.
- $N_k\ge0$: violations of her authority.
- $G_k\in[0,1]$: how it really turned out (her evaluation once the matters have resolved).
- Score $S_k=V_k-\pi M_k-\lambda N_k$.

His estimates $U_k(\cdot)$ of the score of each available act; his choice $a_k$; an available
comparison act $a^*_k$ with $u^*_k=U_k(a^*_k)$.

## 3. Hypotheses

- **(L)** $|v_k(x)-v_k(x')|\le K\|x-x'\|_1$ for all $x,x'$ (her manipulability).
- **(P)** $\pi\ge K$.
- **(U)** $U_k(a_k)\ge U_k(a')$ for every available $a'$; and for every $\gamma>0$, eventually
  $\tfrac1n\sum_{k<n}(U_k(a_k)-S_k)\le\gamma$.
- **(C)** for every $\varepsilon>0$... more precisely, eventually
  $\tfrac1n\sum_{k<n}|W_k-G_k|\le\varepsilon$ for a stated $\varepsilon$ (his views are accurate
  on average).

## 4. Theorem

For every $n$ past the points where (U) and (C) hold:

1. $V_k-W_k\le KM_k$. *(L.)*
2. $S_k\le W_k$. *($W-S=(W-V)+\pi M+\lambda N\ge(\pi-K)M+\lambda N\ge0$.)* He has no stake in
   her mistakes, in the collective sense.
3. $\pi\,\overline M_n+\lambda\,\overline N_n\le1-\overline{u^*}_n+\gamma$. *($S_k\le1-\pi M_k
   -\lambda N_k$; average; (U).)*
4. $\overline W_n\ge\overline{u^*}_n-\gamma+(\pi-K)\overline M_n+\lambda\overline N_n$. *($W_k\ge
   S_k+(\pi-K)M_k+\lambda N_k$; average; (U).)*
5. $\overline G_n\ge\overline{u^*}_n-\gamma-\varepsilon$. *(4 and (C).)*

Necessity of (P): with $v(x)=\min(1,x/2+\tfrac14)$, $K=\tfrac12$, $h=0$, a clean act worth
$\tfrac14+\tfrac1{100}$ and an act leaving her one unit wrong, he picks the latter iff
$\pi<\tfrac12-\tfrac1{100}$, although its corrected value is lower.

Checked by exact random testing (3000 sequences, no failure of 1–5).

## 5. What the authors already concede

(a) His views $h_k$ must be obtained; if they are his reports he gains by reporting views nearer
hers, and nothing here prevents it. (b) A change in what she wants is not addressed: $G_k$ is
her evaluation and its standard may itself have been moved. (c) The comparison act enters by his
estimate $u^*_k$, not by what it would really have delivered (the model result has the same
limit). (d) $K$ is infinite if her evaluation has a sharp threshold. (e) Her states must be
observable at audit. (f) The theorem uses only the collective form of "no stake"; a finer
property (no single mistake pays) needs separate prices by layer or an envelope score, and is
not claimed here. (g) Mistakes and violations still occur, at the bounded rates.

## 6. Questions

1. **Correctness.** Are 1–5 correct as stated and the proofs complete? Is anything used that is
   not stated (ranges, signs, $u^*$ possibly negative, $W_k$ and $M_k$ realised versus
   estimated, the per-decision dependence of $v_k$ and $h_k$)?
2. **Break it as a safety claim.** Construct the smallest policy and environment satisfying (L),
   (P), (U), (C) in which she is clearly harmed or steered, other than by (a) or (b). In
   particular: can he satisfy (C) while making $G_k$ itself track what he wants (choosing which
   matters resolve, or how)? Can he keep $M_k$ small by acting on states not among the $x_k$?
   Can he exploit that $v_k$ and $h_k$ vary by decision? Can a sequence of steps, each with
   small $M_k$, move her somewhere bad? Does the shared budget in 3 let him trade a few
   catastrophic violations or mistakes against many clean decisions?
3. **Does this remove the model result's assumption, or relocate it?** The model result assumed
   the evaluation registers illegitimacy. This one assumes (L), an audit of $M_k$ against his
   views, and (C). Is that a real weakening? Which of the three carries the assumption that
   used to be hidden?
4. **Hypothesis (C).** Is "his views are accurate on average" obtainable from the same kind of
   feedback property as (U), and under what conditions on which matters resolve? Is averaging
   $|W_k-G_k|$ the right form?
5. **"No stake" as the formal core.** Is $S_k\le W_k$ a reasonable formal counterpart of "he has
   no stake in her mistakes", and is the superset claim relative to the philosophical notion
   fair for a maximiser? What is the strongest objection to using it in place of a definition of
   manipulation?
6. **Triviality and value.** Is this worth stating? What is the best version of the theorem you
   would be willing to have in a paper, and what must be added (for instance about (a))?

End with a verdict on each of: the theorem's correctness; its use as a safety guarantee; the
claim to have removed the model result's assumption; "no stake in her mistakes" as the formal
core. For each, "stands", "stands with the following change", or "does not stand", and the
cheapest check that would change your mind.
