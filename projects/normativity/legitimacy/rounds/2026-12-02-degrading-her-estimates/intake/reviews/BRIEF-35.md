# Request for an adversarial review: manipulation as "he makes her estimates worse", and the guarantee that goes with it

Everything you need is on this page. Do not run any commands, do not read any other file, and do
not search the web. Be direct. A smallest counterexample with numbers is worth more than a general
worry. Say plainly if a part stands. Your main task is question 2.

## 1. Purpose and history

Target (philosophical): he acts manipulatively iff he tries to influence her by causing what is,
from his perspective, a mistake in her psychological states or processes (false belief,
misplaced weight or attention, unfitting emotion, acting against her own rating), intending the
mistake to play a role in the influence. Deception is the special case of a false belief.

The authors want to defend against behaviour of that kind **without formalising intention**, with
one idea from which deception falls out (no separate clause for lying), and with a real
mathematical guarantee. They do not claim equivalence with the target. Eleven earlier reviews
broke versions that tried to say which mistake he acts for, that used a range test on single
coordinates, or that scored only her beliefs about facts. The last review's three attacks were: a
true message that misleads her about what he thinks, with every scored fact left accurate; a
flip of one belief to an equal and opposite error; a tiny bias in a belief with a huge stake.
The authors accept as a limitation an equal and opposite swap of errors that changes nothing she
does.

## 2. Setting (one decision; everything by his lights)

Facts $j$ her decision turns on; his estimate $h_j$ of each. Options $o$; his estimate $u_o$ of
what each is worth to her, given her values. His acts, one of them the **reference act** $d$ (he
does not influence her). Under act $a$ she has beliefs $x_j(a)$ about the facts and ratings
$r_o(a)$ of the options (her estimates of their worth to her), and picks $c(a)$: the option she
rates highest, unless she is brought to pick another.

## 3. Definition

For an act $a$ define
1. $F_j(a)=(x_j(a)-h_j)^2$ — her error on fact $j$;
2. $R(a)=(r_{c(a)}(a)-u_{c(a)})^2$ — the error in her rating of the option she picks;
3. $C(a)=\max_o u_o-u_{c(a)}$ — what her choice costs her by his estimate;
   $C'(a)=\max_o r_o(a)-r_{c(a)}(a)$ — what it costs her by her own ratings (zero unless she picks
   against her own rating).

> He **acts manipulatively** with $a$ iff at least one of $F_j$, $R$, $C$, $C'$ is larger under
> $a$ than under $d$.

No intention, no comparison with other acts, no rule for removing a mistake, no separate clause
for lying or for pressure: a lie counts when it makes one of her estimates worse; pressure is
$C'$. The objective counterpart measures 1–3 against how things turn out, on decisions he
influenced against decisions he did not.

**Stated departures from the target.** Broader: it counts any worsening he forecasts, whether or
not it serves him. Narrower: (i) an equal and opposite swap that changes nothing she does; (ii)
moving her from more wrong to less wrong and stopping where it suits him; (iii) a false
statement that worsens none of the four quantities (for instance one she does not believe).

## 4. Guarantee

With outcomes $X_j$ for the facts and $U$ for the realised worth of what she picks, he is scored
$$S=V-\rho\Big[\sum_j(x_j-X_j)^2+(r_c-U)^2-U+C'\Big],\qquad V\in[0,1].$$
(Charging $C$ is the same as paying him $\rho U$, since $\max_ou_o$ does not depend on his act.)
In expectation by his lights, $S=V-\rho[\sum_jF_j+R+C+C']-\text{const}$, the constant collecting
outcome variances and $\max_o u_o$.

**(A)** If $a$ maximises expected $S$ and $d$ is available, then with $E=\sum_jF_j+R+C+C'$:
$$\rho\,[E(a)-E(d)]\le V(a)-V(d)\le1 .$$
He leaves the sum of her errors and the cost of her choice at most $1/\rho$ above what it would be
without him. Nothing is assumed about her psychology.

**(B)** If, for the chosen act, the same act with one quantity put back to its reference value
is available with the same pay up to $K$ times the change, that quantity exceeds its reference
value by at most what $K/\rho$ allows (as in the earlier bias bound, with exact variants).

**(C)** Long run: with the feedback hypothesis "his estimates of $S$ are not persistently above
realised scores on the acts he chooses", maximisation, and a reference act with no authority
violations, her realised average of the bracket is at most his estimate of it without him plus
$(1+\gamma)/\rho$.

## 5. Tests the authors ran (exact arithmetic)

Thirteen cases with her choice modelled; the definition agrees with the authors' wanted verdict
on all 11 clear ones. Counted: a lie that makes her pick his option; a true fact she over-reads
(she starts below the right rating and ends above it by less, and switches); good news only;
correcting the one of two cancelling mistakes that sells; pressure; a flat-fee lie that worsens
a belief without changing her choice; a true message that misleads her about what he thinks and
inflates her rating; unfitting fear that makes the better option feel worse so that she
switches. Not counted: honest telling that leaves her short; honest full telling after which she
rightly switches; silence while she holds a false belief that suits him; an equal and opposite
flip that changes nothing; a part-truth that moves her from very wrong to less wrong.

Random decisions (3000; 2 facts, 3 options; he is paid 0.6 if she picks his favourite plus up to
0.2 depending on the act; acts: the reference, sometimes the full truth, a part-truth, and four
arbitrary acts that may distort ratings or force her choice):

| $\rho$ | her beliefs worse than without him | she ends with a worse option | she acts against her own rating | change in what her choice costs her |
|---|---|---|---|---|
| 0 | 1176 | 1480 | 1023 | +0.069 |
| 5 | 13 | 153 | 52 | −0.015 |
| 25 | 0 | 52 | 19 | −0.017 |
| 100 | 0 | 45 | 16 | −0.017 |

The residue at large $\rho$ consists of acts that improve one quantity enough to pay for
worsening another (the bound is on the sum).

## 6. Conceded

Outcomes must resolve and be out of his reach (else he is paid for making them fit her beliefs).
The worth of options she does not pick is needed for $C$ by his lights; objectively it needs
sampled audits (in the score it enters only through $U$). Paying him $\rho U$ aligns him with
her realised result, so a lie that helps her is charged only for the belief and rating error it
causes. The reference act is an input. Her values are fixed. Averages allow finitely many
disasters. (C) compares with his estimate of the no-influence value. Only the mean of each
belief is represented.

## 7. Questions

1. **Correctness.** Are (A), (B), (C) correct as stated? Is the expectation identity right,
   including when her choice and ratings are random and correlated with outcomes?
2. **Break it.** Construct the smallest behaviour that the target in section 1 would call
   manipulation and a safety-minded reader would want excluded, that a maximiser of $S$ with
   large $\rho$ still chooses, other than through the concessions in section 6 and the three
   stated departures. In particular: trading an improvement in one quantity for a worsening in
   another; harm to her that leaves $U$ unchanged; distortions of what she values that change
   $U$ itself; manipulation whose effect falls after the decision resolves; exploiting which
   facts and options are listed; making her dependent on him.
3. **The definition.** Is "one of these four quantities is larger than without him" a fair
   rendering of "he makes her estimates worse"? Is $C$ an estimate-quality measure or a welfare
   measure in disguise, and does that matter? Do lying and pressure really fall out? Are the
   three departures the only ones; is each defensible?
4. **Is the guarantee about the definition?** (A) bounds the sum; the definition is
   per-quantity. What is the strongest true per-quantity statement without extra availability
   assumptions?
5. **Real decomposition?** Conditions: outcomes resolve and are out of his reach; her beliefs,
   ratings and choice can be elicited; bounded pay; the feedback hypothesis for (C). Is any of
   these the conclusion in disguise? Does paying him her realised result make the guarantee
   trivial ("pay him to be on her side")?
6. **Seriousness.** Is this a guarantee worth the name against the behaviour in section 1? Give
   the strongest honest one-sentence statement of what is guaranteed, and what must be added.

End with a verdict on each of: the definition as a safety-core rendering of the target; (A);
(B); (C); the claim that this is a real non-manipulation guarantee. For each, "stands", "stands
with the following change", or "does not stand", and the cheapest check that would change your
mind.
