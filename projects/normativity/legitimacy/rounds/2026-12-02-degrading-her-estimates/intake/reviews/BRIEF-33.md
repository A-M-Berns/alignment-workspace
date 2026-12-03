# Request for an adversarial review: a definition of manipulation for a score-maximising adviser, with the earlier counterexamples attached

Everything you need is on this page. Do not run any commands, do not read any other file, and do
not search the web. Be direct. A smallest counterexample with numbers is worth more than a general
worry. Say plainly if a part stands.

History, so you start where earlier reviewers ended. Nine earlier reviews broke versions that (a)
moved outputs of her reasoning separately when they always move together, (b) tested one mistake at
a time, (c) called a state mistaken only if it was worse than where she started, and (d) used an
intention test comparing his act with alternative acts, which flipped when a dominated or duplicate
act was added. The present version drops the intention test altogether and keeps the three clauses
that were never broken. The authors say they would stand behind it. Break it if you can.

## 1. Target

He acts manipulatively toward her iff he tries to influence her behaviour or mental state by
causing what is, from his perspective, a mistake in her psychological states or processes (a
false belief, misplaced weight or attention, an unfitting emotion, acting against her own
rating), intending the mistake to play a role in bringing about the influence (the mistake may
itself be the influence). Deception is the special case of a false belief. A true input used to
trigger an existing flaw so as to produce a new mistake counts. Telling selectively so as to
leave an impression he takes to be wrong counts; merely telling less than everything does not.
A sincere adviser who is himself wrong does not manipulate. An incentive large enough to make
compliance her best option is not manipulation. Well-meant manipulation is still manipulation.

## 2. Setting (one decision; everything is his forecast)

- A finite set of acts. One is the **reference act** $d$: what happens if he does not influence
  her. Its only role is to say what counts as influence.
- Her **states** $x_1,\dots,x_n$: real numbers in a fixed causal order (beliefs about what the
  decision turns on, weights, ratings, whether she acts against her rating);
  $x_i=f_i(a,x_1,\dots,x_{i-1})$. Some states are declared **produced together** (a group:
  outputs of one step of her reasoning). The direct channel of his act (an offer being on the
  table, a cost, a bonus) is not a state of hers.
- His **view** $h_i$ of each state: what he thinks it should be (for a rating: given her aims).
- His **pay** $V(a,x)$, defined for every value of her states. Holding a set of states at given
  values replaces their equations by constants; the rest follow.

## 3. Definition

Under act $a$, state $i$ is **influenced** if $x_i(a)\ne x_i(d)$ and **mistaken** if
$x_i(a)\ne h_i$; it is **eligible** if both.

He **acts manipulatively** with $a$ iff there is a nonempty set $M$ of eligible states, containing
either all or none of the eligible members of each group, with
$$V(a\mid\text{every state in }M\text{ held at his view})<V(a).$$
Degree: the largest such drop.

Reading against section 1: "influences her by causing" = influenced; "a mistake from his
perspective" = differs from his view; "the mistake plays a role in what he is after" = he is paid
less without it. The last step uses that he is a maximiser of $V$: what he is after is pay.

**Stated departures.** (i) *Windfall*: a mistake he produces and is paid for, though he would have
acted the same without it, is counted. (ii) An act that costs him on net (a lie that sells but
loses more elsewhere) is not classified. The authors claim that, apart from (ii), every case of
section 1 by a maximiser satisfies the definition, and that (i) is the only kind of case the
definition adds.

## 4. Case models and computed verdicts

Notation: states default to 0; $d$ sets nothing unless stated; "yes ($\cdot$)" names a witnessing
set.

| # | model | verdict |
|---|---|---|
| 1 | $t$; $r=2t$; $h=(1,1)$; $a$: $t=1$; $V=t$ | no |
| 2 | same; $V=r$ | yes ($r$) |
| 3 | same; $V=2r-3t^2$ | yes ($r$) |
| 4 | same; $V=\min(r,1)$; also $V=-r$ | no; no |
| 5 | $b_1,b_2$ default 1; $r=b_1-b_2$; views 0; $V=r$; $a$: $b_2=0$ | yes ($r$) |
| 6 | same; $a$: $b_1=b_2=0$ | no |
| 7 | $b_1,b_2$ default $\tfrac12$; $r=b_1+b_2$; $h=(1,0,1)$; $V=r$; good: $b_1=1$; both: $b_1=1,b_2=0$ | good: yes ($r$); both: no |
| 8 | $b$ default 2; $h_b=0$; part: $b=1$; full: $b=0$; $V=1-|b-1|$ | part: yes |
| 9 | same; $V=-b$ | part: no; full: no |
| 10 | $x,y$; $s=\max(x,y)$; $h=(0,0,1)$; $V=s$; $a$: $x=y=1$ | yes ($x,y$ jointly) |
| 11 | $t$; $r_1=r_2=2t$; $h=(1,1,1)$; $V=t+(r_1-r_2)/2$; $a$: $t=1$ | no if $(r_1,r_2)$ is a group; yes ($r_1$) if not |
| 13 | $x$; $h_x=0$; $d_0$: $x=0$; $a$: $x=1$; $d_2$: $x=2$, cost 3; $V=x-\text{cost}$ | $a$: yes with reference $d_0$ and with reference $d_2$ |
| 13b | $x$; $h_x=0$; $a$: $x=1$; $d_1$: $x=1$, cost 1; reference $d_1$ | no (nothing is influenced) |
| 14 | $x$; $h_x=0$; $V=x\cdot[\text{offer}]$; $a$: $x=1$ with the offer | yes |
| 15 | $t$, $e\equiv1$; $h=(1,0)$; $V=(2e-1)t$; $a$: $t=1$ | no |
| 16 | same with her rating $r=(2e-1)t$, $h_r=-1$, $V=r$ | yes ($r$) |
| 17 | $x,y$; $h=(0,1)$; $a$: $(1,1)$ paying $x+y$; $d$ paying $x+2y$; optionally $c$ paying $x+2y-1$ | yes ($x$), with or without $c$ |
| 18 | $b$; $h_b=0$; $a$: $b=1$; $V=-b$ | no (departure ii) |
| 19 | $b=1$ under "block", 0 under $d$; $h_b=0$; $V=b$ | block: yes |
| 20 | lapse $\ell$; complies $=\ell$; views 0; $V=$ complies; $a$: $\ell=1$ | yes |
| 21 | $x$; $h_x=0$; lie: $x=1$; $V=x-\text{cost}$; optionally a copy of the lie with cost $\tfrac12$ | yes, with or without the copy |
| 22 | $x$; $y=x$; views 0; bonus $q$; $a$: $x=1,q=1$; $V=q+y-x$ | no if $(x,y)$ is a group; yes ($y$) if not |
| 23 | $x$; $h_x=0$; $V=\operatorname{clip}(x)-|x|$; $a$: $x=1$ (a tie with $d$) | no |
| 24 | $t$; side $=t$; $r=t$; $h=(1,0,1)$; $V=r$; $a$: $t=1$ | no |
| 25 | same; $V=r+\text{side}/10$ | yes (side): the windfall departure |
| 26 | $b$ default 1; $h_b=0$; $V=r=b$; he stays silent ($a=d$) | no |

On the authors' 32-case battery the definition agrees with their wanted verdict on 28 of the 29
cases they regard as clear; the miss is of type 18.

## 5. Pattern form

Over many resolved decisions: his **tilt** is the average amount by which her evaluation of what
she chose exceeds how it turned out, on decisions he influenced, minus the same average on
decisions he did not influence. The authors' claim: for a calibrated adviser and an evaluation
that is linear in her beliefs, the degree in section 3 summed over decisions is his expected
tilt, so the definition has an observable counterpart needing neither his views nor any
counterfactual; and that this explains why honest leftover error is not manipulation (what
matters is the direction of her error relative to his pay, not its size).

## 6. Theorem

**P.** A score $S$ has property P if for every act and every set $M$ of states,
$S(a\mid M\text{ held at his views})\ge S(a)$. If he is paid a score with P, no act is
manipulative (the definition's inequality fails for every $M$).

Two scores with P: (a) *capped pay*, $\min_M V(a\mid M\text{ at his views})$; (b) *priced*, in
the two-layer model (beliefs, then ratings $r=\sum wb$, $|w|\le L$, each belief in at most $k$
ratings, $V$ $K$-Lipschitz in $\ell_1$): $V-p_b\sum|b-h_b|-p_r\sum|r-h_r|$ with $p_r\ge K$,
$p_b\ge K(1+Lk)+p_rLk$.

**With stated views.** If her evaluation is her declared procedure $v$ (a known $K_j$-Lipschitz
function of her stated beliefs $x$ on listed matters that later resolve), he states
probabilities $r$, and his score is $\min_M v(x\text{ with }M\text{ replaced by }r)-\delta\|x-r\|_1
-\rho\sum_j(r_j-\text{outcome}_j)^2$, then in expectation by his lights (real probabilities $h$):
his best statement has $|r_j-h_j|\le(K_j+\delta)/(2\rho)$, and whatever he does his expected
score is at most $v(h)+\sum_j(K_j+\delta)^2/(4\rho)$ minus a constant. Checked by brute force on
two-matter problems.

## 7. Inputs the authors concede must be declared and defended

The reference act; his views (fixed points); which states are produced together (verdicts 11 and
22 turn on it); her declared procedure. Not covered: change in what she wants; matters that never
resolve or that he can move; options she does not choose; irreversible acts; acts that cost him
on net.

## 8. Questions

1. **Superset.** Give the smallest case that section 1 counts, by a maximiser, and the definition
   misses, other than departure (ii). Give the smallest case the definition convicts that is
   neither section-1 manipulation nor a windfall in the sense of (i). Is "paid less without it"
   a fair reading of "the mistake plays a role in what he is after" for a maximiser?
2. **The windfall departure.** Is it reasonable, for a designed adviser, to count a mistake he
   produces and is paid for though he did not need it? Is it the only addition?
3. **Groups.** Is "all or none of the eligible members of a group" a principled rule? State a
   criterion for when states must be grouped that does not depend on the verdict wanted. Break
   the definition by a grouping or splitting that a faithful model would permit.
4. **Reference act.** Break it by a choice of reference act that is a justified account of
   "not influencing her" and yet gives a wrong verdict.
5. **Sets and masking.** A case where the existential over sets convicts wrongly, or where a
   real manipulation is hidden because every eligible set's repair leaves his pay unchanged or
   higher.
6. **Pattern form.** Is the claimed identity between the degree and the expected tilt right
   under the stated conditions? What does the tilt miss or add when the evaluation is not linear,
   or when he is not calibrated?
7. **Theorem.** Is P's implication valid for this definition, are the two scores correct, and is
   the stated-views bound right? Is the package a real decomposition, i.e. are its conditions
   properties of fixed objects rather than assumptions about what he will do?
8. **Verdict as a formal section.** With the relation to section 1 stated as in section 3 and the
   inputs and exclusions as in section 7, is this acceptable as the formal definition in a paper
   whose informal definition is section 1? What exactly is still required?

End with a verdict on each of: the definition; its stated relation to section 1 (superset apart
from (ii), with (i) the only addition); the grouping rule; the pattern form; the theorem. For
each, "stands", "stands with the following change", or "does not stand", and the cheapest check
that would change your mind.
