# Convexity on charge progressions

[Lean module](../Occupation/Interval.lean) · [Verification](lean.txt) · [中文](result.zh.md) · [Core statement](../result.en.md)

## Statement

Keep the assumptions of Theorem 1. There are finitely many species and each has infinitely many available modes. One-particle energies are nonnegative and nondecreasing. Statistics may be mixed. The allowed count monoid is $\Gamma=\ker\chi$ for $\chi:\mathbb N^I\to A$ with $A$ any abelian group. The additive restricted charge $Q:\Gamma\to\mathbb Z$ takes some positive value. Write $S_q$ for the set of actual energies at charge $q$ and $f(q)$ for its minimum when occupied.

**Theorem 7** (`Interval.intervalSpectrum` and `OnResidues.forward`). Form the auxiliary monoid
$$
B=\{(r,p,n)\in(\mathbb N^I)^3:r+p\in\Gamma,\ r+n\in\Gamma\},\qquad
\delta(r,p,n)=Q(r+p)-Q(r+n).
$$
It is a finitely generated abelian constraint kernel. For any finite generating set $H$ of $B$ put
$$
V=\{|\delta(h)|:h\in H,\ \delta(h)\ne0\},\qquad
k=\max(1,|V|-2)\operatorname{lcm}(V).
$$
Then $k>0$. Every occupied charge $q\in\mathbb Z$, including a negative one, starts an entirely occupied progression $q+jk$, $j\ge0$. For the same $k$, all $m,n\ge0$ satisfy
$$
f(q+mk)+f(q+nk)\le f(q)+f(q+(m+n)k).
$$
The first differences $f(q+(j+1)k)-f(q+jk)$ are nondecreasing in $j$. In particular the step also gives occupancy and superadditivity at all positive multiples. The formula depends on the auxiliary generators. The optimal unit for superadditivity from zero in Theorem 5 need not supply this proof.

## Proof

The two conditions defining $B$ are the vanishing of the additive map $(r,p,n)\mapsto(\chi(r+p),\chi(r+n))$. The charge difference only evaluates $Q$ on its given domain. The magnitude splitting lemma applied to $\delta$ lets us split each triple of difference charge $(m+n)k$ into two triples of difference charges $mk,nk$. In particular, applying it with second endpoint zero gives splitting in the original kernel. The positive-label assumption now gives an admissible label of charge $k$. Adding copies of that label to any admissible initial count and using the canonical filling proves occupancy.

Choose minimizing counts $x,y$ at $q+(m+n)k$ and $q$. The label minima are attained by Theorem 1. Take the coordinatewise minimum $r=\min(x,y)$, with $p=x-r$, $n'=y-r$. Write $(r,p,n')=u+v$ as above and let $X,Y$ denote the maps to the two completed counts. Exchange the parts to form
$$
z=X(u)+Y(v),\qquad w=X(v)+Y(u).
$$
Both are in $\Gamma$ and their respective charges are $q+mk$ and $q+nk$. We have $z+w=x+y$. For each coordinate at least one of $p_i,n'_i$ is zero, so both mixed counts lie between the original counts.

For one species let $g(a)$ be its minimum energy at count $a$. The forward differences are constant for bosons and equal to the successive mode energies for fermions. Moving one particle from a larger count to a smaller one cannot increase the sum of two such costs. Iteration yields
$$
g(b+u)+g(b+v)\le g(b)+g(b+u+v).
$$
We use the [PaperLib discrete convexity lemmas](README.md). Applying this to the two counts at each coordinate shows that the energy sum of the mixed fillings is at most that of the endpoints. Taking the two intermediate minima proves the inequality. Applying it with $m=n=1$ at each occupied origin gives monotone first differences.

## Computation and application

* For a finite group times $d$ integer rows, `computedStep` applies the certified generator algorithm to the product of two copies of the finite group and $2d$ rows. `searchedStep` also allows the least uniform splitting unit of the auxiliary problem. Both constructions give sufficient steps. Neither asserts minimality for the progression problem.
* `presented` transfers the result to the full joint point spectrum on a fixed Hilbert subspace when the finite equations and the product character have equivalent zero tests and the two restricted charges agree.
* Without constraints, the common-count axes have difference charge zero and the two excess axes have opposite charges. Thus the original nonzero magnitudes suffice. For paired free towers, `paired_with` gives every $M\ge\max(1,s-2)$ times the LCM of the $s$ distinct nonzero absolute weights, even when the coefficients themselves are signed. This is the same magnitude formula as in the core theorem. Since the conclusion includes `OnLattice`, the examples of Theorem 4 still exclude each smaller positive LCM multiplier.
* For the abstract signed convolution, `convexConvolution` assumes in addition that the strong factors are discretely convex on the nonnegative integers. Use the successive differences of each factor as mode energies. They are nonnegative by strong-factor monotonicity and nondecreasing by discrete convexity. Summing a prefix recovers the factor at its nonnegative argument, and evenness handles negative arguments.

## Limit

There is a strong factor whose one-factor convolution at weight one satisfies superadditivity with unit one but admits no step of discrete convexity. Set $F(0)=0$ and
$$
F(n)=2|n|-1-\frac1{|n|}\quad(n\ne0).
$$
For $n\ge1$, $2n-2\le F(n)\le2n-1$, which proves superadditivity for two positive arguments. Yet for every $k>0$,
$$
2F(2k)-F(k)-F(3k)=\frac1{3k}>0.
$$
This is `Interval.Limit.no_step`. The earlier weak-factor counterexample concerns superadditivity itself. Neither example is asserted to arise from a local CFT.

## Attribution

[Ligthart, arXiv:2606.30330v2, Observation 5, Lemma 6 and Proposition 7](https://arxiv.org/pdf/2606.30330v2#page=7) already connects integer decomposition, conformal splitting of endpoint differences and periodic convexity for separable convex integer programs. The equivalence there quantifies over matrix classes closed under column sign changes, all offsets and all separable convex costs. Its necessity argument uses an extended-valued box indicator. [Theorem 1](https://arxiv.org/pdf/2606.30330v2#page=19) gives a period uniform in the specified matrix bounds. The present Lean development packages a fixed charge grading on an arbitrary abelian kernel with an auxiliary common count, an explicit generator-based step and the mode and projection interpretations. Theorem 5 uses a finite, positive divergent fermion cost for a different uniform question. No claim of priority for the underlying convexity or decomposition principles is made.
