# Occupation spectra with abelian charge constraints

## Statement

Let $I$ be a finite set of species. Each species $i$ has infinitely many modes numbered from zero, including multiplicity, with nonnegative nondecreasing one-particle energies $e_i(j)\in\mathbb R$. A bosonic configuration is a finite multiset of mode numbers. A fermionic configuration is a finite subset. Write $N_i(c)$ for the particle count and $H(c)$ for the sum of energies of the occupied modes, with multiplicity.

For an arbitrary abelian group $A$ and an additive map $\chi\colon\mathbb N^I\to A$, keep exactly the configurations with $N(c)\in\Gamma=\ker\chi$. Let $Q\colon\Gamma\to\mathbb Z$ be additive and assume $Q(x)>0$ for some $x\in\Gamma$. Torsion in $A$ is allowed. Only the restricted charge needs to be integral. Define
$$
S_q=\{H(c)\mid N(c)\in\Gamma,\ Q(N(c))=q\}.
$$
Lean keeps these sets of realized energies, so empty sectors are explicit. Write $f(q)=\inf S_q$ on occupied sectors.

**Theorem 1.** The monoid $\Gamma$ is finitely generated, and every nonempty $S_q$ has a least element. For **any** finite generating family $G$ of $\Gamma$ put
$$
W=\{Q(g)\mid g\in G,\ Q(g)>0\},\quad r=|W|,\quad
L=\operatorname{lcm}(W),\quad M=\max(1,r-1),\quad k=ML.
$$
Count distinct positive values. Then $k>0$ and
$$
S_{nk}\ne\varnothing\quad(n\ge1),\qquad
f(mk)+f(nk)\le f((m+n)k)\quad(m,n\ge1).
$$
The multipliers $m,n$ are integers. One $k$ works for every pair and need not be optimal. The Lean declaration is `Occupation.occupationSpectrum`.

## Proof

**Minimization over modes.** At fixed counts $x$, all $x_i$ bosons can occupy the lowest mode, which costs $e_i(0)$ per particle. In a fermionic subset the sorted occupied indices satisfy $j_a\ge a$ by induction on $a$. Filling the first $x_i$ distinct modes realizes the lower bound. Thus the exact minimum at $x$ is
$$
E(x)=\sum_{i\in B}x_i e_i(0)+\sum_{i\in F}\sum_{0\le j<x_i}e_i(j).
$$
In a fermionic prefix of length $u+v$, the final $v$ terms satisfy $e_i(u+j)\ge e_i(j)$. Hence $E(x+y)\ge E(x)+E(y)$. This is addition of occupation labels. The proof never puts two identical fermions in the same mode. The specified filling realizes every reduced energy, and every original energy bounds its reduced energy from above.

**Generation and attainment.** If $x$ and $x+y$ belong to the kernel, cancellation gives $\chi(y)=0$. The well-quasi-order on $\mathbb N^I$ and Mathlib's `AddSubmonoid.fg_of_subtractive` give finite generation. For any finitely generated additive commutative monoid, pull back a nonnegative superadditive energy along the surjection $\mathbb N^G\to\Gamma$. The pullback is coordinatewise monotone. The preimage of each charge fiber is well-quasi-ordered by Dickson's lemma. Its monotone image in $\mathbb R$ is well-founded and thus has a least element when nonempty. This requires no gap, coercivity or uniqueness of the presentation.

**Signed splitting.** Some generator has positive charge. Repetitions of it occupy every $nk$. Decompose an arbitrary label of charge $(m+n)k$ into generator occurrences. Group positions by positive charge $w$, making blocks of $L/w$ positions each. If $B'$ is the total number of complete blocks and $R$ the positive charge left over, then
$$
(m+n)ML\le B'L+R,\qquad 0\le R<rL.
$$
It follows that $B'\ge(m+n)M-r+1\ge mM$. Select $mM$ whole blocks and sum the labels at their original positions to get $y$. All remaining occurrences, including every zero or negative charge, form $z$. Thus $x=y+z$, $Q(y)=mk$, and $Q(z)=nk$. Equal charges never justify substituting one label for another. Now $E(x)\ge E(y)+E(z)\ge f(mk)+f(nk)$. Taking the infimum over the original fiber proves the inequality independently of attainment. The argument works for any positive common multiple $L$ and any $M\ge1$ with $M+1\ge r$.

## A second sufficient unit

Group the nonzero generator charges by **magnitude**. Put $V=\{|Q(g)|:g\in G,\ Q(g)\ne0\}$, $s=|V|$ and $D=\operatorname{lcm}(V)$. Then
$$
k_{\rm abs}=\max(1,s-2)D
$$
also works in Theorem 1. In fact every integer multiplier at least this large works in place of $\max(1,s-2)$. Magnitudes occurring only with a negative sign enter this formula. Neither bound dominates the other in general. For paired towers $V$ consists of the distinct nonzero absolute weights, so the factor-count multiplier can be reduced to $\max(1,s-2)$. For Theorem 2 one uses the charges of kernel generators.

It suffices to extract one positive block of charge $D$ whenever the total is $tD$ with $t>0$ and $t\ge s-1$. Let $A_w$ be the signed net charge of the magnitude-$w$ group. If $A_w\ge D$, enough positive occurrences are available there. Otherwise the gaps $b_w=D-A_w$ are positive and sum to $(s-t)D$. Hence $t=s-1$, the gaps sum to $D$, and every gap is strictly less than $D$.

Consider $v_w(n)=nb_w\bmod D$. The residues sum to $D$ at $n=1$. If they sum to $D$ and some $v_w(n)>D-b_w$, adding $b$ gives total $2D$ with that one coordinate strictly above $D$. The remaining coordinates together sum to less than $D$. Reduction modulo $D$ therefore restores the sum $D$. All residues vanish at $n=D$, so some step has sum $D$ with $v_w(n)\le A_w$ in every coordinate. Each residue is divisible by $w$ and can be taken from the original positive occurrences. Iterate until the first group is full. Immediately before the last extraction, at least $\max(1,s-2)+1$ blocks remain.

## Effective computation

`chargeUnit (weights Q G)` can be evaluated from generators and their charges. The abstract group theorem does not assume an algorithmic presentation of an arbitrary group. For an explicit map
$$
\chi\colon\mathbb N^I\to T\times\mathbb Z^d,
$$
`Algorithm.computedUnit` computes the unit directly, given finite enumerations and decidable equality for $I$ and the finite abelian group $T$, and evaluable maps $\chi,Q$. Either $T$ may be trivial or $d$ may be zero.

Start with the single-particle vectors. Impose the finite group component first and then each integer equation. At each step enumerate sums of at most $B$ of the current generators, discard duplicate sums, and retain the solutions to the new equation. Use $B=|T|$ for the finite group, by the partial-sum pigeonhole bound for minimal zero-sum sequences. For one integer row take $B=2D+1$, where $D$ is the maximum absolute row value on the current generators. In a minimal zero-sum sequence successively delete a term with the same weak sign as the remaining total, choosing either sign at zero. Each nonempty residual sum lies in $[-D,D]$, and two equal residual sums would give a nonempty proper zero-sum subsequence. Strong induction on positions decomposes an arbitrary relation into minimal ones. Each step therefore still generates the entire kernel. The procedure can be expensive and can produce redundant generators.

## Invariant subspace

Give each mode of species $i$ the same flavor character $\kappa_i\colon K\to U(1)$. Multiplying the individual phases on the complex Hilbert space $\ell^2(\mathcal C)$ of all configurations gives
$$
U(g)\lvert c\rangle=\prod_i\kappa_i(g)^{N_i(c)}\lvert c\rangle.
$$
Here $\chi(x)$ denotes the product character $\prod_i\kappa_i^{x_i}$, with the character group written additively. Each $U(g)$ is a surjective complex linear isometry. Comparing coordinates identifies the fixed vectors as precisely those supported on configurations with $\chi(N(c))=0$. The corresponding indicator multiplier is a self-adjoint idempotent. Its range is the fixed space and also the closed linear span of the basis vectors with trivial character. If each input character is continuous, finite-support approximation and isometry give strong continuity.

**Theorem 2.** Time translations and the charge circle act on the invariant coordinates by $\exp(itH(c))$ and $z^{Q(N(c))}$. Their joint point spectrum, defined by nonzero simultaneous eigenvectors in the fixed space, agrees at each charge with the entire set $S_q$. A nonzero coordinate detects the two eigencharacters. Conversely, take the basis vector of that configuration. Theorem 1 therefore applies to this projected spectrum. The implementation extends the circle action by the identity on the discarded orthogonal complement, without giving the parent occupation monoid an additive integral charge. An explicit finite system of equations with the same zero test as triviality of the product character gives a computable set of generators here as well.

For compact abelian flavor actions the input is an already diagonal mode basis with characters independent of mode number within a species. If $e_i(0)>0$ and $e_i(j)\to\infty$, `finite_cutoff` also gives finitely many basis configurations below any finite energy bound. Those extra hypotheses concern discreteness, whereas the minimum theorem permits nonnegative, nondecreasing energies.

## Signed convolution

**Theorem 3.** Let $I$ be finite, let $a_i$ be integers with at least one nonzero, and let $f_i\colon\mathbb Z\to\mathbb R$ be finite, nonnegative, even, zero at zero and superadditive on all nonnegative integers. Set
$$
F(q)=\inf_{\sum_i a_ix_i=q,\ x_i\in\mathbb Z}\sum_i f_i(x_i).
$$
For $J=\{i:a_i\ne0\}$ the unit $k=\max(1,|J|-1)\operatorname{lcm}_{i\in J}|a_i|$ has the same occupancy and superadditivity properties. The original convention counts factors with multiplicity. The declaration `weightedPositive` gives that exact formula for positive weights.

Write $x_i=p_i-n_i$ and assign the cost $f_i(p_i)+f_i(n_i)$. Nonnegativity and superadditivity imply monotonicity on the nonnegative half-line. Cancelling pairs preserves charge and cannot increase the cost. Conversely, taking positive and negative parts recovers the original cost. This works without superadditivity across opposite signs. For conjugate free-mode towers put $f_i(x)=E_i(|x|)$. The theorem `Free.freeSpectrum` derives the convolution identity, occupancy, attainment and inequalities from raw configurations of both towers.

**Limit of the hypothesis.** Take the even-charge cost $x^2$ and the odd-charge cost $|x|+1$. Each factor works at unit two. For two identical factors of weight one, the convolution at positive $q$ is $q+2$ for even $q$ and $q+1$ for odd $q$. The pair $m=n=2$ violates the inequality for every candidate unit. This is an abstract sequence example. A separate arithmetic example with weights $(2,12,15,20)$ and counts $(1,4,2,2)$ has total $120$ but no suballocation of weight $60$. It refutes only the proposed splitting shortcut.

## A spectral example at the unscaled LCM

The suballocation obstruction can be made into an energy obstruction by specifying the spectrum. Give each positive weight $a_i$ a pair of conjugate fermionic towers with the same energies
$$
e_i(j)=a_i+\max(0,j+1-c_i),\qquad j\ge0.
$$
Here $c_i$ is a nonnegative integer. These energies are strictly positive, nondecreasing and unbounded. The cost for net occupation $x_i$ is at least $a_i x_i$, with equality exactly for $0\le x_i\le c_i$. A negative $x_i$ cannot saturate this bound. Summing the nonnegative defects proves that the minimum at $q$ equals $q$ exactly when a nonnegative allocation within the capacities exists. If none exists, every realized energy is at least $q+1$ by integrality.

Take $a=(2,12,15,20)$ and $c=(1,4,2,2)$. At $q=120$ the full capacity gives equality. At $q=60$ the arithmetic obstruction excludes equality, and $(0,5,0,0)$ costs $61$. Thus
$$
F(120)=120<122=2F(60).
$$
The unscaled LCM fails here. The original sufficient unit $180$ works and so does $120$ from the magnitude rule. Hence $120$ is the smallest valid **multiple of $60$** for this example. Other units are not excluded. This argument uses the specified towers and proves a stronger conclusion than the suballocation calculation alone. No claim is made that these artificial towers occur in a local CFT.

## The sharp multiplier for paired towers

**Theorem 4** (`Sharp.sharp_multiplier`). For each integer $t\ge2$ there is one system of $s=t+2$ pairs of conjugate fermionic towers, with distinct positive weights including $1$. All one-particle energies are positive, nondecreasing and tend to infinity. Every integer charge is occupied. For this system, if $L$ is the LCM of the weights, both the raw minimum and its signed convolution satisfy
$$
\operatorname{OnLattice}(ML)\quad\Longleftrightarrow\quad M\ge t
\qquad(M\in\mathbb N).
$$
Thus $\max(1,s-2)$ is the least universally sufficient **LCM multiplier** at fixed $s$. For $s\le3$ the upper bound is already one. This statement leaves units outside $L\mathbb N$ open.

**Arithmetic input.** Use the weight and capacity family of [Muller–Paemurru, Lemmas 8.1 and 8.5, Remark 8.6 and Theorem 8.7](https://arxiv.org/pdf/2510.03036v2#page=37). Starting from an empty tuple, append one plus the current product $t$ times. Write $P$ for the resulting product and append $P-1$ as a distinguished final denominator $d_*$. The $t+1$ denominators $d_i$ are pairwise coprime. Put $L=P(P-1)$, $w_i=L/d_i$, $c_i=d_i-1$, and add the species $w_0=c_0=1$. We have $\sum_{i\ne0}w_i=L+1$ and $w\cdot c=tL$. Write $c(B)=c+B d_*\,\mathbf e_*$, so $w\cdot c(B)=(t+B)L$.

For $0<u<t$, no nonnegative vector $x\le c(u-1)$ has weight $uL$. Indeed, if $x_0=0$, reduction modulo each $d_i$ gives $d_i\mid x_i$. Only the distinguished species can contribute, with weight at most $(u-1)L$. If $x_0=1$, apply the same argument to $c(u-1)-x$ of weight $(t-1)L$. This is `Sharp.Family.outside`.

**One fixed spectrum.** Put $D=t d_*$, $p_*=1$, $p_i=D$ elsewhere and $h=c(t-1)$. For both signs take
$$
e_i(j)=D w_i+p_i\,\mathbf 1_{j\ge c_i}+(j+1-h_i)_+,\qquad j\ge0.
$$
The last term makes every tower divergent. After reducing to signed net occupations, the excess over $Dq$ is a sum of nonnegative terms. A negative coordinate costs at least $D$ in excess. A nonnegative coordinate $x_i$ costs at least $p_i(x_i-c_i)_+$ in excess, with equality up to $h_i$. Consequently the two attained minima are
$$
F(uL)-D uL=
\begin{cases}
(u-1)d_*+1,&1\le u<t,\\
(u-t)d_*,&t\le u<2t.
\end{cases}
$$
In the first range a smaller excess would force the excluded box $c(u-1)$. Filling only the distinguished species with $u d_*$ particles attains equality. In the second range $u=t+B$, an excess below $B d_*$ would force a proper subvector of $c(B)$, of insufficient weight. For $B=0$ use nonnegativity. The fill $c(B)$ attains equality throughout.

For each $0<M<t$ take $n=\lfloor(t-1)/M\rfloor$ and $u=nM$. Then $0<u<t\le2u<2t$ and
$$
2F(uL)-F(2uL)=(t-2)d_*+2>0.
$$
The same spectrum therefore violates the inequality at $m=n$ for **every** smaller positive multiplier. All $M\ge t$ work by `weightedReduced_with` and the exact reduction. The spectral conclusion uses the two specified cost windows in addition to the classical arithmetic obstruction.

[Theorems 5 and 6](uniform.en.md) give the least unit under a uniform quantifier, a finite decision procedure and the sharp positive-only multiplier.

## Scope and attribution

The [proof map](map.md) separates the classical qualitative sublattice argument, stronger positive-weight results, the explicit unit of the local manuscripts and this implementation. Atlas #93 requires a complete graded unitary local CFT and a faithful internal circle generated by a conserved current. Applying this work to a physical theory still requires identification of its full joint radial energy and charge decomposition, including every local sector present in that theory. An equality of ungraded energy spectra would be insufficient. The Lean development does not construct general compact-group Schur decompositions, identify an arbitrary interacting spectrum, or settle the universal Atlas conjecture.
