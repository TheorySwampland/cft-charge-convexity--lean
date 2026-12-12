# Which charge units work uniformly?

[Main statement](result.en.md) · [中文](uniform.zh.md) · [Proof map](map.md) · [Checked types](audit/lean.txt)

## Fixed constraints and charge

Fix $\chi,Q$ as in Theorem 1, with at least one positive label. A **uniform** unit works simultaneously for every choice of statistics and nonnegative nondecreasing one-particle energies on this fixed set of species. Occupancy at all positive multiples is included. For a particular choice of energies the least unit can be smaller.

**Theorem 5** (`Uniform.all_iff_splits`, `Uniform.all_iff_fermions`). For a positive integer $k$ the following conditions are equivalent.

1. The unit is uniform.
2. It works for every all-fermion spectrum with positive nondecreasing one-particle energies tending to infinity.
3. Every $x\in\ker\chi$ with $Q(x)\in k\mathbb Z_{>0}$ contains a summand of charge $k$. Equivalently, some $y\in\ker\chi$ with $y\le x$ coordinatewise has $Q(y)=k$.

For the last equivalence use $\chi(x-y)=0$. Given 3, apply it to $k$ copies of any positive label to obtain a label of charge $k$. Repetition yields occupancy, and repeated splitting gives the desired summands of every prescribed pair of charges. The ground-energy inequality proves 1. Condition 1 implies 2.

To see that 2 implies 3, suppose $Q(x)=nk$ and put $N=\sum_i x_i$. Use the actual fermion modes
$$
e_i(j)=1+(N+1)\mathbf1_{j\ge x_i}+(j+1-x_i)_+,\qquad j\ge0.
$$
Filling the first $x_i$ modes costs $N$ in total. If there is no admissible charge-$k$ subvector, then $n\ge2$ and every configuration of charge $k$ must use a mode outside the box, hence costs at least $N+1$. If either lower sector is empty, occupancy already fails. Otherwise $f(k)+f((n-1)k)>f(nk)$, contradicting 2. The proof applies to the raw finite subsets, via the verified minimization at fixed counts.

## Finite test and exact search

Given a finite generating set $G$ of the kernel, compute the following finite test.

1. Reject $k=0$. List all sums of at most $k$ elements of $G$, allowing repetitions.
2. For each resulting $x$ of positive charge divisible by $k$, enumerate the integer box $\prod_i[0,x_i]$. Search for **any** element $y$ with $\chi(y)=0$ and $Q(y)=k$. A sublist of a chosen presentation of $x$ can miss relations among generators.
3. Reject if some such box has no witness. Every failed box gives the explicit fermion test above. Otherwise accept.

For completeness, use $Q$ modulo $k$. Every minimal nonempty zero-sum sequence in $\mathbb Z/k\mathbb Z$ has length at most $k$. Repeated decomposition thus generates the whole submonoid of $k$-divisible labels by its elements in step 1, including those with zero or negative charge. A positive total requires at least one positive summand. A witness for that summand is a witness for the whole label. This proves the equivalence between the finite test and condition 3. The length bound uses the adapted [Google DeepMind proof](vendor/README.md).

Search below the sufficient unit from Theorem 1, including the bound itself as a certified fallback. The smallest passing unit is independent of $G$. The search can be expensive. It uses finite enumerations and decidable equality, with no efficiency estimate. For an explicit presentation in a finite abelian group times an integer lattice, `Algorithm.optimalUnit` computes this minimum directly from the constraints and charge. For a character projection, `Projection.optimalPresented` requires the two kernel tests and the two restricted charges to agree. It transfers the optimum to the full invariant joint point spectra.

| Input in the audit | Simple unit | Least uniform unit |
| --- | ---: | ---: |
| One species with even occupancy and charge equal to the count | 2 | 2 |
| Same kernel with a redundant generator of charge four | 4 | 2 |
| Four-species mixed normalization example | 1 | 1 |

The failed test for $k=1$ in the first example returns the vector $(2)$, whose box contains no allowed charge-one vector. The numerical tests illustrate the verified functions. Minimality is proved by `Uniform.leastUnit_spec` and `Algorithm.optimalUnit_spec`.

## Paired spectra

If positive weights $a_i$ are fixed, a unit working for every paired fermion spectrum must be divisible by each $a_i$. In the capacity construction of Theorem 4's preceding example, give only species $i$ a nonzero capacity $k$. Its $k$ particles attain the charge lower bound at $a_i k$. For $a_i>1$, superadditivity at $k+(a_i-1)k$ forces attainment of the charge bound at $k$ as well. Only species $i$ can contribute to a saturating allocation, so $a_i\mid k$.

Consequently the weights in Theorem 4 have precisely the following uniform units, with $L$ their LCM.
$$
\{ML:M\in\mathbb N,\ M\ge t\}.
$$
This classification holds separately for all paired positive divergent fermion towers and all signed convolutions of strong factors (`Uniform.sharp_uniform`). The single fixed spectrum from Theorem 4 excludes all smaller **LCM multipliers**. The capacity test excluding a unit outside $L\mathbb N$ can depend on the proposed unit. The independent-species test of Theorem 5 allows the two signs to have different energies. It is not asserted to be necessary under a constraint equating their energies.

## Counting only distinct positive charges

**Theorem 6** (`Signed.sharp_positive`). For each $t\ge2$ there is a system of $r=t+1$ distinct positive species charges and a single unpaired charge $-1$, with no further constraint. All species are fermionic with positive nondecreasing divergent energies. All integer sectors occur. For this one system $ML$ works exactly when $M\ge t=r-1$, where $L$ is the LCM of the positive charges. For these same charges, allowing independent statistics and energies to vary, the complete set of uniform units is $\{ML:M\ge t\}$. Thus counting only positive values really can require the multiplier $r-1$. The paired bound counts all nonzero magnitudes.

Use $t+1$ Sylvester denominators $d_i$ with product $L$ and $\sum_i L/d_i=L-1$. The positive weights $w_i=L/d_i$ and capacities $c_i=d_i-1$ are the arithmetic family in [Muller–Paemurru, Theorem 8.8](https://arxiv.org/pdf/2510.03036v2#page=41). Their full mass is $tL+1$. Give the negative species capacity one. Then $c(B)=c+Bd_*\,\mathbf e_*$ has net charge $(t+B)L$ for a distinguished positive species $*$. For $0<u<t$ there is no charge-$uL$ element of $[0,c(u-1)]$. Either it or its complement has zero negative coordinate, so that each positive count is divisible by its own denominator. Only the distinguished coordinate can then contribute, at most $(u-1)L$.

Set $h=c(t-1)$ and $P=1+\sum_i h_i$. Take all energies to be
$$
e_i(j)=1+p_i\mathbf1_{j\ge c_i}+(j+1-h_i)_+,\qquad
p_*=P,\quad p_i=Ptd_* \quad(i\ne *).
$$
The box obstruction gives $F(uL)\ge P((u-1)d_*+1)$ for $0<u<t$. Filling $c(B)$ gives $F((t+B)L)<P(Bd_*+1)$ for $0\le B<t$. As in Theorem 4, use $u=M\lfloor(t-1)/M\rfloor$ and $B=2u-t$ to exclude every $0<M<t$. Theorem 1 gives all $M\ge t$. For unrestricted uniform units apply condition 3 to $k$ copies of each positive species in turn. A subvector still on that single axis can have charge $k$ only when its weight divides $k$. This proves the classification.

These are statements about the specified discrete models. In particular the last example has no imposed charge conjugation, and no identification with a local field theory is asserted.
