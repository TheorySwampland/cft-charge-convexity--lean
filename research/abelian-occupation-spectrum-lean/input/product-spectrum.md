# Product spectrum

Status: partial mathematical result, 2026-11-15. The weighted closure theorem and abstract obstruction below have complete elementary arguments; neither settles the conjecture for interacting CFTs. Independent review has not been commissioned.

The target and its conventions are fixed by [the problem statement](../input/93-cft-weak-charge-superadditivity.md). In particular, a finite tensor product is admissible, only one diagonal internal charge is fixed, and a counterexample must defeat every charge unit in one fixed theory.

## Exact reduction

For a finite tensor product of \(r\) theories with factor charge operators \(Q_i\), choose a closed diagonal circle

\[
Q=\sum_{i=1}^{r}a_iQ_i,\qquad a_i\in\mathbb Z.
\]

Write \(f_i(x)=\Delta_{i,\min}(x)\), with \(f_i(0)=0\). Tensor-product radial quantization gives the exact formula

\[
F(q)=\Delta_{\min}(q)
=\inf_{\substack{x_i\in\mathbb Z\\\sum_i a_ix_i=q}}
\sum_i f_i(x_i).
\]

The infimum is attained whenever its sector is nonempty, by the finite-spectrum hypothesis. The formula minimizes all additional charges, spin and fermion parity. Neutral factors can be omitted, since their vacuum realizes zero energy. Charge conjugation of a local operator preserves its dimension, so \(f_i(-x)=f_i(x)\); negative weights can consequently be replaced by their absolute values. In the following theorem all retained \(a_i\) are positive.

## Strong factor closure

**Theorem.** Suppose every \(f_i:\mathbb Z\to[0,\infty)\) is finite, even, has \(f_i(0)=0\), and obeys

\[
f_i(u+v)\ge f_i(u)+f_i(v)
\qquad(u,v\in\mathbb Z_{\ge0}).
\]

Set

\[
L=\operatorname{lcm}(a_1,\ldots,a_r),\qquad
M=\max(1,r-1),\qquad q_0=ML.
\]

Then the weighted infimal convolution \(F\) has occupied sectors at every positive multiple of \(q_0\) and satisfies

\[
F((m+n)q_0)\ge F(mq_0)+F(nq_0)
\qquad(m,n\in\mathbb Z_{>0}).
\]

**Proof.** Occupancy follows by assigning the entire charge to any single factor: \(q_0/a_i\) is an integer and that factor has every integer sector.

Take any signed allocation \(x=(x_1,\ldots,x_r)\) of total charge \((m+n)ML\). Let \(r_+\ge1\) count its positive entries, and let

\[
P=\sum_{x_i>0}a_ix_i\ge(m+n)ML.
\]

For each positive entry write

\[
x_i=b_i\frac{L}{a_i}+s_i,
\qquad b_i\in\mathbb Z_{\ge0},\qquad
0\le s_i<\frac{L}{a_i}.
\]

Thus \(P=BL+R\), where \(B=\sum b_i\) and \(0\le R<r_+L\). Consequently

\[
B>(m+n)M-r_+,
\qquad
B\ge(m+n)M-r_++1\ge mM.
\]

The last step uses \(nM\ge r_+-1\), valid for \(M=\max(1,r-1)\). Select exactly \(mM\) of the available pure blocks of charge \(L\), and let \(y_i\) be the number of charge units selected from factor \(i\). Set \(y_i=0\) on every nonpositive entry and \(z_i=x_i-y_i\). These vectors have total charges \(mML\) and \(nML\).

For \(x_i>0\), both \(y_i,z_i\ge0\), so factor superadditivity gives \(f_i(x_i)\ge f_i(y_i)+f_i(z_i)\). For \(x_i\le0\), the same relation is equality because \(y_i=0\). Hence

\[
\sum_i f_i(x_i)
\ge\sum_i f_i(y_i)+\sum_i f_i(z_i)
\ge F(mq_0)+F(nq_0).
\]

Taking the infimum over \(x\) proves the claim. Negative factor charges therefore cause no gap in the proof: they are left entirely in one summand. ∎

The theorem assumes superadditivity at **every** nonnegative factor charge. It does not follow merely from the target conjecture for the individual factors. The displayed \(q_0\) is a sufficient bound, not a claimed optimum.

### Arithmetic limitation

The tempting choice \(q_0=L\) does not always permit the componentwise splitting used in this proof. For weights \((2,12,15,20)\), \(L=60\), and counts \((1,4,2,2)\), the total charge is \(120\), but no suballocation has charge \(60\).

Indeed, \(2x+12y+15z+20w=60\), with \(0\le x\le1\), \(0\le y\le4\), \(0\le z,w\le2\), first forces \(z\in\{0,2\}\) by parity. Reduction modulo four then gives either \((x,z)=(0,0)\) or \((1,2)\). The remaining equations are respectively \(3y+5w=15\) and \(3y+5w=7\), neither feasible within the stated bounds. This disproves that particular splitting shortcut, without asserting that \(L\) itself can never work for the energy inequality.

## Free matter application

The theorem proves the requested weak property for any finite collection of ordinary free conformal scalar and spinor species with a compact internal circle acting with integer weights \(a_i\ne0\). Diagonalizing the circle action organizes real fields into charged complex species and neutral species; the free Hilbert space factorizes accordingly.

For one complex free scalar with unit factor charge,

\[
f_i(q)=\frac{d-2}{2}|q|.
\]

The lower bound follows because every charged quantum costs at least \((d-2)/2\), while arbitrarily many quanta occupy its lowest mode. This is exactly additive on nonnegative charges.

For one free charged spinor species, list the positive-charge one-particle radial energies, including multiplicity, as

\[
0<\epsilon_1\le\epsilon_2\le\cdots.
\]

Fermionic occupation of distinct modes gives

\[
f_i(q)=\sum_{j=1}^{q}\epsilon_j\quad(q\ge1),
\qquad f_i(-q)=f_i(q).
\]

Additional particle-antiparticle pairs only increase energy, so this is the sector minimum. The infinite tower of derivative modes supplies every charge. Since the ordered energies are nondecreasing,

\[
f_i(u+v)-f_i(u)=\sum_{j=1}^{v}\epsilon_{u+j}
\ge\sum_{j=1}^{v}\epsilon_j=f_i(v).
\]

Thus scalar and spinor factors satisfy the theorem, giving the explicit sufficient charge unit

\[
q_0=\max(1,r-1)\operatorname{lcm}(|a_1|,\ldots,|a_r|).
\]

Here \(r\) is the number of charged independent species in this factorization. The argument uses the exact free Fock spectrum and does not assume an asymptotic expansion or ignore fermionic statistics.

## Weak factor obstruction

There is no general closure theorem based solely on the weak property of abstract factor energy sequences. Define an even sequence by

\[
f(0)=0,\qquad
f(q)=
\begin{cases}
q^2,&q\ne0\text{ even},\\
|q|+1,&q\text{ odd}.
\end{cases}
\]

It is positive off zero, coercive, and superadditive on \(2\mathbb Z_{>0}\). Nevertheless, for two identical factors of weight one,

\[
F(q)=\min_{k\in\mathbb Z}\bigl(f(k)+f(q-k)\bigr)
=\begin{cases}
q+2,&q>0\text{ even},\\
q+1,&q>0\text{ odd}.
\end{cases}
\]

For odd \(q\), choosing the even summand zero attains \(q+1\); any decomposition costs at least \(q+1\) by the triangle inequality and \(k^2\ge|k|\). For even \(q\ge2\), an odd–odd decomposition costs at least \(q+2\), attained by \(1+(q-1)\). An even–even decomposition costs at least \(2q\ge q+2\), since \(t^2\ge2|t|\) for even integers \(t\).

If \(q_0\) is even, then

\[
F(2q_0)=2q_0+2<2q_0+4=2F(q_0).
\]

If \(q_0\) is odd, use \(m=n=2\):

\[
F(4q_0)=4q_0+2<4q_0+4=2F(2q_0).
\]

Thus every charge unit fails after convolution although each factor admits a working charge unit. This is an abstract sequence counterexample, **not an admissible CFT counterexample**. No local OPE, stress tensor, current or correlator realization has been supplied.

The example's striking feature is its different leading growth on odd and even charges: linear versus quadratic. A physical charge-one insertion might be expected to connect neighboring large-charge sectors at a cost much smaller than their leading energy, but the axioms as used here have not yielded a uniform quantitative bound of that kind. Such a bound would directly exclude this construction. Calling the parity discrepancy impossible without deriving that bound would leave a gap.

## Excluded infinite product

An infinite tensor product of nontrivial CFT factors cannot evade the fixed-theory requirement within the stated admissible class by collecting successively larger counterexample scales. Each factor has a nonzero local stress tensor of dimension \(d\), and the corresponding states are independent in the product. Infinitely many factors therefore give infinitely many states below any dimension cutoff greater than \(d\), violating condition 1 of the problem. This obstruction is independent of whether one attempts to make the sum of the stress-tensor normalizations finite. It applies to literal tensor products and does not exclude a new interacting theory merely because it admits a description with many degrees of freedom.

## Remaining question

The product route leaves a sharp distinction. Full factor superadditivity has an exact arithmetic closure theorem, and finite ordinary free matter satisfies it. Weak factor superadditivity alone has no such sequence-level closure. A general CFT proof needs additional local-QFT control of how spectra in different charge residues are related; a product-based counterexample must realize a genuine failure of that control in actual CFT spectra.

The later [linear-tail structure theorem](product-tail.md) establishes closure under broader asymptotic hypotheses, including a common-slope result with arbitrary vanishing remainders. Its [analytic obstruction](product-tail-obstruction.md) also removes the old example's different odd/even leading slopes: an exactly balanced impurity can expose exponentially small residue oscillations even when every inverse-power coefficient vanishes. The physical realization of that remainder remains open; [protected superdescendants](protected-residue.md) instead have exactly fixed affine energies.
