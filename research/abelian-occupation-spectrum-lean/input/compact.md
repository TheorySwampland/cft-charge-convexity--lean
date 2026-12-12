# 紧群不变 Fock 空间上的荷超加性

**结论。** 设一个合格理论的完整径向谱是有限类自由单粒子模的 Fock 空间在任意紧群下的不变部分，且荷由下述单粒子作用诱导。则 #93 成立。紧群可不连通，可同时作用在多种玻色子和费米子上。荷的归一化只要求在不变子空间上为整数。证明不需要大荷展开。半群的有限生成来自辅助的交换代数，费米占据的上限则体现在最低能量的公式中。

## 假设与单位

取有限个复有限维空间 $V_i$，记 $r_i=\dim V_i>0$。每类有一个无穷维模空间 $M_i$，单粒子能量按重数排为

$$
0<e_{i1}\le e_{i2}\le\cdots\longrightarrow\infty.
$$

令 $\mathcal F$ 是下列张量积的 Hilbert 完备化，先在代数有限能量空间计算。

$$
\mathcal F_{\rm alg}=
\bigotimes_{i\in B}\operatorname{Sym}(V_i\otimes M_i^{\rm alg})
\ \otimes\
\bigotimes_{i\in F}\bigwedge(V_i\otimes M_i^{\rm alg}).
$$

$B,F$ 分别为玻色、费米指标，$M_i^{\rm alg}$ 为单粒子能量本征模的有限线性组合。径向能量 $D$ 为单粒子能量之和，真空能量为零。紧群 $K$ 在各 $V_i$ 上酉作用。假设有一参数群 $g(t)\in\prod_i U(V_i)$ 归一化 $K$ 的像，它在 $\mathcal H=\mathcal F^K$ 上诱导给定的 $U(1)$，其荷为 $Q$。允许 $g(2\pi)$ 在母空间上非平凡。假设至少出现一个正荷。

**定理。** 以 $\mathcal H$ 上各荷扇区的最低能量为 $f$。下面构造一个有限的正整数集合 $W$，取 $r=|W|$ 和 $L=\operatorname{lcm}(W)$，则

$$
k=\max(1,r-1)L
$$

满足 #93 的占据和全部超加性不等式。可以用任意有限齐次生成系得到 $W$，无需选出其中最小的 $k$。

## 分解与能量

各 $i$ 取不超过 $r_i$ 行的分区 $\lambda_i$，补零行至 $r_i$。记 $\lambda=(\lambda_i)_i$，逐行相加。记 $\mathbf S$ 为 Schur 函子。Cauchy 和对偶 Cauchy 分解给出

$$
\mathcal F_{\rm alg}
=\bigoplus_{\lambda} R_\lambda\otimes N_\lambda,\quad
R_\lambda=\bigotimes_i \mathbf S_{\lambda_i}V_i,\qquad
N_\lambda=\bigotimes_{i\in B}\mathbf S_{\lambda_i}M_i^{\rm alg}
\otimes\bigotimes_{i\in F}\mathbf S_{\lambda_i^{\mathsf T}}M_i^{\rm alg}.
$$

可先截断每类模的数目，应用[Steven V. Sam 讲义 §6.4.1](https://mathweb.ucsd.edu/~ssam/old/22W-202B/notes.pdf#page=59) 的有限维公式，再取递增并。任何给定能量上界以下仅需有限多个模和有限粒子数。无穷模保证所有上述 $N_\lambda$ 均非零。$K$ 和 $g(t)$ 只作用于 $R_\lambda$，能量只作用于 $N_\lambda$。定义

$$
\Gamma=\{(\lambda,q)\mid (R_\lambda^K)_q\ne0\}.
$$

单个分区的最低模能量是

$$
E(\lambda)=
\sum_{i\in B}\sum_{a=1}^{r_i} \lambda_{ia} e_{ia}
+\sum_{i\in F}\sum_{a=1}^{r_i}\sum_{b=1}^{\lambda_{ia}} e_{ib}.
\tag{1}
$$

事实上，Schur 角色的单项式由半标准表给出。列严格递增保证第 $a$ 行每格至少为 $a$，每行全填行号可以同时取到下界。费米情形对转置图应用此结论，原图第 $a$ 行变为一列，其贡献为前 $\lambda_{ia}$ 个模能量之和。这也说明在有简并时公式仍精确。任取非零 $(R_\lambda^K)_q$ 向量，均可与最低模向量张量，故

$$
f(q)=\min_{(\lambda,q)\in\Gamma}E(\lambda).
\tag{2}
$$

对任意两组分区，

$$
E(\lambda+\mu)\ge E(\lambda)+E(\mu).
\tag{3}
$$

玻色部分为线性，费米部分用 $\sum_{b=1}^v e_{i,u+b}\ge\sum_{b=1}^v e_{ib}$。式 (2) 的最小化包含所有自旋及奇偶。

## 有限生成

下面直接证明 $\Gamma$ 是有限生成的加法幺半群。引入辅助的 $P_i=\mathbb C^{r_i}$ 和 $GL(P_i)$ 的上三角幺幂子群 $U_i$。取交换代数

$$
A=\left(\bigotimes_i\operatorname{Sym}(V_i\otimes P_i)\right)^{\prod_i U_i}.
$$

它是多项式环的子环，故为整域。仍用普通 Cauchy 公式，并对辅助因子取最高权线，按辅助对角环面的权分次就得到 $A_\lambda\simeq R_\lambda$。这里最高权线的一维性与 Schur 表示的不可约性是 $GL_r$ 的标准最高权理论。乘法把两分次送入逐行和的分次。

先看没有取 $K$ 不变量的 $A$。每一个分区都是列形分区 $(1^a)$ 的逐行和。由单因子单列分次的有限多个空间生成的子代数在 $\prod_i GL(V_i)$ 下稳定，在每个 $A_\lambda$ 中都有非零元素，因为非零列元素的乘积在整域中不消失。每个 $A_\lambda$ 在这个乘积群下不可约，所以子代数等于 $A$。这就证明了有限生成。

再看 $A^K$。按总格数分次，零次部分为 $\mathbb C$。由全部正次不变量在 $A$ 中生成的理想有有限生成系，可从正次不变量本身选取，因为 $A$ 为 Noether 环。分解这些元素为辅助最高权和 $g(t)$ 权的齐次分量，仍是 $K$ 不变量，因为 $g(t)$ 归一化 $K$。在 $A_\lambda^K$ 上的作用由 Fock 分解可知具有整数权。保留所有非零分量 $h_j$。对任意正次齐次不变量 $h$，写 $h=\sum_j b_jh_j$，其中 $b_j$ 的总次严格较小。对 $K$ 作 Haar 平均，把 $b_j$ 换成不变量。按总次归纳得到 $A^K=\mathbb C[h_1,\dots,h_s]$。

于是

$$
\Gamma=\sum_{j=1}^s\mathbb N_0(\gamma_j,w_j),\qquad
(\gamma_j,w_j)=\deg h_j .
\tag{4}
$$

一方面每个非零齐次空间必须有该分次的生成元单项式，另一方面这些单项式全非零，因为 $A^K$ 是整域。特别地，辅助交换代数实现了费米分区标签的加法。没有在物理场代数中对同一个费米算符作幂运算。

## 拆分

取 $W=\{w_j\mid w_j>0\}$，由正荷存在知非空。任一 $w\in W$ 整除 $k$，重复对应生成元就给出荷为 $nk$ 的可行标签。

固定 $m,n\ge1$，把任意 $(\lambda,(m+n)k)\in\Gamma$ 表成 (4) 的和。只看正荷生成元，把相同荷 $w$ 的出现次数合并，按每 $L/w$ 项分块。每一块荷为 $L$，每种荷的剩余量严格小于 $L$。正荷部分的总荷至少为 $(m+n)k$，故整块数至少为

$$
(m+n)k/L-r+1\ \ge\ mk/L.
$$

取 $mk/L$ 块为第一组，其余全部归第二组，包括所有非正荷生成元。两组给出 $(\mu,mk),(\nu,nk)\in\Gamma$，且 $\mu+\nu=\lambda$。由 (2) 和 (3)，

$$
E(\lambda)\ge E(\mu)+E(\nu)\ge f(mk)+f(nk).
$$

对所有原标签取最小即证。此处复用了[旧稿的整数分块](https://github.com/ACACIA0047/cft-charge-convexity/blob/31d7ca168067b994ddb8f9cbd3a9fa31449b59de/research/cft-weak-charge-superadditivity/work/product-spectrum.md)。允许拆分的对象现在是带有任意紧群不变约束的标签。

## CFT 范围

取有限个自由保形标量和自由质量零旋量的完整局域场理论。令任意紧群 $K$ 作保形内部线性味对称，取其局域不变场和不变真空 Hilbert 空间。单粒子空间按保形表示类型分解成有限种味空间与无穷模空间的张量积，其中粒子和反粒子可分列。运动方程和零范数态已在单粒子模中商去。指数化的线性味对称给出上述 $g(t)$。若一个圆周在不变代数上按较短周期闭合，只需在不变代数上忠实归一化。

固定点构造保留真空唯一性、正能量、有限截断、分级局域性、Wightman 正性和聚类。每个有限能量态对应局域 Wick 场，把该场平均即实现对应的不变态，因此不变态不丢失。OPE 与 $K$ 等变，有限能量正交截断和不变投影对易，原有的径向范数收敛和结合律保留。总应力张量不变。若味流的生成元归一化 $K$，可把该流在 $K$ 下平均，所得局域守恒流在不变子空间上作用不变，并保留相应 Ward 恒等式。这里归一化 $K$ 指其一参数群的共轭作用把 $K$ 映到自身。非平凡的圆周保证流非零。

这给出题面允许的一类完整理论。若另作动态规范化并加入新的局域扇区，或任意相互作用破坏 (1) 或 (2)，本定理不自动适用。
