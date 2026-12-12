# Charge Superadditivity #93 Review

2026-12-12。**建议独立启动阿贝尔荷约束下的占据谱定理，包含旧加权卷积，暂不启动任意紧群的完整 Lean 证明。** 建议范围预计净增 2.5–5.5 千行 Lean，约占 codex4 周额度 0.25%–0.55%。#93 的全称命题继续留在原研究端。当前只读原稿、公开文献与源码，未构建工程或重放证书。

| 结果 | 独立审查 | 交付边界 |
| --- | --- | --- |
| [Product spectrum][prod] | 分块、符号与下确界的论证成立 | 全非负整数上超可加的因子，有限族，加权可有重复 |
| [紧群不变 Fock 空间上的荷超加性][compact] | 谱论推导成立，需写明连续表示及完整谱的等变识别 | 紧群在有限维味空间作用，荷在不变空间上整化。得到显式子格 |
| [Finite projection of a fermionic charge spectrum][finite] | 较早的特殊情形有更强结论 | 共同单位荷、纯自由旋量和有限群。所有足够大的已占据正荷对均成立 |
| [原题][atlas] | 尚无普遍证明或合格反例 | 固定完整 CFT 及忠实内部圆周，不能先假设有 Fock 描述或有限生成的最小能量标签 |

核对了[上次可行性评估](partial-field.md) 与[查重](../screen/field.md) 的 Charge Superadditivity #93 两节。[原研究状态][status] 固定在 `31d7ca16`。此次增量以 `t14x` 的 [ATTEMPT.md][attempt]、[source.md][source]、[compact.md][compact] 和 [ray.md][ray] 为准，固定在 `2b73a713`。不把在研中的其他候选视为已建立的 CFT。

## Quantifier

[Atlas][atlas] 的 Specified conjecture 要求对每个固定 $d\ge3$、合格的分级幺正局域 CFT 及其由局域守恒流生成的忠实内部 $U(1)$，存在**同一个**正整数 $k$。每个 $nk$ 必须有态，且对所有 $m,n\ge1$ 都有 $f((m+n)k)\ge f(mk)+f(nk)$。最低维数对全部自旋、费米奇偶、其他荷、后裔及理论中存在的局域无序算符取小。允许 $k$ 依赖这对数据。一个无限族所需的 $k$ 不一致不能否定原题。

[由不变局域理论实现固定荷射线][ray] 对具有忠实环面和相应局域流的母理论取另一固定点理论，再在**全体理论**上使用原命题，得到联合荷射线上的相应结论。它不允许在同一理论里直接把单荷最小值换成联合荷最小值。这项归约不进入下述形式化预算。

## Discrete Spectrum

**两稿共用的定理。** 设 $\Gamma$ 是由有限族 $g_j$ 生成的交换加法幺半群，$Q:\Gamma\to\mathbb Z$ 是加法映射，至少一个标签荷为正。能量 $E:\Gamma\to\mathbb R_{\ge0}$ 有限，满足 $E(x+y)\ge E(x)+E(y)$。记
$$
W=\{Q(g_j):Q(g_j)>0\},\quad
r=|W|,\quad L=\operatorname{lcm}(W),\quad
M=\max(1,r-1),\quad k=ML.
$$
$W$ 按不同正值计数。令 $f(q)=\inf_{Q(x)=q}E(x)$，空扇区可取 $+\infty$。则上述 $k$ 满足占据及全部超可加性不等式。此处不要求 $Q$ 满射、分解唯一、$E$ 加性或下确界取到。

1. 正荷存在迫使至少有一个正荷生成元。把它重复 $nk/Q(g_j)$ 次即可占据 $nk$。故作实数下确界时只对非空有下界的纤维使用 `sInf`。
2. 对任意荷 $(m+n)k$ 的标签，任选一个生成元分解。同一正荷 $w$ 每 $L/w$ 个出现项组成一个整块。所有正项的总荷至少是 $(m+n)ML$，未成块的总荷严格小于 $rL$。整块数至少 $(m+n)M-r+1\ge mM$，最后一步只用 $n\ge1$ 及 $M\ge r-1$。这个计数也覆盖 $r=1$ 和 $m,n$ 极不均衡的情形。
3. 取 $mM$ 个整块相加为 $y$，余项包括所有非正项相加为 $z$。保留每个出现项的原标签，只按荷值选择，不能把同荷异标签互换。于是 $x=y+z$ 且 $Q(y)=mk,Q(z)=nk$。由 $E(x)\ge E(y)+E(z)\ge f(mk)+f(nk)$ 对所有 $x$ 取下确界。没有用到两边最小态的张量积。

**旧稿如何接入。** 旧稿令 $a_i>0$，$f_i:\mathbb Z\to\mathbb R_{\ge0}$ 有限、偶、零点为零且在非负整数上超可加，求 $\sum a_ix_i=q$ 下 $\sum f_i(x_i)$ 的下确界。其直接证明只拆正坐标，负坐标全留第二组，逻辑成立。若要统一到上面的定理，不能把 $x\mapsto f_i(x)$ 直接当作在 $\mathbb Z$ 上超可加。应改用非负占据 $(p_i,n_i)$，荷 $a_i(p_i-n_i)$，能量 $f_i(p_i)+f_i(n_i)$。非负性与非负半轴的超可加性推出单调性，去掉成对占据不会增能，反过来取 $x_i$ 的正负部分可实现原能量。两种下确界相同。旧稿用因子数计 $r$ 也可行，因为同一证明允许任意 $M\ge\max(1,|W|-1)$。

**反例边界。** [Product spectrum][prod] 的 Weak factor obstruction 给出仅在偶数上超可加的两个同一因子，其卷积在每个候选单位上失败。它没有局域 CFT 实现。Arithmetic limitation 中 $(2,12,15,20)$ 与计数 $(1,4,2,2)$ 总荷为 120，不能从中取出荷 60。它检验的是按出现项分块的限制，不能只据此推出某个给定谱在 $k=60$ 违反能量不等式。

## Compact Projection

[compact.md][compact] 的适用条件应原样保留。有限类味空间 $V_i$ 非零且有限维，模空间有无限个按重数排列的能量本征模，$0<e_{i1}\le e_{i2}\le\cdots\to\infty$。真空能为零。紧群 $K$ 和连续一参数群 $g(t)$ 在各味空间上酉作用，保持统计种类，不作用于模指标，且 $g(t)$ 归一化 $K$ 的联合像。只需在 $\mathcal F^K$ 上形成 $2\pi$ 周期的圆周并至少出现一个正荷。与物理理论相连时，要求完整径向空间和 $\mathcal F^K$ 在能量与圆周联合分解上等价。若只知道无荷能谱相同，推论不成立。

| 推导 | 核对结果 |
| --- | --- |
| 对称幂与外幂分解 | [Sam 讲义][sam] 第 6.4.1 节的 Cauchy 分解分别给 $\mathbf S_{\lambda_i}M_i$ 与 $\mathbf S_{\lambda_i^{\mathsf T}}M_i$。固定能量截断只用有限模及有限粒子数，有限维结论可逐截断使用。无限模保证每个允许转置图有非零态 |
| 式 (1) 与式 (2) | 令 $r_i=\dim V_i$，行补零至 $r_i$。半标准表的第 $a$ 行每格至少填 $a$，逐行填 $a$ 可取等。玻色行代价 $\lambda_{ia}e_{ia}$，费米行代价 $\sum_{b=1}^{\lambda_{ia}}e_{ib}$。在 $(R_\lambda^K)_q$ 取非零向量即可与最低模向量配对。正能量、有限种类及能量趋于无穷保证非空扇区有最小值 |
| 式 (3) | 分区逐行和仍为分区，玻色部分线性，费米前缀和由 $e_{i,u+b}\ge e_{ib}$ 得超可加。未按自旋或奇偶另行截断 |
| 辅助代数 | 对有限维 $P_i$ 取辅助多项式代数的上三角幺幂不变量 $A$。最高权线给 $A_\lambda\simeq R_\lambda$，分次相加。每个分区是单列之和，整域保证相应乘积非零，乘积群作用下每个分次不可约，故有限多个单列空间生成 $A$。这里不需要主张任意幺幂群不变量环都有限生成 |
| 式 (4) | 正总次不变量生成的理想在 $A$ 中有限生成。先选有限个不变量，再取其辅助权与 $g(t)$ 齐次分量。归一化保证 $K$ 不变空间稳定，$N_\lambda\ne0$ 及物理周期保证这些荷在不变空间上为整数。每一总次有限维，Haar 平均可在该次内进行。用平均后的低次系数归纳，得 $A^K$ 有限生成。整域性质保证支撑恰为生成元多重度的非负整组合，无需对物理费米场本身取幂 |
| 拆分 | 标签为 $(\lambda,q)$，荷投影就是 $Q$。前节定理适用。$k$ 依赖某个有限齐次生成系，不声称最优，也不自动给出由 $K$ 的矩阵输入算出生成系的算法 |

**和旧投影的区别。** [旧投影稿][finite] 用有限群表示和中性补偿对，证明等单位荷纯自由费米子的所有充分大占据荷对均超可加。新稿允许连续或不连通紧群、混合玻色与费米统计以及不同荷，结论是某个子格的每一对正倍数。它对旧子类未给出同样的全尾部结论。[旧稿的四维 $\mathcal N=4$ 例][n4] 另用超荷和半 BPS 塔，不依赖此分解。

**物理边界。** 对取自合格自由母理论的固定点局域场及其不变真空表示，需保留保形、分级、应力张量和味流的假设。平均流的论证需要母理论中有实现 $g(t)$ 的局域守恒流。其生成元限制在不变态上后与群平均的限制相同，故非平凡圆周的流不会被平均为零。还须用等变的态算子对应与径向范数收敛 OPE，才能识别完整的不变局域扇区。抽象谱定理本身不构造这些结构。若加入新的局域扇区，原先的最小值可能下降。超可加性不会仅凭逐点下降而继承。[Comparator 的 statement.md][cmp] 仍为 `Blocked`。


## Prior Art

**数学增量。** 仅宣称“存在某个可用子格”与经典分次代数结果高度重合。把 $\Gamma$ 的生成元表示拉回 $\mathbb N^s$，总荷非负的指数向量是有理多面锥内的格点。[Gordan 引理][gordan] 说明其有限生成，取像得到 $\Gamma_{\ge0}$ 有限生成。按荷给半群代数分次，[Stacks Project 引理 10.56.2][ver] 给充分可除的 Veronese 子代数在零次环上由一次元生成。比较单项式基，荷 $(m+n)k$ 的每个标签都能按 $mk,nk$ 拆分，零荷项可并入任一边。再取有正荷元素的荷的公倍数即可确保占据。这说明定性分块已有通用推论。

纯正荷时还可把相同权重合并成 $r$ 种。方程 $\sum_w w x_w=L$ 与 $x_w\ge0$ 给出维数 $r-1$ 的格单纯形。平移一个格顶点后在相应的核格内用 [Cox–Little–Schenck][cls] 的 Theorem 2.2.12，得到 $r\ge3$ 时 $\max(1,r-2)L$ 已足够。$r=1,2$ 是点和线段。该比较要求总荷正好来自正项，不能直接忽略带负荷时的超额部分。[分支幺半群文献][branch] 也已处理连通约化群的有限生成。此处不把经典结果、整数分块本身或所有情形下的最优 $k$ 作为首创。值得保留的是带有符号权的显式单位、最低谱推论及其混合投影应用。

**CFT 文献。** [Sharon–Watanabe 2301.08262v3][sw] 第 II.2 节已有额外荷投影的用法，否定的是数量级为一的强版。[Cuomo–Rastelli–Sharon 2406.19441v2][crs] 第 3.6 节保留弱版。[Cohen 等 2503.16603v1][cohen] 的大荷例子与有效理论、[Popov–Sharon 2607.28726v1][ps] 的三维模空间截距界以及 [Orlando–Petri 2612.08194v1][op] 的全息玻色星均未给出任意紧群混合 Fock 投影的同一谱命题。[Hexagon 的 superadditivity 检索][hex] 本次只命中两量子比特纠缠代价。另查 `charge convexity`、`free fermion`、`orbifold`、`weighted Veronese` 与 `infimal convolution` 等组合。检索不足以认证首次证明。

**源码复用。** 2026-12-12 重新核对三仓的默认分支提交与相关声明。未找到直接给出本题整数分块及投影能谱结论的可调用证明。

| 来源 | 实际覆盖 |
| --- | --- |
| OpenAI `231fff3d`，[Operators.lean][oai] | 有有限模式的加权移位及算符界。没有从投影不变标签到最低谱的等式 |
| Google DeepMind `6fbdced1`，[InfimalConvolution.lean][gdm]、[Fock.lean][gf] | 分别处理变分分析下确界卷积、顶点代数的自由费米 Fock 空间。未提供带整数荷等式的分块定理或一般紧群不变量分解 |
| Anthropic `6bb031d7`，[formal-math][ant]、[Chunks.lean][ac] | 相关超可加检索命中 3SUM/APSP 分块计数，未命中所需的荷谱或 Schur 分解 |

## Lean Scope

**建议验收。** 在有限指标集 $I$ 上给定任意阿贝尔群 $A$ 及加法映射 $\chi:\mathbb N^I\to A$。允许 $A$ 有挠，因而既含连续环面的整数权约束，也含有限阿贝尔群的同余约束。以 $\Gamma=\ker\chi$ 为允许的占据向量。只在 $\Gamma$ 上给定整值加法荷 $Q$，并假设某个允许的占据有正荷。每个玻色种类的最低能量取非负常数乘占据数，每个费米种类的最低能量取非降非负单粒子序列的前缀和。验收包括下列三项。

* 从约束本身推出 $\Gamma$ 有限生成，对任一有限生成系计算 $W$ 与 $k$。不把有限生成作为本项的输入。
* 由规范的玻色及费米占据极小值公式推出 $E$ 超可加。若以费米模的有限子集为原始配置，须证排序后第 $j$ 个被占模式编号至少是 $j$，并用最前面的模式取等。
* 证明每个正倍数实际有配置，且真实配置能量下确界满足上述不等式。将旧加权卷积作为独立推论。另以两个不同标签有相同正荷、含零荷与负荷生成元、母空间上非整化但不变标签上整化为回归情形。

一个可直接核对的归一化样例是玻色与费米各一对共轭种类，占据为 $(a,\bar a,b,\bar b)\in\mathbb N^4$，约束 $a-\bar a+b-\bar b=0$。取 $Q=(a-\bar a-b+\bar b)/2$，它在约束核上等于 $a-\bar a$，无需引入半整数 Lean 类型。荷 1 可以由 $(1,0,0,1)$ 取得，单个基本粒子均不在核内。该样例同时检验荷的周期、混合统计和占据。

这一陈述给出可同时对角化的味作用下的精确离散模型。有限生成可直接调用 mathlib 的 [Finiteness.lean][fg] 中 `AddSubmonoid.fg_of_subtractive`，已有 [Semilinear/Basic.lean][semi] 的用例。核的封闭条件是 $x,x+y\in\Gamma\Rightarrow y\in\Gamma$。若要把“阿贝尔固定点”写入 Lean 主定理，还应定义每个模式的字符作用，并证明固定子空间恰由 $\ker\chi$ 对应的配置基向量张成。这一步在有限支撑向量上另计 1–3 千行，不含 Hilbert 完备化。只完成下表时使用“阿贝尔荷约束下的占据谱”这一准确名称。

| 新增工作 | 净增 Lean 千行 | 可复用入口 |
| --- | ---: | --- |
| 同荷出现项分组、最小公倍数分块及选择 | 0.8–1.6 | [`Finset.dvd_lcm`][lcm]、[`Finset.exists_subset_card_eq`][card] |
| 标签提升、占据及下确界比较 | 0.4–0.9 | [`csInf_le` 与 `le_csInf`][inf] |
| 阿贝尔约束的核及生成系接口 | 0.4–1.1 | [`AddSubmonoid.fg_of_subtractive`][fg] |
| 玻色线性能量、费米配置取小及前缀和 | 0.5–1.2 | [`Finset.orderEmbOfFin`][sort]、[`Finset.sum_range_add`][sum] |
| 旧卷积的双向换元及回归情形 | 0.4–0.7 | 正负部分、整数强制转换 |
| **合计** | **2.5–5.5** | **codex4 周额度 0.25%–0.55%** |

上次 1.2–2.8 千行只估旧卷积与给定自由谱，已含在本次扩展内。若另加给定有限生成支撑与能量公式的分区行推论，预留 0.5–1.5 千行，仍须明确这两项是输入。重建任意紧群版本还需有限维 Schur 表示、双 Cauchy 分解、最高权线及乘积不可约性、辅助分次不变量的有限生成和从有限能量截断到完整谱的桥接。缺乏已经对齐的 Lean 依赖，暂不将它计成短期交付。若只形式化旧分块而完全跳过投影限制，与经典结果重叠很大，单独立项价值有限。估算按每 10,000 行净增 Lean 占 codex4 周额度 1% 换算，未实测。

[atlas]: https://github.com/chimingchang/theoretical-physics-research-atlas/blob/a722fedb9ed234a86b93970e30ffcc32a6a0c9f5/research/problems/93-cft-weak-charge-superadditivity.md
[cmp]: https://github.com/ACACIA0047/research-atlas-comparator/blob/72201c4d1bb22ac9b06ba920b9ca0e5daf6e3c9b/problem/0093-cft-weak-charge-superadditivity/statement.md
[prod]: https://github.com/ACACIA0047/cft-charge-convexity/blob/31d7ca168067b994ddb8f9cbd3a9fa31449b59de/research/cft-weak-charge-superadditivity/work/product-spectrum.md
[finite]: https://github.com/ACACIA0047/cft-charge-convexity/blob/31d7ca168067b994ddb8f9cbd3a9fa31449b59de/research/cft-weak-charge-superadditivity/work/current-crossing-gauging.md
[n4]: https://github.com/ACACIA0047/cft-charge-convexity/blob/31d7ca168067b994ddb8f9cbd3a9fa31449b59de/research/cft-weak-charge-superadditivity/work/hyperkahler-stratum-n4.md
[status]: https://github.com/ACACIA0047/cft-charge-convexity/blob/31d7ca168067b994ddb8f9cbd3a9fa31449b59de/research/cft-weak-charge-superadditivity/output/status.md
[attempt]: https://github.com/ACACIA0047/research-atlas-cache/blob/2b73a713d7c90aa2cedcfd7ee70db6b8a544a82b/problem/0093-cft-weak-charge-superadditivity/attempt/20261211-charge-frontier-atlas-93/ATTEMPT.md
[source]: https://github.com/ACACIA0047/research-atlas-cache/blob/2b73a713d7c90aa2cedcfd7ee70db6b8a544a82b/problem/0093-cft-weak-charge-superadditivity/attempt/20261211-charge-frontier-atlas-93/source.md
[compact]: https://github.com/ACACIA0047/research-atlas-cache/blob/2b73a713d7c90aa2cedcfd7ee70db6b8a544a82b/problem/0093-cft-weak-charge-superadditivity/attempt/20261211-charge-frontier-atlas-93/compact.md
[ray]: https://github.com/ACACIA0047/research-atlas-cache/blob/2b73a713d7c90aa2cedcfd7ee70db6b8a544a82b/problem/0093-cft-weak-charge-superadditivity/attempt/20261211-charge-frontier-atlas-93/ray.md
[sam]: https://mathweb.ucsd.edu/~ssam/old/22W-202B/notes.pdf#page=59
[gordan]: https://www.home.uni-osnabrueck.de/wbruns/brunsw/Sedano.pdf#page=23
[ver]: https://stacks.math.columbia.edu/tag/0EGH
[cls]: https://pi.math.cornell.edu/~tsh/cornell-only/cox-little-schenck-toric.pdf#page=90
[branch]: https://arxiv.org/pdf/1711.09801#page=1
[sw]: https://arxiv.org/html/2301.08262v3#S2.SS2
[crs]: https://arxiv.org/html/2406.19441v2#S3.SS6
[cohen]: https://arxiv.org/abs/2503.16603v1
[ps]: https://arxiv.org/abs/2607.28726v1
[op]: https://arxiv.org/abs/2612.08194v1
[hex]: https://hexagonmath.org/api/v1/works?q=superadditivity
[oai]: https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/MathematicalPhysics/Fock/Operators.lean#L116-L169
[gdm]: https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/Variational/InfimalConvolution.lean
[gf]: https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Algebra/Vertex/FreeFermion/Fock.lean
[ant]: https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/README.md
[ac]: https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/3sum-apsp/ThreeSumApsp/Spec/Sec3/Theorem17/Chunks.lean
[fg]: https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/GroupTheory/Finiteness.lean#L844-L897
[semi]: https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/ModelTheory/Arithmetic/Presburger/Semilinear/Basic.lean#L104
[lcm]: https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Algebra/GCDMonoid/Finset.lean#L69
[card]: https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Data/Finset/Card.lean#L679
[inf]: https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Order/ConditionallyCompleteLattice/Basic.lean#L426-L449
[sort]: https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Data/Finset/Sort.lean#L191-L204
[sum]: https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean#L584-L592
