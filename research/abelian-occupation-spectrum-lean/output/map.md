# 引理与原稿对照 · Proof map

[中文陈述](result.zh.md) · [English statement](result.en.md) · [Lean entry](Occupation.lean) · [Audit commands](Audit.lean)

下表的声明从 `Occupation` 命名空间起算。原稿名称指单元内固定的版本。The position labels refer to sections of the archived source texts. Every module link below is relative to the standalone Lean project.

| 原稿位置 · Manuscript passage | Lean module and declaration | 证明范围 · Scope |
| --- | --- | --- |
| Review, Discrete Spectrum 1 | [Label](Occupation/Label.lean) `Generates.positive`, `label_onLattice_with` | 正荷生成元和每个倍数的实现 · A positive generator and actual occupancy |
| Review, Discrete Spectrum 2 | [Block](Occupation/Block.lean) `selectCounts`, `extract` | 允许正项超额，按原位置提取整块 · Excess positive charge and selection by position |
| Review, Discrete Spectrum 3 and compact, 拆分 | [Label](Occupation/Label.lean) `sum_of_mem_closure`, `splitLabel`, `label_onLattice` | 允许标签关系与重复正荷，非正项全留在余部 · Label relations, repeated weights, nonpositive complement |
| Review, Discrete Spectrum, infimum | [Sector](Occupation/Sector.lean) `OnLattice`, `Attained`, `Reduction` and [Label](Occupation/Label.lean) `label_attained` | 按能量集合区分空扇区，另证任意非空纤维取到下确界 · Explicitly populated fibers and a separate attainment argument |
| Review, Lean Scope 1 | [Constraint](Occupation/Constraint.lean) `kernel_fg`, `kernel_generators` | 有挠交换群也可用 · Arbitrary abelian target including torsion |
| Review, Lean Scope 2 and compact (1), (3) | [Mode](Occupation/Mode.lean) `Statistic.fermion_index`, `fermion_min` in the same namespace, `Statistic.boson_min`, `groundEnergy_isLeast`, `groundEnergy_add` | 对角种类的配置极小值与超可加性 · Lowest bosonic multiset and fermionic subset, followed by superadditivity |
| Review, Lean Scope 3 and compact (2) | [Constraint](Occupation/Constraint.lean) `mem_spectrum`, `spectrum_reduction`, `spectrum_inf_eq`, `occupationSpectrum` | 从全部允许模式到按荷极小化 · Minimization over all admissible configurations |
| Compact, 假设与单位 | [Cutoff](Occupation/Cutoff.lean) `finite_cutoff` | 正最低能量及发散条件下有限截断 · Finite cutoff with positive ground modes and divergent energies |
| Compact (4), abelian case | [ZeroSum](Occupation/ZeroSum.lean) `MinimalRelation.finite_bound`, `MinimalRelation.integer_bound`, [Generate](Occupation/Generate.lean) `Algorithm.mem_closure_impose`, `Algorithm.mem_closure_rows`, [Effective](Occupation/Effective.lean) `Algorithm.effectiveSpectrum` | 从有限群及整数行直接枚举生成系 · Certified enumeration from a finite group and integer rows |
| Review, character action extension | [Action](Occupation/Action.lean) `Diagonal.unitaryAction`, `continuous_act`, `project_orthogonal`, `fixed_eq_closed_span` | 真正的复 Hilbert 空间、正交投影与闭张成 · Unitary action, orthogonal projection and closed span |
| Compact, joint weight spaces | [Projection](Occupation/Projection.lean) `Projection.character_formula`, `fixed_support`, `invariant_projection`, `continuous_actions`, `fixedSpectrum_eq`, `projectedSpectrum` | 由逐模式字符得到全部联合点谱 · All joint point levels from mode characters |
| Review, normalization example | [Example](Occupation/Example.lean) `Example.single_particle`, `plus_realized`, `mixed_certificate`, [Normalization](Occupation/Normalization.lean) `Example.parent_not_periodic`, `agrees_on_invariants`, `mixed_projection` | 核上复原整数荷，实际投影单位一 · Integral restricted circle, unit one for the invariant spectrum |
| Product spectrum, Exact reduction and Strong factor closure | [Convolution](Occupation/Convolution.lean) `Pair.reduction`, `convolution_inf_eq`, `weightedPositive`, `weightedConvolution` | 有符号整数分配、正负占据换元和旧因子数公式 · Signed allocations, pair cancellation and the original factor count |
| Product spectrum, Free matter application | [Free](Occupation/Free.lean) `Free.strong`, `Free.reduction`, `Free.freeSpectrum` | 输入为共轭的自由模式塔 · Conjugate free-mode towers as input |
| Product spectrum, Arithmetic limitation and Weak factor obstruction | [Obstruction](Occupation/Obstruction.lean) `Obstruction.arithmetic_limit`, `combined_isLeast`, `weak_not_closed` | 拆分失败和弱因子反例的逻辑地位不同 · A splitting obstruction and a separate sequence-level counterexample |
| Extension of Arithmetic limitation | [Capacity](Occupation/Capacity.lean) `Capacity.least_iff_fits`, `gap_of_not_fits`, `Four.minimum_sixty`, `Four.minimum_full`, `Four.lcm_fails` | 另设具体模式代价，证明能量不等式在未放大公倍数失败 · Explicit positive divergent towers realizing a strict energy violation |
| Absolute-charge extension | [Residue](Occupation/Residue.lean) `complementary_residues`, `extract_absolute`, [Absolute](Occupation/Absolute.lean) `absolute_onLattice`, `weightedReduced`, [Comparison](Occupation/Comparison.lean) `Projection.projectedAbsolute`, `Capacity.Four.first_lcm_multiple` | 不同非零荷大小给出的第二单位 · A second rule counting the distinct nonzero magnitudes |
| Sharp multiplier, arithmetic | [Arithmetic](Occupation/Sharp/Arithmetic.lean) `Sharp.family_exists`, `Sharp.Family.lcm_weight`, `mass_cap`, `outside` | Sylvester–Znám 方程至公倍数、容量与受限分配 · Denominators, LCM and the expanded box |
| Sharp multiplier, spectral minima | [Tower](Occupation/Sharp/Tower.lean) `Sharp.Tower.gap`, `realize`, [Minimum](Occupation/Sharp/Minimum.lean) `Sharp.Family.first_minimum`, `second_minimum` | 从所有正负费米子集到两段精确谱式 · Two exact charge windows for actual fermionic subsets |
| Sharp multiplier, uniform quantifier | [Absolute](Occupation/Absolute.lean) `absolute_onLattice_with`, `weightedReduced_with`, [Optimal](Occupation/Sharp/Optimal.lean) `Sharp.Family.defect`, `threshold`, `Sharp.sharp_multiplier` | 同一能谱各乘数的充要条件及反例对 · Exact threshold and explicit violating pair for the same fixed towers |
| Uniform test, equivalence | [Split](Occupation/Uniform/Split.lean) `SplitsAt`, [Barrier](Occupation/Uniform/Barrier.lean) `Uniform.all_iff_splits`, `all_iff_fermions` | 逐标签拆分与所有费米塔的等价 · Universal fermion tests and exact splitting |
| Uniform test, computation | [Test](Occupation/Uniform/Test.lean) `Uniform.bounded_iff`, [Least](Occupation/Uniform/Least.lean) `Uniform.test_all`, `obstruction_fails`, `Algorithm.optimalUnit_spec` | 至多 $k$ 项、完整子盒、失败反例与最小单位 · Bounded generation, subboxes, obstruction and optimum |
| Uniform test, invariant space | [Projection](Occupation/Uniform/Projection.lean) `Projection.optimalPresented`, `Example.redundant_optimum` | 方程和荷等价时传递最小普适单位 · Transfer by equivalent zero tests and restricted charges |
| Paired weights | [Paired](Occupation/Uniform/Paired.lean) `Uniform.Paired.lcm_dvd`, `Uniform.sharp_uniform` | 固定权表后分类全部普适单位 · Classification over all units at fixed weights |
| Independent signed species | [Free](Occupation/Signed/Free.lean) `Signed.lcm_dvd`, [Box](Occupation/Signed/Box.lean) `Signed.Family.outside`, [Tower](Occupation/Signed/Tower.lean) `low`, `high`, [Optimal](Occupation/Signed/Optimal.lean) `Signed.sharp_positive` | 只计正荷的乘数界可达 · Sharp multiplier counting positive values alone |

定理七的差荷辅助核、一阶差分、逐剩余类不等式及强因子的适用边界另列于[补充映射](interval/README.md)。The supplemental map also records the precise univariate convexity extract and its audit.

## 归属 · Attribution

**定性子格。** 从任一有限表示 $\mathbb N^s\to\Gamma$ 拉回条件 $Q\ge0$，得到有理多面锥内的格点。由 [Gordan 引理](https://www.home.uni-osnabrueck.de/wbruns/brunsw/Sedano.pdf#page=23) 取像，非负次子幺半群有限生成。其幺半群代数按荷分级。[Stacks Project 引理 10.56.2](https://stacks.math.columbia.edu/tag/0EGH) 给出充分可除的 Veronese 子代数在零次部分上由一次元生成。比较单项式基即可分解任意指定的正倍数标签，零次项并入余部。再取正荷的公倍数确保占据。这里概述经典推论，Lean 源码直接证明定量分块。

**Qualitative sublattices.** Pull the condition $Q\ge0$ back along a finite presentation. Gordan's lemma gives finite generation of the lattice points of the resulting rational cone, hence also of their image. Apply the Veronese lemma cited above to the charge-graded monoid algebra. Comparing monomials yields the splitting, with the degree-zero part absorbed into one side. A further common multiple of a positive charge guarantees occupancy. The Lean proof instead works directly with the quantitative block count.

**纯正权。** 当全由正项给出指定总荷时，合并相同权重后，$\sum_w w x_w=L$ 是一个维数 $r-1$ 的格单纯形。取一个格顶点作原点，在相应的核格中使用[格多面体膨胀的整数分解性质](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/53B2EE065E7434C11A6BE7EE8DA147FF/S0008439500023080a.pdf/convex-normal-pairs-of-polytopes.pdf#page=1)，$r\ge3$ 时 $(r-2)L$ 已足够。点和线段取 $L$ 即可。带负荷时正项和可能超额，该等式截面推导不能直接套用。整数行算法使用的 $2D+1$ 只是易于计算的界。已有[原始分拆恒等式界](https://math.berkeley.edu/~bernd/GBCP.pdf#page=30)和[整数零和序列界](https://www2.math.ethz.ch/EMIS/journals/INTEGERS/papers/n70/n70.pdf#page=2)更精细。

**Positive weights.** For an exact total of positive terms the weight simplex is a lattice simplex of dimension $r-1$ after translation. The classical dilation bound just cited gives $\max(1,r-2)L$. Negative terms can leave the positive total off the prescribed slice. The one-row bound $2D+1$ used for enumeration is deliberately elementary. Sharper primitive partition and zero-sum bounds are known.

**近期正权结果。** [Muller–Paemurru, arXiv:2510.03036v2](https://arxiv.org/pdf/2510.03036v2#page=7) 的定理 1.24 已给正权 Veronese 生成上界，允许按等价变换缩短权向量。推论 5.5、例 1.25 和定理 8.7 涉及生成与各维的分解障碍。[注 1.32](https://arxiv.org/pdf/2510.03036v2#page=9) 明列 $(2,12,15,20)$。[引理 8.1、8.5(a)(b)，注 8.6 与定理 8.7](https://arxiv.org/pdf/2510.03036v2#page=37) 给出 Sylvester 递推、附加 $P-1$ 以及相应的权和容量族。另见 [Adeyemo–Bunnett–Levicán-Santibáñez, arXiv:2510.05076v1](https://arxiv.org/pdf/2510.05076v1#page=3) 的矩形单纯形方法。这里用各绝对值类的净荷和逐项取模直接证明有符号版本。只要正负权先成对消去，剩下有负类时正类至少少一类，全正时可用经典定理，也能理解这个上界。

**Recent positive-weight work.** The references above already give positive-weight generation and sharp arithmetic obstructions, including the weight tuple of the four-tower example. Our signed proof uses complementary residues of the signed totals in each magnitude class. Equivalently, after cancelling opposite occurrences of the same magnitude, either fewer positive classes remain or the positive-weight result applies. The arithmetic input for Theorem 4 is the family of Muller–Paemurru, Lemmas 8.1 and 8.5, Remark 8.6 and Theorem 8.7, including the final denominator $P-1$. The strict spectral failure additionally requires the explicit energy construction. The exact two-window formulas and the common choice of penalties identify the threshold on a single spectrum for each cardinality.

**带符号的容量族。** 定理六的正权和容量已有 [Muller–Paemurru 定理 8.8](https://arxiv.org/pdf/2510.03036v2#page=41)。本地对负一荷、同一能谱排除所有较小乘数、最小普适单位另作证明。Theorem 6 uses the positive weights and capacities of Theorem 8.8 there. The extra species, energy estimates and simultaneous quantifier enter the spectral argument.

**纤维分解与周期性。** 整数矩阵纤维的 Minkowski 分解见 [Eisenschmidt–Hemmecke–Köppe](https://arxiv.org/abs/0704.2708)。[Ligthart 命题 7 与定理 1](https://arxiv.org/pdf/2606.30330v2#page=7) 已将对列变号封闭的矩阵族的整数分解性质与所有偏移、可分凸目标的直线凸性联系，并给出周期凸性定理。该文观察 5、引理 6 与命题 7 的证明还分别使用保持符号的差分解及可取无穷值的盒指示函数。此处定理五固定一个核与一条荷，判定从零开始的全正倍数超可加性。它用正且发散的费米谱给必要性，并计算该量词下的最小单位。The cited integer-programming results address Minkowski decomposition of fibers and periodic convexity for separable convex costs. Theorem 5 treats a fixed kernel and grading, tests superadditivity on the positive ray via strictly positive divergent modes and minimizes that uniform unit. No priority claim is intended.

**本地增量。** 旧稿给因子数版本与两条边界，紧群稿把分块用于带荷标签且按不同正值计数，独立复核指定阿贝尔核与正负占据换元。本次实现把分块、最小化、生成、实际固定子空间与联合本征向量接成 Lean 证明，另给出无强制增长时的取小和有显式表示时的生成系算法。复用的外部声明与修改见[来源记录](vendor/README.md)。定理四确定的是公倍数乘数，定理五的最小性须保留普适量词。未声称每一固定谱任意单位的最优性、一般分块的首创性或全题解答。

**Local contribution.** The earlier product manuscript supplied the factor-count unit and the limitations. The compact-group manuscript applied the split to charged labels using distinct positive values. The independent review specified the abelian kernel and the positive/negative occupation reduction. This development verifies those steps, proves attainment even without coercivity, computes generators for explicit presentations and identifies a genuine invariant Hilbert subspace and joint point spectrum. For a single fixed spectrum the sharpness statement concerns multiples of the LCM. Unrestricted units are classified under the separate uniform quantifier. The project makes no priority claim.

## 输入锚点 · Source key

| Key | Fixed source |
| --- | --- |
| Review | `charge-update.md`, SHA-256 `ce4507d676ba39b9710661e7c9547c02331c4d340fcb1d55bd201aa86ee81a4e` |
| Compact | `compact.md`, SHA-256 `b8b198dea1211dd1731a0770c53f7c023e5e133ee96d95dcb853e72654b89d38` |
| Product spectrum | `product-spectrum.md`, SHA-256 `d320f071e7122a35004875161b36a36086fda45cca04510e8e9c54741ce98805` |
