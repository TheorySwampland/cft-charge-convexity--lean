# 源码复用记录

2026-12-12 从本机 `review/charge-update.md`、`review/upstream.md`、`screen/field.md`、`screen/upstream.md` 与上游路径索引复查。通过公开远端 HEAD 核对下列版本，读取固定提交源码。对未引入的项目只比较声明，未声称验证其公理闭包。查重不构成首创性证明。

* [OpenAI CountSelection](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/Bounded/CountSelection.lean) 仅依赖 Mathlib，给出 `Fin n` 各箱容量内总数恰为指定数的选择。原样使用，[许可](../output/vendor/openai/LICENSE)为 Apache-2.0。原 Lean 4.34.1，Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`。[同仓提取定理](../input/upstream/WeightedVeroneseExtraction.lean) 假设正权、总度恰为 $k n L$，取出 $n L$。本题允许负荷使正项超额，并要求按不同正值数 $r$ 的 $\max(1,r-1)L$。保留容量选择，另证足量、分组与原标签提升。
* [Google DeepMind DavenportConstant](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/RingTheory/DedekindDomain/DavenportConstant.lean) 的 [原文](../input/upstream/DavenportConstant.lean) 提供有限群极小零和序列长度上界。`IsMinimalZeroSumSeq.le_card` 假设有限交换群和不可拆的零和序列。原 Lean 4.36.0，Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`，[许可](../output/vendor/deepmind/LICENSE)为 Apache-2.0。
* [Anthropic Chunks](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/3sum-apsp/ThreeSumApsp/Spec/Sec3/Theorem17/Chunks.lean) 按 3SUM/APSP 的行列索引整理类别，缺少有符号荷拆分。Lean 4.33.1，Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`，Apache-2.0。未移植。
