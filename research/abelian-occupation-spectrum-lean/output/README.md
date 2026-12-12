# Abelian occupation spectrum

[中文定理与证明](result.zh.md) · [English statement and proof](result.en.md) · [原稿映射与归属 / Proof map](map.md) · [依赖 / Dependency](dependency.md) · [源码许可 / Vendor](vendor/README.md)

本目录为独立 Lean 工程。核心结论含任意阿贝尔约束核、真实玻色及费米模式的固定荷最低能量、对角字符在复 Hilbert 空间上的实际不变谱、整值有符号加权卷积、显式整数方程的生成系算法与两种充分单位。所有不等式都包含同一正单位的全部正倍数的非空性。[入口](Occupation.lean)汇集正式证明。[审计](Audit.lean)单独导入工程检查类型、传递公理与数值样例。

This directory is self-contained apart from the pinned Lean and Mathlib dependencies. Every lattice statement includes occupancy of all positive multiples. The result applies to the specified discrete spectra with a genuine diagonal Hilbert-space projection. Extending it to an arbitrary local interacting CFT would require additional theorems identifying the complete joint spectrum. There is no faithful Atlas #93 Comparator target. No Comparator result is claimed.

[最小普适单位与带符号尖锐界](uniform.zh.md) · [Uniform units and sharpness](uniform.en.md)

[逐剩余类凸性补充](interval/result.zh.md) · [Convexity on charge progressions](interval/result.en.md) · [Supplemental audit](interval/README.md)

## Entry point

| Declaration | Main result |
| --- | --- |
| `Occupation.occupationSpectrum` | Finite generation from the abelian constraint, attainment and the distinct-positive-weight unit |
| `Occupation.Algorithm.effectiveSpectrum` | Executable unit for a finite abelian component and integer equations |
| `Occupation.Projection.projectedSpectrum` | The same statement on the invariant joint point spectrum |
| `Occupation.Projection.invariant_projection` | Orthogonal projection and closed span of the invariant mode vectors |
| `Occupation.weightedPositive`, `Occupation.weightedConvolution` | Original factor-count formula and signed/neutral weights |
| `Occupation.absolute_onLattice`, `Occupation.weightedReduced` | Second formula using distinct nonzero absolute weights |
| `Occupation.Free.freeSpectrum` | Signed convolution from two conjugate towers of actual modes |
| `Occupation.Capacity.Four.first_lcm_multiple` | Explicit fermionic spectrum that fails at 60 and works at 120 |
| `Occupation.Sharp.sharp_multiplier` | One fixed system of $t+2$ conjugate fermion pairs works at $ML$ exactly for $M\ge t$, for each $t\ge2$ |
| `Occupation.Uniform.test_all`, `Occupation.Uniform.obstruction_fails` | Finite test with a positive divergent fermion counterexample on rejection of a positive candidate |
| `Occupation.Algorithm.optimalUnit_spec`, `Occupation.Projection.optimalPresented` | Least unit valid uniformly over statistics and energies at fixed kernel and charge |
| `Occupation.Uniform.sharp_uniform` | All uniform units for the paired examples, including the necessary LCM |
| `Occupation.Signed.sharp_positive` | Sharp positive-count multiplier with an unpaired charge $-1$ |
| `Occupation.Example.mixed_projection` | A charge integral only after projection, with unit 1 |

## Reproduction

Use the project directory as working directory. Install the toolchain named in [lean-toolchain](lean-toolchain) with elan. The [manifest](lake-manifest.json) pins the full dependency graph. The following commands are for an independent machine with network access and an empty package cache.

```sh
export LEAN_NUM_THREADS=1
lake exe cache get
lake build +Occupation
lake env lean -j1 Audit.lean
```

If an exact Mathlib checkout with its dependencies and compiled cache already exists, the optional command `uv run --no-project python script/cache.py <mathlib-directory>` writes a local ignored `.lake/package-overrides.json` after validating the tracked revisions. Then use the last two Lake commands. On the shared research machine use the current single queue from the enclosing unit's entry for each Lean command.

The [audit transcript](audit/lean.txt) records the elaborated types with implicit and instance parameters, key definitions, `#print axioms` and eight executable evaluations. The audit rejects any dependency outside `propext`, `Classical.choice` and `Quot.sound` in the imported project inventory. Numerical evaluations illustrate the definitions. The proofs do not take those evaluations as inputs.

The [incremental build](audit/build.txt) and [audit](audit/lean.txt) both exited successfully. The audit covered 1,021 declarations in 40 project modules with 86 explicit type checks and 95 named axiom reports. The [earlier transcript](audit/core.txt) covers the core checkpoint before the sharp multiplier supplement. To check file integrity from this directory use `shasum -a 256 -c audit/SHA256` or `uv run --no-project python script/record.py`. These check the source and evidence files against the recorded digests. Proof verification uses the Lean commands above.

The optional [charge progression supplement](interval/README.md) imports the core results it uses through a separate entry. Build it with `lake build +Occupation.Interval` and check it with `lake env lean -j1 interval/Audit.lean`. Its [separate log](interval/lean.txt) adds 8 modules and 131 declarations. The two audit inventories cover 48 distinct modules and 1,152 declarations in total. The supplement uses the same dependency pins and has one more attributed PaperLib extract.

## Interpretation

The sufficient unit based on positive charges can ignore negative-only values. The second formula counts their magnitudes as well. In particular, a smaller multiplier in the latter formula can come with a larger least common multiple. An abstract group kernel is proved finitely generated without a choice of input presentation. The executable construction from constraints uses a finite group and finitely many integer components. The project neither assumes nor computes a general compact group's invariant ring.
