# Charge progression supplement

[中文陈述与证明](result.zh.md) · [English statement and proof](result.en.md) · [Source](../Occupation/Interval.lean) · [Audit](Audit.lean) · [Build](build.txt) · [Types and axioms](lean.txt)

The independent entry `Occupation.Interval` adds a discrete convexity theorem to the [main project](../README.md). Every populated integer charge starts an occupied infinite progression with nondecreasing first differences. The step is determined by an auxiliary abelian constraint. For paired free modes the original magnitude formula suffices. The stronger result can fail at **every** step for general strong factors.

## Proof map

All local names below have prefix `Occupation.Interval`.

| Part | Source and declaration | Use |
| --- | --- | --- |
| Univariate input | [Discrete](../Occupation/Interval/Discrete.lean) `IsDiscreteConvex`, `isDiscreteConvex_iff_monotone_sub`, `IsDiscreteConvex.add_le_add_of_lt` | Adapted PaperLib statements for forward differences and a one-step balancing move |
| Ground energy | [Balance](../Occupation/Interval/Balance.lean) `ground_convex`, `balance`, `exchange` | Extend the fermionic prefix and bosonic linear formulas to paired transfers |
| Charge difference | [Difference](../Occupation/Interval/Difference.lean) `doubled`, `delta`, `mix_charge`, `mix_energy` | Keep the common count, split the excesses, exchange the completed parts |
| Shifted inequality | [Spectrum](../Occupation/Interval/Spectrum.lean) `of_difference`, `intervalSpectrum`, `OnResidues.forward`, `searchedStep` | All occupied origins and all nonnegative increments |
| Presentation | [Effective](../Occupation/Interval/Effective.lean) `join_eq`, `computedStep`, `effective`, `presented` | Computable equations and the invariant Hilbert-space joint point spectrum |
| Unconstrained specialization | [Free](../Occupation/Interval/Free.lean) `independent`, `paired_with`, `paired`, `convexConvolution` | The unmodified magnitude rule for paired modes and discretely convex factors |
| Limit | [Limit](../Occupation/Interval/Limit.lean) `Limit.no_step` | An even strong factor with unit one for superadditivity and no step for discrete convexity |

## Verification

Use the same pinned dependencies and working directory as the core project. From the parent project directory on an independent machine with the cache prepared, run

```sh
export LEAN_NUM_THREADS=1
lake build +Occupation.Interval
lake env lean -j1 interval/Audit.lean
```

The main entry and its audit are unchanged. The supplement has a separate import and audit. Both supplemental commands exited with code zero in the shared cache. The declaration check covered 131 declarations in 8 additional modules, with 21 type checks and 21 named axiom checks. It rejects any transitive dependency outside `propext`, `Classical.choice` and `Quot.sound`. The step computed for the parity presentation was 4, a sufficient step. The earlier value 2 is the minimum uniform unit for superadditivity from zero. The free paired weight list with repetitions, a zero and both signs returned 6.

## Dependency

The [upstream PaperLib module](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Order/Monotone/DiscreteConvex.lean) is from the same Google DeepMind commit as the two other PaperLib extracts. Original Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The [local extract](../Occupation/Interval/Discrete.lean) retains the copyright and source lines 315–327, 374–376, 382–394 and 406–412. The new import, section boundaries and namespace avoid a dependency on the separate balancing-extrema library. The comparison helper is a private lemma with its source and proof included. See the [Apache-2.0 license](../vendor/deepmind/LICENSE), [modification log](../vendor/README.md) and [project manifest](../lake-manifest.json).
