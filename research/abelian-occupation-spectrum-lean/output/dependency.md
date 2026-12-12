# Dependency and license

The only direct Lake dependency is Mathlib. The [manifest](lake-manifest.json) pins its full dependency graph. There is no Atlas dependency. The following upstream license files were read at the cached revisions. [Checkout evidence](audit/checkout.txt) records the revision comparison.

| Package | Commit and license file | License |
| --- | --- | --- |
| Lean | [v4.37.0-rc1](https://github.com/leanprover/lean4/blob/v4.37.0-rc1/LICENSE) | Apache-2.0, see also the toolchain’s third-party notices |
| mathlib | [`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/LICENSE) | Apache-2.0 |
| plausible | [`0d8633efc105d6b15b59a8103614ae0291ee8827`](https://github.com/leanprover-community/plausible/blob/0d8633efc105d6b15b59a8103614ae0291ee8827/LICENSE) | Apache-2.0 |
| LeanSearchClient | [`146200e1ecbf7397e361475b5c0905adc5fe0670`](https://github.com/leanprover-community/LeanSearchClient/blob/146200e1ecbf7397e361475b5c0905adc5fe0670/LICENSE) | Apache-2.0 |
| importGraph | [`cf947504529b8e2ee114e852133d13e4ac923e9b`](https://github.com/leanprover-community/import-graph/blob/cf947504529b8e2ee114e852133d13e4ac923e9b/LICENSE) | Apache-2.0 |
| proofwidgets | [`197b8bdfd8bbfea6dff6ac04170a710b231c3aaa`](https://github.com/leanprover-community/ProofWidgets4/blob/197b8bdfd8bbfea6dff6ac04170a710b231c3aaa/LICENSE) | Apache-2.0 |
| aesop | [`637fdbb8689a3387a82568b07355231f892144d7`](https://github.com/leanprover-community/aesop/blob/637fdbb8689a3387a82568b07355231f892144d7/LICENSE) | Apache-2.0 |
| Qq | [`ad0c9f87cfe7b41b93446472004724a1646a22f4`](https://github.com/leanprover-community/quote4/blob/ad0c9f87cfe7b41b93446472004724a1646a22f4/LICENSE) | Apache-2.0 |
| batteries | [`87486d547af639cb39c01f0d2f8025aa47d7dde1`](https://github.com/leanprover-community/batteries/blob/87486d547af639cb39c01f0d2f8025aa47d7dde1/LICENSE) | Apache-2.0 |
| Cli | [`c830de39b67d5d447d854a4e390fff9bb0a9c897`](https://github.com/leanprover/lean4-cli/blob/c830de39b67d5d447d854a4e390fff9bb0a9c897/LICENSE) | MIT |

## Included source

The four core extracts under [Occupation/Vendor](Occupation/Vendor/) and one optional [PaperLib extract](Occupation/Interval/Discrete.lean) come from three projects. They are distributed with the upstream license texts and modification notes in [vendor](vendor/README.md). The remaining local work has no new public license assigned here. The original research material in the enclosing unit is separate from the Lean package. This package contains no downloaded build cache.
