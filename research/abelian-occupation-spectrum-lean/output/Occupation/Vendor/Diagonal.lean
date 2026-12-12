/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/-
Extract from TauCeti e0c9948c9a026d0ec4127fb1b9869c43aac2c83c.
Local namespace, reduced imports and section variables. For the exact line
ranges and the Apache-2.0 license see vendor/README.md and vendor/tauceti/.
-/
module

public import Mathlib.Analysis.Normed.Lp.lpHolder
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Positive

@[expose] public section

namespace Occupation.Tau

open lp
open scoped lp ENNReal InnerProductSpace ComplexConjugate

section
variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] {p : ℝ≥0∞}

/-- Two sequences whose coordinates have the same norms have the same `ℓᵖ` norm. For instance,
the sequence of norms `i ↦ ‖f i‖` of `f ∈ ℓᵖ` has `ℓᵖ` norm `‖f‖`. -/
theorem norm_eq_of_forall_norm_eq {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] {f : lp E p}
    {g : lp F p} (h : ∀ i, ‖f i‖ = ‖g i‖) : ‖f‖ = ‖g‖ := by
  rcases eq_or_ne p 0 with rfl | hp
  · have hs : {i | f i ≠ 0} = {i | g i ≠ 0} := by
      ext i
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← norm_ne_zero_iff, h i, norm_ne_zero_iff]
    simp only [norm_eq_card_dsupport, hs]
  · exact (norm_mono hp fun i ↦ (h i).le).antisymm (norm_mono hp fun i ↦ (h i).ge)

end
section
variable {ι 𝕜 : Type*} {E F : ι → Type*} [NontriviallyNormedField 𝕜]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace 𝕜 (F i)]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The direct sum `⊕ T i` maps the `i`-th coordinate vector `single i x` to `single i (T i x)`. -/
@[simp]
theorem mapCLM_single [DecidableEq ι] (T : ∀ i, E i →L[𝕜] F i) {K : ℝ} (hK : 0 ≤ K)
    (hTK : ∀ i, ‖T i‖ ≤ K) (i : ι) (x : E i) :
    mapCLM p T hK hTK (lp.single p i x) = lp.single p i (T i x) := by
  ext j
  rcases eq_or_ne j i with rfl | h
  · simp
  · simp [Pi.single_eq_of_ne h]

end

section Multiplier

variable {ι 𝕜 : Type*} [NontriviallyNormedField 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Coordinatewise multiplication by a bounded scalar family on `lp`. -/
noncomputable def diagonalCLM (d : ℓ^∞(ι, 𝕜)) : ℓ^p(ι, 𝕜) →L[𝕜] ℓ^p(ι, 𝕜) :=
  mapCLM p (fun i ↦ d i • ContinuousLinearMap.id 𝕜 𝕜) (norm_nonneg d)
    (fun i ↦ by
      rw [norm_smul, ContinuousLinearMap.norm_id, mul_one]
      exact norm_apply_le_norm ENNReal.top_ne_zero d i)

/-- The coordinates of a diagonal operator are the coefficientwise products. -/
@[simp]
theorem diagonalCLM_apply (d : ℓ^∞(ι, 𝕜)) (x : ℓ^p(ι, 𝕜)) (i : ι) :
    diagonalCLM d x i = d i * x i := by
  simp [diagonalCLM]


/-- Diagonal operators act diagonally on the coordinate vectors. -/
@[simp]
theorem diagonalCLM_single [DecidableEq ι] (d : ℓ^∞(ι, 𝕜)) (i : ι) (a : 𝕜) :
    diagonalCLM d (lp.single p i a) = lp.single p i (d i * a) := by
  simp [diagonalCLM]

/-- Multiplying coefficient families composes their diagonal multipliers. -/
theorem diagonalCLM_mul (d e : ℓ^∞(ι, 𝕜)) :
    diagonalCLM (p := p) (d * e) = (diagonalCLM d).comp (diagonalCLM e) := by
  ext x i
  simp [mul_assoc]

end Multiplier

variable {ι 𝕜 : Type*} [RCLike 𝕜]

/-- A bounded diagonal operator on `ℓ²(ι, 𝕜)` is self-adjoint if and only if each diagonal entry is
fixed by conjugation. -/
@[simp]
theorem isSelfAdjoint_diagonalCLM_iff (d : ℓ^∞(ι, 𝕜)) :
    IsSelfAdjoint (diagonalCLM (p := 2) d) ↔ ∀ i, star (d i) = d i := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  refine ⟨fun h i ↦ ?_, fun h x y ↦ ?_⟩
  · classical
    simpa [lp.inner_single_left, lp.inner_single_right] using
      h (lp.single 2 i (1 : 𝕜)) (lp.single 2 i (1 : 𝕜))
  · simp only [ContinuousLinearMap.coe_coe, lp.inner_eq_tsum, diagonalCLM_apply]
    refine tsum_congr fun i ↦ ?_
    have hi : conj (d i) = d i := h i
    rw [← smul_eq_mul, ← smul_eq_mul, inner_smul_left, inner_smul_right, hi]

end Occupation.Tau
