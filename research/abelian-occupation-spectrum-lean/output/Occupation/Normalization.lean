module

public import Occupation.Example
public import Occupation.Projection
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

@[expose] public section

/-!
# Integral normalization after projection

The abstract presentation is allowed to use a different target group from
the characters. Only their zero tests have to agree. The concrete example
shows a nontrivial action at 2π on the parent and agreement with the charge
circle at every real parameter on the invariant subspace.
-/

namespace Occupation

open scoped lp
open Diagonal

noncomputable section

namespace Projection

variable {I K T : Type*} [Fintype I] [DecidableEq I] [Group K]
  [AddCommGroup T] [Fintype T] [DecidableEq T] {d : ℕ}
  (κ : I → K →* Circle) (χ : (I → ℕ) →+ T × (Fin d → ℤ))
  (hχ : ∀ x, χ x = 0 ↔ constraint κ x = 0)

include hχ in
theorem presentation :
    AddSubmonoid.closure (Algorithm.candidates χ : Set (I → ℕ)) = Kernel (constraint κ) := by
  rw [Algorithm.closure_candidates]
  ext x
  exact hχ x

include hχ in
/-- Given explicit equations for the character test, use their actual
enumerated generators in the joint point-spectrum theorem. -/
theorem withPresentation (σ : I → Statistic) (Q : Kernel (constraint κ) →+ ℤ)
    (e : I → ℕ → ℝ) (h0 : ∀ i j, 0 ≤ e i j) (he : ∀ i, Monotone (e i))
    (hp : ∃ x, 0 < Q x) :
    OnLattice (fixedSpectrum σ κ Q e)
      (chargeUnit (weights Q (Algorithm.restrict (constraint κ)
        (Algorithm.candidates χ) (presentation κ χ hχ)))) := by
  rw [fixedSpectrum_eq]
  exact spectrum_onLattice σ (constraint κ) Q e h0 he hp (Algorithm.generates_restrict _ _ _)

end Projection

namespace Example

open Projection

def flavor (i : Fin 4) : Circle →* Circle :=
  circleWeight ((![1, -1, 1, -1] : Fin 4 → ℤ) i)

theorem flavor_continuous (i : Fin 4) : Continuous (flavor i) := continuous_circleWeight _

theorem flavor_product (x : Vector) :
    (∏ i, flavor i ^ x i) = circleWeight (balance x) := by
  apply MonoidHom.ext
  intro z
  rw [Fin.prod_univ_four]
  simp [flavor, circleWeight, balance, MonoidHom.pow_apply, zpow_sub, zpow_add]

abbrev NeutralKernel := Kernel (constraint flavor)

theorem flavor_kernel (x : Vector) : x ∈ NeutralKernel ↔ balance x = 0 := by
  change (∏ i, flavor i ^ x i) = 1 ↔ _
  have hzero : circleWeight 0 = 1 := by
    apply MonoidHom.ext
    intro z
    exact zpow_zero z
  rw [flavor_product, ← hzero]
  exact circleWeight_injective.eq_iff

theorem packed_iff (x : Vector) : packed x = 0 ↔ constraint flavor x = 0 := by
  change packed x = 0 ↔ x ∈ NeutralKernel
  rw [flavor_kernel]
  change ((0 : ZMod 1), fun _ : Fin 1 => balance x) = (0, 0) ↔ _
  constructor
  · intro h
    exact congrArg (fun z : ZMod 1 × (Fin 1 → ℤ) => z.2 0) h
  · intro h
    rw [h]
    rfl

/-- The unprojected generator has weight half of the signed difference. -/
def parent (x : Vector) : Multiplicative ℝ →* Circle := frequency ((twice x : ℝ) / 2)

theorem parent_not_periodic :
    parent (particle 0) (Multiplicative.ofAdd (2 * Real.pi)) ≠ 1 := by
  change Circle.exp ((↑(twice (particle 0)) / 2) * (2 * Real.pi)) ≠ 1
  rw [show twice (particle 0) = 1 by decide, Int.cast_one, show (1 : ℝ) / 2 * (2 * Real.pi) =
      Real.pi by ring]
  exact Circle.exp_pi_ne_one

theorem parent_restricted (x : NeutralKernel) (t : ℝ) :
    parent x.val (Multiplicative.ofAdd t) =
      circleWeight (observed NeutralKernel x) (Circle.exp t) := by
  change Circle.exp ((↑(twice x.val) / 2) * t) = (Circle.exp t) ^ observed NeutralKernel x
  rw [normalization NeutralKernel flavor_kernel, Int.cast_mul, Int.cast_ofNat, ← Circle.exp_intCast_mul]
  congr 1
  ring

theorem restricted_period (x : NeutralKernel) :
    parent x.val (Multiplicative.ofAdd (2 * Real.pi)) = 1 := by
  rw [parent_restricted, Circle.exp_two_pi, map_one]

theorem agrees_on_invariants (v : ℓ²(Config mixed, ℂ))
    (hv : v ∈ fixed (character mixed flavor)) (t : ℝ) :
    act (fun c => parent (counts mixed c)) (Multiplicative.ofAdd t) v =
      act (chargeChar mixed flavor (observed NeutralKernel)) (Circle.exp t) v := by
  ext c
  rw [act_apply, act_apply]
  by_cases h : v c = 0
  · simp [h]
  · have hc := (fixed_support _ _ _).mp hv c h
    rw [chargeChar_allowed _ _ _ c hc]
    exact congrArg (fun z : Circle => (z : ℂ) * v c)
      (parent_restricted ⟨counts mixed c, hc⟩ t)

/-- Every positive integer, including 1, in the actual invariant spectrum. -/
theorem mixed_projection (e : Fin 4 → ℕ → ℝ) (h0 : ∀ i j, 0 ≤ e i j)
    (he : ∀ i, Monotone (e i)) :
    OnLattice (fixedSpectrum mixed flavor (observed NeutralKernel) e) 1 := by
  obtain ⟨hp, s, hs, hw⟩ := mixed_certificate NeutralKernel flavor_kernel
  have h := (projectedSpectrum mixed flavor (observed NeutralKernel) e h0 he hp).2.2 s hs
  rw [hw, show chargeUnit {1} = 1 by decide] at h
  exact h

end Example

end

end Occupation
