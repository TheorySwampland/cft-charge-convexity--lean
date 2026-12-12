module

public import Occupation.Absolute
public import Occupation.Capacity
public import Occupation.Projection

@[expose] public section

/-! # Applying the second unit to the invariant space and the four-tower example -/

namespace Occupation

theorem Projection.projectedAbsolute {I K : Type*} [Fintype I] [Group K]
    (σ : I → Statistic) (κ : I → K →* Circle) (Q : Kernel (Projection.constraint κ) →+ ℤ)
    (e : I → ℕ → ℝ) (h0 : ∀ i j, 0 ≤ e i j) (he : ∀ i, Monotone (e i))
    (hp : ∃ x, 0 < Q x) {s : Finset (Kernel (Projection.constraint κ))} (hs : Generates s) :
    OnLattice (Projection.fixedSpectrum σ κ Q e) (absoluteUnit (magnitudes Q s)) := by
  rw [Projection.fixedSpectrum_eq]
  exact spectrum_absolute σ _ Q e h0 he hp hs

namespace Capacity.Four

/-- 60 fails, but already 120 works for this example at every positive pair. -/
theorem first_lcm_multiple :
    ¬ OnLattice (model charge cap) 60 ∧ OnLattice (model charge cap) 120 := by
  refine ⟨lcm_fails.2.2.1, ?_⟩
  have h := Free.reduced (fun _ => .fermion) (tower charge cap) (coefficient charge)
    ⟨0, by decide⟩ (fun i j => (tower_positive positive cap i j).le) (tower_mono charge cap)
  rw [show reducedUnit (coefficient charge) = 120 by decide] at h
  exact h

end Capacity.Four

end Occupation
