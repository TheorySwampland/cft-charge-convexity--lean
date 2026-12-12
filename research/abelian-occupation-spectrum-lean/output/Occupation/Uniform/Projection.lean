module

public import Occupation.Uniform.Least
public import Occupation.Normalization

@[expose] public section

/-! # Computing the uniform optimum for a character projection from an explicit presentation -/

namespace Occupation.Projection

variable {I K T : Type*} [Fintype I] [Group K] [AddCommGroup T] {d : ℕ}
  (κ : I → K →* Circle) (χ : (I → ℕ) →+ T × (Fin d → ℤ))
  (hχ : ∀ x, χ x = 0 ↔ constraint κ x = 0)
  (Q : Kernel (constraint κ) →+ ℤ) (R : Kernel χ →+ ℤ)
  (hQ : ∀ x (h : χ x = 0), R ⟨x, h⟩ = Q ⟨x, (hχ x).mp h⟩)

include hQ

/-- Only the character test and the restricted charge must be represented by
computable data. No equality test on the full character group is used. -/
theorem fixedSpectrum_presented (σ : I → Statistic) (e : I → ℕ → ℝ) :
    fixedSpectrum σ κ Q e = spectrum σ χ R e := by
  rw [fixedSpectrum_eq]
  funext q
  ext v
  rw [mem_spectrum, mem_spectrum]
  constructor
  · rintro ⟨c, hc, hq, hv⟩
    exact ⟨c, (hχ _).mpr hc, (hQ _ _).trans hq, hv⟩
  · rintro ⟨c, hc, hq, hv⟩
    exact ⟨c, (hχ _).mp hc, (hQ _ hc).symm.trans hq, hv⟩

variable [DecidableEq I] [Fintype T] [DecidableEq T]

/-- One least unit for the joint point spectra with fixed characters and
restricted charge, with statistics and energies varying. -/
theorem optimalPresented (hp : ∃ x, 0 < R x) :
    IsLeast {k | ∀ (σ : I → Statistic) (e : I → ℕ → ℝ),
      (∀ i j, 0 ≤ e i j) → (∀ i, Monotone (e i)) → OnLattice (fixedSpectrum σ κ Q e) k}
      (Algorithm.optimalUnit χ R) := by
  simp only [fixedSpectrum_presented κ χ hχ Q R hQ]
  exact (Algorithm.optimalUnit_spec χ R hp).1

end Occupation.Projection

namespace Occupation.Example

open Finset

/-- Adding a redundant generator of charge four increases the simple LCM
bound in the parity example. It cannot increase the uniform optimum. -/
def redundant : Finset (Kernel parity) :=
  insert ⟨![4], by change parity ![4] = 0; decide⟩ (Algorithm.generators parity)

theorem redundant_generates : Generates redundant := by
  apply top_unique
  rw [← show AddSubmonoid.closure (Algorithm.generators parity : Set (Kernel parity)) = ⊤
    from Algorithm.generates parity]
  exact AddSubmonoid.closure_mono fun _ hx => mem_insert_of_mem hx

theorem redundant_optimum :
    Uniform.leastUnit parity evenCharge redundant = Algorithm.optimalUnit parity evenCharge :=
  Uniform.leastUnit_eq _ _ redundant_generates (Algorithm.generates parity) parity_occupied

end Occupation.Example
