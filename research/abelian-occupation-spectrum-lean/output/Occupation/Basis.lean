module

public import Occupation.Label
public import Mathlib.Algebra.Group.Action.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

@[expose] public section

/-! # The generator family of a finite product of copies of ℕ -/

namespace Occupation

open Finset

variable {I : Type*} [DecidableEq I]

def particle (i : I) : I → ℕ := fun j => if j = i then 1 else 0

variable [Fintype I]

def particles (I : Type*) [DecidableEq I] [Fintype I] : Finset (I → ℕ) :=
  univ.image particle

theorem sum_particle (x : I → ℕ) : ∑ i, x i • particle i = x := by
  funext j
  simp [Finset.sum_apply, particle, mul_ite]

theorem generates_particles : Generates (particles I) := by
  apply top_unique
  intro x _
  rw [← sum_particle x]
  exact AddSubmonoid.sum_mem _ fun i _ => AddSubmonoid.nsmul_mem _
    (AddSubmonoid.subset_closure (mem_image_of_mem _ (mem_univ i))) _

end Occupation
