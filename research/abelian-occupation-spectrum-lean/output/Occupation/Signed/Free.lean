module

public import Occupation.Uniform.Barrier
public import Occupation.Basis

@[expose] public section

/-! # Unconstrained kernels and a necessary LCM for independent spectra -/

namespace Occupation.Signed

open Finset

variable {I : Type*}

def unrestricted (I : Type*) : (I → ℕ) →+ ℤ := 0

def lift (x : I → ℕ) : Kernel (unrestricted I) := ⟨x, rfl⟩

def restricted (Q : (I → ℕ) →+ ℤ) : Kernel (unrestricted I) →+ ℤ :=
  Q.comp (Kernel (unrestricted I)).subtype

theorem splits_restricted (Q : (I → ℕ) →+ ℤ) (k : ℕ) :
    SplitsAt (restricted Q) k ↔ SplitsAt Q k := by
  constructor
  · intro h
    refine ⟨h.1, fun x hd hp => ?_⟩
    obtain ⟨y, z, he, hy⟩ := h.2 (lift x) hd hp
    exact ⟨y.val, z.val, congrArg Subtype.val he, hy⟩
  · intro h
    refine ⟨h.1, fun x hd hp => ?_⟩
    obtain ⟨y, z, he, hy⟩ := h.2 x.val hd hp
    exact ⟨lift y, lift z, Subtype.ext he, hy⟩

variable [Fintype I]

theorem uniform_iff (Q : (I → ℕ) →+ ℤ) (hp : ∃ x, 0 < Q x) (k : ℕ) :
    Uniform.AllModes (unrestricted I) (restricted Q) k ↔ SplitsAt Q k := by
  obtain ⟨x, hx⟩ := hp
  rw [Uniform.all_iff_splits (Q := restricted Q) ⟨lift x, hx⟩, splits_restricted]

variable [DecidableEq I]

omit [Fintype I] in
/-- A positive coordinate axis must split at any universally valid unit. -/
theorem axis_dvd {Q : (I → ℕ) →+ ℤ} {k : ℕ} (h : SplitsAt Q k)
    (i : I) (hi : 0 < Q (particle i)) : (Q (particle i)).toNat ∣ k := by
  have he : Q (k • particle i) = (k : ℤ) * Q (particle i) := by
    rw [map_nsmul, nsmul_eq_mul]
  obtain ⟨y, z, hyz, hy⟩ := h.2 (k • particle i) ⟨_, he⟩
    (by rw [he]; exact mul_pos (Int.natCast_pos.mpr h.1) hi)
  have hu : y = y i • particle i := by
    funext j
    by_cases hj : j = i
    · simp [particle, hj]
    · have hs := congrFun hyz j
      simp [particle, hj] at hs ⊢
      exact hs.1
  have eqn := congrArg Q hu
  rw [hy, map_nsmul, nsmul_eq_mul, mul_comm] at eqn
  apply Int.natCast_dvd_natCast.mp
  rw [Int.toNat_of_nonneg hi.le]
  exact ⟨_, eqn⟩

/-- For the free occupation monoid the positive-coordinate LCM is mandatory.
A generating set with redundant labels need not give a necessary LCM. -/
theorem lcm_dvd {Q : (I → ℕ) →+ ℤ} {k : ℕ} (h : SplitsAt Q k) :
    (weights Q (particles I)).lcm id ∣ k := by
  apply Finset.lcm_dvd
  intro w hw
  obtain ⟨hn, hmem⟩ := mem_erase.mp hw
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hmem
  obtain ⟨i, _, rfl⟩ := mem_image.mp hx
  exact axis_dvd h i (by omega)

end Occupation.Signed
