/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
/-
From PaperLib at 6fbdced1be1cb1154052f19f5ca64052e32dc819.
Univariate extract, local namespace and import. See interval/README.md
for exact ranges and vendor/deepmind/LICENSE for Apache-2.0.
-/
module

public import Occupation.Mode

public section

namespace Occupation.Interval

section DiscreteConvexMonoid

variable {M : Type*} [AddCommMonoid M] [PartialOrder M]

/-- A sequence `g : ℕ → M` into a partially ordered additive commutative monoid is *discretely
convex* if `g (k + 1) + g (k + 1) ≤ g (k + 2) + g k` for all `k : ℕ`. -/
@[expose]
def IsDiscreteConvex (g : ℕ → M) : Prop :=
  ∀ k : ℕ, g (k + 1) + g (k + 1) ≤ g (k + 2) + g k

/-- Definitional equality for `IsDiscreteConvex`. -/
lemma isDiscreteConvex_def (g : ℕ → M) :
    IsDiscreteConvex g = (∀ k : ℕ, g (k + 1) + g (k + 1) ≤ g (k + 2) + g k) := rfl

end DiscreteConvexMonoid

private lemma add_le_add_iff_sub_le {G : Type*} [AddCommGroup G] [PartialOrder G]
    [IsOrderedAddMonoid G] (a b c d : G) : b + c ≤ d + a ↔ b - a ≤ d - c := by
  rw [sub_le_iff_le_add, sub_add_eq_add_sub, le_sub_iff_add_le, add_comm d a]

section DiscreteConvexGroupUnivariate

variable {G : Type*} [AddCommGroup G] [PartialOrder G] [IsOrderedAddMonoid G]

/-- In a partially ordered abelian group, `g : ℕ → G` is discretely convex if and only if its
forward difference `fun k : ℕ ↦ g (k + 1) - g k` is monotone. -/
theorem isDiscreteConvex_iff_monotone_sub {g : ℕ → G} :
    IsDiscreteConvex g ↔ Monotone (fun k : ℕ ↦ g (k + 1) - g k) :=
  ⟨fun h ↦ monotone_nat_of_le_succ fun k ↦
      (add_le_add_iff_sub_le (g k) (g (k + 1)) (g (k + 1)) (g (k + 2))).mp (h k),
    fun hm k ↦
      (add_le_add_iff_sub_le (g k) (g (k + 1)) (g (k + 1)) (g (k + 2))).mpr
        (hm (Nat.le_succ k))⟩

/-- Two-point Robin-Hood transfer inequality for a discretely convex sequence in an ordered
abelian group: `g (a + 1) + g (b - 1) ≤ g a + g b` whenever `a < b`. -/
theorem IsDiscreteConvex.add_le_add_of_lt {g : ℕ → G} (hg : IsDiscreteConvex g)
    {a b : ℕ} (hab : a < b) : g (a + 1) + g (b - 1) ≤ g a + g b := by
  rw [add_comm (g a) (g b), add_le_add_iff_sub_le]
  simpa only [Nat.sub_add_cancel (by omega : 1 ≤ b)] using
    isDiscreteConvex_iff_monotone_sub.mp hg (Nat.le_sub_one_of_lt hab)

end DiscreteConvexGroupUnivariate

end Occupation.Interval
