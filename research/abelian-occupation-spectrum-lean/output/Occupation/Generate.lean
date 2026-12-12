module

public import Occupation.Basis
public import Occupation.ZeroSum
public import Occupation.Constraint
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.List.OfFn

@[expose] public section

/-!
# Computing generators from a finite group and integer rows

At each step we impose one more equation on a finite generating family.
We enumerate bounded sums in the *original monoid*. Thus two equal sums are
merged but two distinct labels with equal scalar charge remain distinct.
-/

namespace Occupation

open Finset

namespace Algorithm

variable {Γ A : Type*} [AddCommMonoid Γ] [DecidableEq Γ] [AddCommGroup A]

/-- All sums of at most `n` generators, including the empty sum. -/
def sums (s : Finset Γ) : ℕ → Finset Γ
  | 0 => {0}
  | n + 1 => sums s n ∪ ((sums s n) ×ˢ s).image fun p => p.1 + p.2

lemma zero_mem_sums (s : Finset Γ) (n : ℕ) : 0 ∈ sums s n := by
  induction n with
  | zero => simp [sums]
  | succ n ih => exact mem_union_left _ ih

lemma sum_mem_sums {ι : Type*} (s : Finset Γ) (a : ι → Γ) (ha : ∀ i, a i ∈ s)
    (t : Finset ι) (n : ℕ) (hn : t.card ≤ n) : ∑ i ∈ t, a i ∈ sums s n := by
  classical
  induction t using Finset.induction_on generalizing n with
  | empty => simpa using zero_mem_sums s n
  | @insert i t hi ih =>
    rw [card_insert_of_notMem hi] at hn
    cases n with
    | zero => omega
    | succ n =>
      rw [sum_insert hi, add_comm (a i), sums]
      exact mem_union_right _ (mem_image.mpr ⟨(∑ j ∈ t, a j, a i),
        mem_product.mpr ⟨ih n (by omega), ha i⟩, rfl⟩)

lemma sums_subset (s : Finset Γ) (n : ℕ) : (sums s n : Set Γ) ⊆ AddSubmonoid.closure (s : Set Γ) := by
  induction n with
  | zero =>
    intro x hx
    have : x = 0 := mem_singleton.mp hx
    exact this.symm ▸ AddSubmonoid.zero_mem _
  | succ n ih =>
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · exact ih hx
    obtain ⟨⟨y, z⟩, hyz, rfl⟩ := mem_image.mp hx
    exact AddSubmonoid.add_mem _ (ih (mem_product.mp hyz).1)
      (AddSubmonoid.subset_closure (mem_product.mp hyz).2)

/-- Numerical bound required for the current equation on the current generators. -/
def LengthBound (s : Finset Γ) (φ : Γ →+ A) (B : ℕ) : Prop :=
  ∀ (n : ℕ) (a : Fin n → Γ), (∀ i, a i ∈ s) → ∀ t : Finset (Fin n),
    MinimalRelation (fun i => φ (a i)) t → t.card ≤ B

variable [DecidableEq A]

def impose (s : Finset Γ) (φ : Γ →+ A) (B : ℕ) : Finset Γ :=
  (sums s B).filter fun x => φ x = 0

/-- Split an arbitrary zero-sum decomposition until all pieces respect the bound. -/
lemma sum_mem_impose {s : Finset Γ} {φ : Γ →+ A} {B : ℕ} (hb : LengthBound s φ B)
    {n : ℕ} (a : Fin n → Γ) (ha : ∀ i, a i ∈ s) (t : Finset (Fin n))
    (ht : ∑ i ∈ t, φ (a i) = 0) :
    ∑ i ∈ t, a i ∈ AddSubmonoid.closure (impose s φ B : Set Γ) := by
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    by_cases h : ∃ u ⊆ t, u.Nonempty ∧ ∑ i ∈ u, φ (a i) = 0 ∧ u ≠ t
    · obtain ⟨u, hu, hne, hz, hut⟩ := h
      have hc : ∑ i ∈ t \ u, φ (a i) = 0 := by
        have he := sum_sdiff (f := fun i => φ (a i)) hu
        rwa [hz, add_zero, ht] at he
      rw [← sum_sdiff hu]
      exact AddSubmonoid.add_mem _ (ih _ (sdiff_ssubset hu hne) hc)
        (ih u (Finset.ssubset_iff_subset_ne.mpr ⟨hu, hut⟩) hz)
    · have hmin : MinimalRelation (fun i => φ (a i)) t :=
        ⟨ht, fun u hu hne hz => Classical.byContradiction fun hut => h ⟨u, hu, hne, hz, hut⟩⟩
      apply AddSubmonoid.subset_closure
      exact mem_filter.mpr ⟨sum_mem_sums s a ha t B (hb _ _ ha t hmin), by rwa [map_sum]⟩

theorem mem_closure_impose {s : Finset Γ} {φ : Γ →+ A} {B : ℕ}
    (hb : LengthBound s φ B) (x : Γ) :
    x ∈ AddSubmonoid.closure (impose s φ B : Set Γ) ↔
      x ∈ AddSubmonoid.closure (s : Set Γ) ∧ φ x = 0 := by
  constructor
  · intro hx
    induction hx using AddSubmonoid.closure_induction with
    | mem y hy =>
      have h := mem_filter.mp hy
      exact ⟨sums_subset s B h.1, h.2⟩
    | zero => exact ⟨AddSubmonoid.zero_mem _, map_zero _⟩
    | add y z _ _ hy hz => exact ⟨AddSubmonoid.add_mem _ hy.1 hz.1,
        by rw [map_add, hy.2, hz.2, zero_add]⟩
  · rintro ⟨hx, hz⟩
    obtain ⟨n, a, ha, rfl⟩ := sum_of_mem_closure hx
    exact sum_mem_impose hb a ha univ (by rwa [← map_sum])

omit [DecidableEq Γ] [DecidableEq A] in
/-- A finite group can be treated in one step, with no decomposition into cyclic groups. -/
theorem bound_finite [Fintype A] (s : Finset Γ) (φ : Γ →+ A) :
    LengthBound s φ (Fintype.card A) :=
  fun _ _ _ _ h => h.finite_bound

def rowBound (s : Finset Γ) (φ : Γ →+ ℤ) : ℕ :=
  2 * s.sup (fun x => (φ x).natAbs) + 1

omit [DecidableEq Γ] in
theorem bound_integer (s : Finset Γ) (φ : Γ →+ ℤ) :
    LengthBound s φ (rowBound s φ) :=
  fun _ _ ha _ h => h.integer_bound fun i _ => le_sup (f := fun x => (φ x).natAbs) (ha i)

/-- Successively intersect with kernels of scalar integer rows. -/
def imposeRows (s : Finset Γ) : List (Γ →+ ℤ) → Finset Γ
  | [] => s
  | φ :: r => imposeRows (impose s φ (rowBound s φ)) r

theorem mem_closure_rows (s : Finset Γ) (r : List (Γ →+ ℤ)) (x : Γ) :
    x ∈ AddSubmonoid.closure (imposeRows s r : Set Γ) ↔
      x ∈ AddSubmonoid.closure (s : Set Γ) ∧ ∀ φ ∈ r, φ x = 0 := by
  induction r generalizing s with
  | nil => simp [imposeRows]
  | cons φ r ih =>
    rw [imposeRows, ih, mem_closure_impose (bound_integer s φ)]
    simp [and_assoc]

end Algorithm

end Occupation
