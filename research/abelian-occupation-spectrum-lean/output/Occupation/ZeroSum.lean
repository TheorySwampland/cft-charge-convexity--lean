module

public import Occupation.Vendor.Davenport
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Finset.Sort

@[expose] public section

/-!
# Bounds on the length of minimal relations

The finite-group estimate is transferred from DeepMind's Davenport theorem.
For an integer equation, remove terms of the same sign as the current sum.
The resulting nested, nonempty subsums are distinct and stay in [-M,M].
-/

namespace Occupation

open Finset

variable {ι A : Type*} [AddCommGroup A]

def MinimalRelation (a : ι → A) (s : Finset ι) : Prop :=
  ∑ i ∈ s, a i = 0 ∧
  ∀ u ⊆ s, u.Nonempty → ∑ i ∈ u, a i = 0 → u = s

/-- Reindex by positions to use the upstream theorem without changing its assumptions. -/
theorem MinimalRelation.finite_bound [LinearOrder ι] [Fintype A] {a : ι → A} {s : Finset ι}
    (h : MinimalRelation a s) : s.card ≤ Fintype.card A := by
  let e := (s.orderEmbOfFin rfl).toEmbedding
  have he : univ.map e = s := s.map_orderEmbOfFin_univ rfl
  have hm : Davenport.IsMinimalZeroSumSeq (fun i => a (e i)) := by
    rw [Davenport.isMinimalZeroSumSeq_iff_forall_nonempty_sum_eq_zero]
    constructor
    · rw [Davenport.isZeroSumSeq_iff, ← Finset.sum_map, he]
      exact h.1
    · intro u hne hu
      apply Finset.map_injective e
      rw [he]
      apply h.2
      · exact (map_subset_map.mpr (subset_univ _)).trans he.subset
      · exact map_nonempty.mpr hne
      · rwa [Finset.sum_map]
  simpa only [Nat.card_eq_fintype_card] using hm.le_card

private theorem remove_bounded [DecidableEq ι] (a : ι → ℤ) (s : Finset ι)
    (hs : s.Nonempty) {M : ℕ} (ha : ∀ i ∈ s, (a i).natAbs ≤ M)
    (ht : (∑ i ∈ s, a i).natAbs ≤ M) :
    ∃ i ∈ s, (∑ j ∈ s.erase i, a j).natAbs ≤ M := by
  rcases le_total 0 (∑ i ∈ s, a i) with hp | hp
  · obtain ⟨i, hi, hsign⟩ := exists_le_of_sum_le hs (f := fun _ => (0 : ℤ)) (g := a)
      (by simpa using hp)
    have hb := ha i hi
    have he := add_sum_erase s a hi
    exact ⟨i, hi, by omega⟩
  · obtain ⟨i, hi, hsign⟩ := exists_le_of_sum_le hs (f := a) (g := fun _ => (0 : ℤ))
      (by simpa using hp)
    have hb := ha i hi
    have he := add_sum_erase s a hi
    exact ⟨i, hi, by omega⟩

/-- Distinct partial sums, with witnesses in the original set of positions. -/
private theorem distinct_sums {a : ι → ℤ} {s : Finset ι}
    (h : MinimalRelation a s) {M : ℕ} (ha : ∀ i ∈ s, (a i).natAbs ≤ M)
    (t : Finset ι) (ht : t ⊆ s) (hb : (∑ i ∈ t, a i).natAbs ≤ M) :
    ∃ r : Finset ℤ, r.card = t.card ∧ r ⊆ Icc (-(M : ℤ)) (M : ℤ) ∧
      ∀ y ∈ r, ∃ u ⊆ t, u.Nonempty ∧ ∑ i ∈ u, a i = y := by
  classical
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    rcases t.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, by simp⟩
    obtain ⟨i, hi, hi'⟩ := remove_bounded a t hne (fun j hj => ha j (ht hj)) hb
    obtain ⟨r, hcard, hr, hw⟩ := ih (t.erase i) (erase_ssubset hi)
      ((erase_subset _ _).trans ht) hi'
    have hfresh : ∑ j ∈ t, a j ∉ r := by
      intro hy
      obtain ⟨u, hu, ⟨j, hj⟩, hsum⟩ := hw _ hy
      have hut := hu.trans (erase_subset i t)
      have hzero : ∑ k ∈ t \ u, a k = 0 := by
        have := sum_sdiff (f := a) hut
        omega
      have he := h.2 (t \ u) (sdiff_subset.trans ht)
        ⟨i, mem_sdiff.mpr ⟨hi, fun hiu => notMem_erase _ _ (hu hiu)⟩⟩ hzero
      have hj' : j ∈ t \ u := he.symm ▸ ht (hut hj)
      exact (mem_sdiff.mp hj').2 hj
    refine ⟨insert (∑ j ∈ t, a j) r, ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem hfresh, hcard, card_erase_add_one hi]
    · exact insert_subset (mem_Icc.mpr (by omega)) hr
    · intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · exact ⟨t, Subset.rfl, hne, rfl⟩
      obtain ⟨u, hu, hu', hsum⟩ := hw y hy
      exact ⟨u, hu.trans (erase_subset _ _), hu', hsum⟩

/-- A simple effective estimate. No optimality is needed. -/
theorem MinimalRelation.integer_bound {a : ι → ℤ} {s : Finset ι}
    (h : MinimalRelation a s) {M : ℕ} (ha : ∀ i ∈ s, (a i).natAbs ≤ M) :
    s.card ≤ 2 * M + 1 := by
  obtain ⟨r, hcard, hsub, -⟩ := distinct_sums h ha s Subset.rfl (by rw [h.1]; simp)
  have hle := card_le_card hsub
  rw [Int.card_Icc] at hle
  omega

end Occupation
