/-
Adapted from Google DeepMind PaperLib (Apache-2.0), commit
6fbdced1be1cb1154052f19f5ca64052e32dc819.
See vendor/deepmind/LICENSE and vendor/README.md.
Only the path to IsMinimalZeroSumSeq.le_card is retained.
Added a namespace, pruned imports and replaced one deprecated iff by its reverse.
-/
module

public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Pigeonhole

@[expose] public section

namespace Occupation.Davenport
section ZeroSumMonoid

variable {G : Type*} [AddCommMonoid G]

/-- A finite sequence `a : Fin n → G` in an additive commutative monoid is a *zero-sum sequence* if
$\sum_{i=0}^{n-1} a_i = 0$. -/
def IsZeroSumSeq {n : ℕ} (a : Fin n → G) : Prop :=
  ∑ i, a i = 0

/-- Unfolding characterization of `IsZeroSumSeq`: `a : Fin n → G` is a zero-sum sequence if and
only if $\sum_i a_i = 0$. -/
@[simp, grind =]
theorem isZeroSumSeq_iff {n : ℕ} {a : Fin n → G} :
    IsZeroSumSeq a ↔ ∑ i, a i = 0 :=
  Iff.rfl

/-- A finite sequence `a : Fin n → G` in an additive commutative monoid *splits into two disjoint
nonempty zero-sum subsequences* if there exist disjoint nonempty index sets `I₁, I₂ ⊆ Fin n` with
$\sum_{i \in I_1} a_i = 0$ and $\sum_{i \in I_2} a_i = 0$. -/
def SplitsIntoTwoZeroSumSubseqs {n : ℕ} (a : Fin n → G) : Prop :=
  ∃ I₁ I₂ : Finset (Fin n), Disjoint I₁ I₂ ∧
    (I₁.Nonempty ∧ ∑ i ∈ I₁, a i = 0) ∧ (I₂.Nonempty ∧ ∑ i ∈ I₂, a i = 0)

/-- A finite sequence `a : Fin n → G` in an additive commutative monoid is a *minimal zero-sum
sequence* (or *unsplittable zero-sum sequence*) if it has sum $0$ and does not split into two
disjoint nonempty zero-sum subsequences. -/
def IsMinimalZeroSumSeq {n : ℕ} (a : Fin n → G) : Prop :=
  IsZeroSumSeq a ∧ ¬ SplitsIntoTwoZeroSumSubseqs a

end ZeroSumMonoid

section ZeroSumGroup

variable {G : Type*} [AddCommGroup G]

/-- In an additive abelian group, a zero-sum sequence `a : Fin n → G` splits into two disjoint
nonempty zero-sum subsequences if and only if it admits a nonempty proper zero-sum subset
`I ≠ Finset.univ`. -/
theorem IsZeroSumSeq.splitsIntoTwoZeroSumSubseqs_iff_exists_ne_univ {n : ℕ} {a : Fin n → G}
    (hzero : IsZeroSumSeq a) :
    SplitsIntoTwoZeroSumSubseqs a ↔
      ∃ I : Finset (Fin n), I.Nonempty ∧ I ≠ Finset.univ ∧ ∑ i ∈ I, a i = 0 := by
  classical
  refine ⟨?_, ?_⟩
  · rintro ⟨I₁, I₂, hdisj, ⟨hne₁, hsum₁⟩, ⟨⟨j, hj⟩, _⟩⟩
    refine ⟨I₁, hne₁, fun huniv ↦ ?_, hsum₁⟩
    exact Finset.disjoint_right.mp hdisj hj (huniv ▸ Finset.mem_univ j)
  · rintro ⟨I, hne, hne_univ, hsum⟩
    let I₂ : Finset (Fin n) := Finset.univ \ I
    have hdisj : Disjoint I I₂ := disjoint_sdiff_self_right
    have hunion : I ∪ I₂ = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ I)
    have hne₂ : I₂.Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty, ne_eq, Finset.sdiff_eq_empty_iff_subset]
      exact fun hsub ↦ hne_univ (Finset.eq_univ_of_forall fun i ↦ hsub (Finset.mem_univ i))
    have hsum₂ : ∑ i ∈ I₂, a i = 0 := by
      have htot : ∑ i ∈ I, a i + ∑ i ∈ I₂, a i = ∑ i, a i := by
        rw [← Finset.sum_union hdisj, hunion]
      rw [hsum, zero_add, isZeroSumSeq_iff.mp hzero] at htot
      exact htot
    exact ⟨I, I₂, hdisj, ⟨hne, hsum⟩, ⟨hne₂, hsum₂⟩⟩

/-- In an additive abelian group, `a : Fin n → G` is a minimal zero-sum sequence if and only if
`a` has sum $0$ and the only nonempty zero-sum index subset of `Fin n` is `Finset.univ`. -/
theorem isMinimalZeroSumSeq_iff_forall_nonempty_sum_eq_zero {n : ℕ} {a : Fin n → G} :
    IsMinimalZeroSumSeq a ↔
      IsZeroSumSeq a ∧ ∀ I : Finset (Fin n), I.Nonempty → ∑ i ∈ I, a i = 0 → I = Finset.univ := by
  refine ⟨fun ⟨hzero, hns⟩ ↦ ⟨hzero, fun I hne hsum ↦ ?_⟩, fun ⟨hzero, hall⟩ ↦ ⟨hzero, ?_⟩⟩
  · by_contra hne_univ
    exact hns ((hzero.splitsIntoTwoZeroSumSubseqs_iff_exists_ne_univ).mpr ⟨I, hne, hne_univ, hsum⟩)
  · rw [hzero.splitsIntoTwoZeroSumSubseqs_iff_exists_ne_univ]
    rintro ⟨I, hne, hne_univ, hsum⟩
    exact hne_univ (hall I hne hsum)

private lemma exists_zero_sum_interval_of_prefix_eq {ℓ m : ℕ} {a : Fin ℓ → G}
    {j k : Fin (m + 1)} (hjk : j < k) (hm : m < ℓ)
    (hp : ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ ↦ i.1 < j.1), a i =
      ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ ↦ i.1 < k.1), a i) :
    ∃ I : Finset (Fin ℓ), I.Nonempty ∧ I ≠ Finset.univ ∧ ∑ i ∈ I, a i = 0 := by
  let J : Finset (Fin ℓ) := Finset.univ.filter (fun i : Fin ℓ ↦ i.1 < j.1)
  let I : Finset (Fin ℓ) := Finset.univ.filter (fun i : Fin ℓ ↦ j.1 ≤ i.1 ∧ i.1 < k.1)
  have hdisj : Disjoint J I := by
    rw [Finset.disjoint_left]
    intro i hiJ hiI
    simp only [J, I, Finset.mem_filter, Finset.mem_univ, true_and] at hiJ hiI
    omega
  have hunion : J ∪ I = Finset.univ.filter (fun i : Fin ℓ ↦ i.1 < k.1) := by
    ext i
    simp only [J, I, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    have : j.1 < k.1 := hjk
    omega
  have hsum : ∑ i ∈ I, a i = 0 := by
    have htot : ∑ i ∈ J, a i + ∑ i ∈ I, a i =
        ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ ↦ i.1 < k.1), a i := by
      rw [← Finset.sum_union hdisj, hunion]
    have hJeq : ∑ i ∈ J, a i = ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ ↦ i.1 < k.1), a i := hp
    exact add_left_cancel (htot.trans (hJeq.symm.trans (add_zero _).symm))
  have hjk_val : j.1 < k.1 := hjk
  have hk_lt : k.1 < ℓ := by have := k.2; omega
  refine ⟨I, ⟨⟨j.1, by omega⟩, ?_⟩, fun huniv ↦ ?_, hsum⟩
  · simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨le_rfl, hjk_val⟩
  · have hmem : (⟨k.1, hk_lt⟩ : Fin ℓ) ∈ I := huniv ▸ Finset.mem_univ _
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact lt_irrefl k.1 hmem.2

end ZeroSumGroup

section FiniteGroupImplicit

variable {G : Type*} [AddCommGroup G] [Finite G]

/-- Prefix-sum pigeonhole bound: every minimal zero-sum sequence in a finite additive abelian group
`G` has length at most `Nat.card G`. -/
theorem IsMinimalZeroSumSeq.le_card {ℓ : ℕ} {a : Fin ℓ → G} (h : IsMinimalZeroSumSeq a) :
    ℓ ≤ Nat.card G := by
  by_contra! hlt
  cases nonempty_fintype G
  rw [Nat.card_eq_fintype_card] at hlt
  let p : Fin (Fintype.card G + 1) → G :=
    fun k ↦ ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ ↦ i.1 < k.1), a i
  have hcard_lt : Fintype.card G < Fintype.card (Fin (Fintype.card G + 1)) := by simp
  obtain ⟨j, k, hne, hpjk⟩ := Fintype.exists_ne_map_eq_of_card_lt p hcard_lt
  obtain ⟨I, hneI, hne_univ, hsumI⟩ :
      ∃ I : Finset (Fin ℓ), I.Nonempty ∧ I ≠ Finset.univ ∧ ∑ i ∈ I, a i = 0 := by
    rcases lt_trichotomy j k with hjk | rfl | hkj
    · exact exists_zero_sum_interval_of_prefix_eq hjk hlt hpjk
    · exact (hne rfl).elim
    · exact exists_zero_sum_interval_of_prefix_eq hkj hlt hpjk.symm
  exact hne_univ ((isMinimalZeroSumSeq_iff_forall_nonempty_sum_eq_zero.mp h).2 I hneI hsumI)

end FiniteGroupImplicit

end Occupation.Davenport
