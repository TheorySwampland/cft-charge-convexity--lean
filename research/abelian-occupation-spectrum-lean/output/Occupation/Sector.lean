module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.WellFoundedSet

@[expose] public section

/-!
# Spectra as sets of attained energies

Empty sectors are empty sets. In particular, no comparison uses the default real
`sInf ∅`. Every assertion involving an infimum on a sublattice includes occupancy.
-/

namespace Occupation

/-- Count all energies realized at a given charge, with no secondary selection. -/
def levels {X : Type*} (Q : X → ℤ) (E : X → ℝ) (q : ℤ) : Set ℝ :=
  E '' {x | Q x = q}

theorem levels_nonempty {X : Type*} (Q : X → ℤ) (E : X → ℝ) (q : ℤ) :
    (levels Q E q).Nonempty ↔ ∃ x, Q x = q :=
  Set.image_nonempty

/-- A single positive unit, populated at every positive multiple, works for every
positive pair. Quantifying over natural numbers with strict lower bounds also
allows the unit to be evaluated by ordinary natural arithmetic. -/
structure OnLattice (S : ℤ → Set ℝ) (k : ℕ) : Prop where
  positive : 0 < k
  occupied : ∀ n : ℕ, 0 < n → (S ↑(n * k)).Nonempty
  superadditive : ∀ m n : ℕ, 0 < m → 0 < n →
    sInf (S ↑(m * k)) + sInf (S ↑(n * k)) ≤ sInf (S ↑((m + n) * k))

/-- In every nonempty sector the infimum is an actual energy. -/
def Attained (S : ℤ → Set ℝ) : Prop :=
  ∀ q, (S q).Nonempty → IsLeast (S q) (sInf (S q))

theorem attained_of_isPWO {S : ℤ → Set ℝ} (h : ∀ q, (S q).IsPWO) : Attained S := by
  intro q hq
  have hw := (h q).isWF
  have hl : IsLeast (S q) (hw.min hq) := ⟨hw.min_mem hq, fun _ hx => hw.min_le hq hx⟩
  rw [hl.csInf_eq]
  exact hl

/-- A reduced problem has a realizable representative at or below every raw
energy. Only the minima have to agree, not the higher levels or multiplicities. -/
structure Reduction (S T : ℤ → Set ℝ) : Prop where
  realize : ∀ q, T q ⊆ S q
  lower : ∀ q, ∀ x ∈ S q, ∃ y ∈ T q, y ≤ x

namespace Reduction

variable {S T : ℤ → Set ℝ} (h : Reduction S T)
include h

theorem nonempty_iff (q : ℤ) : (S q).Nonempty ↔ (T q).Nonempty := by
  refine ⟨?_, fun ht => ht.mono (h.realize q)⟩
  rintro ⟨x, hx⟩
  obtain ⟨y, hy, -⟩ := h.lower q x hx
  exact ⟨y, hy⟩

theorem isLeast {q : ℤ} {z : ℝ} (hz : IsLeast (T q) z) : IsLeast (S q) z := by
  refine ⟨h.realize q hz.1, ?_⟩
  intro x hx
  obtain ⟨y, hy, hle⟩ := h.lower q x hx
  exact (hz.2 hy).trans hle

theorem inf_eq (hT : Attained T) (q : ℤ) : sInf (S q) = sInf (T q) := by
  by_cases hq : (T q).Nonempty
  · exact (h.isLeast (hT _ hq)).csInf_eq
  · have hs := mt (h.nonempty_iff q).mp hq
    rw [Set.not_nonempty_iff_eq_empty.mp hs, Set.not_nonempty_iff_eq_empty.mp hq]

theorem attained (hT : Attained T) : Attained S := by
  intro q hq
  rw [h.inf_eq hT]
  exact h.isLeast (hT _ ((h.nonempty_iff q).mp hq))

theorem onLattice (hT : Attained T) {k : ℕ} (hk : OnLattice T k) : OnLattice S k where
  positive := hk.positive
  occupied n hn := (h.nonempty_iff _).mpr (hk.occupied n hn)
  superadditive m n hm hn := by
    rw [h.inf_eq hT, h.inf_eq hT, h.inf_eq hT]
    exact hk.superadditive m n hm hn

end Reduction

end Occupation
