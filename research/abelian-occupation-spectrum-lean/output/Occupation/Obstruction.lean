module

public import Occupation.Convolution
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
# What the hypotheses rule out

This is an abstract counterexample about sequences. No underlying local field
theory is asserted. The final example concerns only the combinatorial splitting.
-/

namespace Occupation.Obstruction

/-- Quadratic at even charges, with a different branch at odd charges. -/
def price (x : ℤ) : ℤ := if x % 2 = 0 then x ^ 2 else |x| + 1

noncomputable def factor (x : ℤ) : ℝ := (price x : ℝ)

theorem price_bound (x : ℤ) :
    0 ≤ price x ∧ x ≤ price x ∧
      (x % 2 = 0 → 2 * x ≤ price x) ∧ (x % 2 ≠ 0 → x + 1 ≤ price x) := by
  unfold price
  split
  · rename_i he
    have hb : 2 * x ≤ x ^ 2 := by
      rcases (show x ≤ 0 ∨ 2 ≤ x by omega) with hx | hx
      · exact (show 2 * x ≤ 0 by omega).trans (sq_nonneg _)
      · nlinarith
    have := sq_nonneg x
    omega
  · have := le_abs_self x
    have := abs_nonneg x
    omega

theorem factor_properties :
    factor 0 = 0 ∧ (∀ x, factor (-x) = factor x) ∧
    (∀ x, 0 ≤ factor x) ∧ (∀ x, x ≠ 0 → 0 < factor x) := by
  refine ⟨by simp [factor, price], ?_, ?_, ?_⟩
  · intro x
    simp [factor, price]
  · intro x
    unfold factor
    exact_mod_cast (price_bound x).1
  · intro x hx
    have h : 0 < price x := by
      unfold price
      split
      · exact sq_pos_of_ne_zero hx
      · exact add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
    unfold factor
    exact_mod_cast h

theorem factor_even (n : ℕ) : factor ↑(n * 2) = ((n : ℝ) * 2) ^ 2 := by
  simp [factor, price]

theorem singleton_min (q : ℤ) : sInf (levels id factor q) = factor q := by
  simp [levels]

theorem factor_works : OnLattice (levels id factor) 2 := by
  refine ⟨by decide, fun n _ => (levels_nonempty _ _ _).mpr ⟨_, rfl⟩, ?_⟩
  intro m n _ _
  simp only [singleton_min, factor_even, Nat.cast_add]
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (Nat.cast_nonneg (α := ℝ) n)]

def value (q : ℤ) : ℤ := if q % 2 = 0 then q + 2 else q + 1

lemma pair_lower (x y : ℤ) (h : 0 < x + y) : value (x + y) ≤ price x + price y := by
  have hx := price_bound x
  have hy := price_bound y
  unfold value
  split <;> omega

lemma pair_equal (q : ℤ) (hq : 0 < q) : ∃ x y, x + y = q ∧ price x + price y = value q := by
  by_cases he : q % 2 = 0
  · refine ⟨1, q - 1, by omega, ?_⟩
    have ho : (q - 1) % 2 ≠ 0 := by omega
    simp [price, value, he, ho, abs_of_nonneg (show 0 ≤ q - 1 by omega)]
    omega
  · refine ⟨0, q, by omega, ?_⟩
    simp [price, value, he, abs_of_pos hq]

noncomputable def combined :=
  convolution (fun _ : Fin 2 => 1) (fun _ => factor)

theorem combined_isLeast (q : ℤ) (hq : 0 < q) :
    IsLeast (combined q) (value q : ℝ) := by
  constructor
  · obtain ⟨x, y, hxy, he⟩ := pair_equal q hq
    apply (mem_convolution _ _ _ _).mpr
    refine ⟨![x, y], ?_, ?_⟩
    · simpa [Fin.sum_univ_two] using hxy
    · simpa [Fin.sum_univ_two, factor, Int.cast_add] using congrArg (Int.cast (R := ℝ)) he
  · intro v hv
    obtain ⟨x, hx, rfl⟩ := (mem_convolution _ _ _ _).mp hv
    simp only [Fin.sum_univ_two, one_mul] at hx
    rw [← hx] at hq ⊢
    rw [Fin.sum_univ_two]
    change (value _ : ℝ) ≤ (price _ : ℝ) + (price _ : ℝ)
    exact_mod_cast pair_lower (x 0) (x 1) hq

lemma even_min {n : ℕ} (hn : 0 < n) :
    sInf (combined ↑(2 * n)) = 2 * (n : ℝ) + 2 := by
  have hq : 0 < (↑(2 * n) : ℤ) := by omega
  have he : (↑(2 * n) : ℤ) % 2 = 0 := by omega
  rw [(combined_isLeast _ hq).csInf_eq, value, ite_eq_left he]
  push_cast
  rfl

/-- Both identical factors have unit two. Their convolution has no valid unit,
even though every positive charge has an achieved minimum. -/
theorem weak_not_closed :
    OnLattice (levels id factor) 2 ∧
    (∀ q : ℤ, 0 < q → IsLeast (combined q) (value q : ℝ)) ∧
    ∀ k : ℕ, ¬ OnLattice combined k := by
  refine ⟨factor_works, combined_isLeast, ?_⟩
  intro k hk
  have hp := hk.positive
  have he := hk.superadditive 2 2 (by decide) (by decide)
  rw [show (2 + 2) * k = 2 * (2 * k) by omega, even_min hp, even_min (show 0 < 2 * k by omega)] at he
  push_cast at he
  linarith

/-- A counterexample to the proposed LCM-only *suballocation* shortcut.
This says nothing by itself about which allocations minimize a given cost. -/
theorem arithmetic_limit :
    ({2, 12, 15, 20} : Finset ℕ).lcm id = 60 ∧
    (2 * 1 + 12 * 4 + 15 * 2 + 20 * 2 : ℕ) = 2 * 60 ∧
    ¬ ∃ x y z w : ℕ, x ≤ 1 ∧ y ≤ 4 ∧ z ≤ 2 ∧ w ≤ 2 ∧
      2 * x + 12 * y + 15 * z + 20 * w = 60 := by
  refine ⟨by decide, by decide, ?_⟩
  rintro ⟨x, y, z, w, hx, hy, hz, hw, he⟩
  interval_cases x <;> interval_cases z <;> omega

end Occupation.Obstruction
