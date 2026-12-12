module

public import Occupation.Interval.Spectrum
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Strong factors alone need not have any step of discrete convexity -/

namespace Occupation.Interval.Limit

noncomputable section

def cost (n : ℕ) : ℝ := if n = 0 then 0 else 2 * (n : ℝ) - 1 - (n : ℝ)⁻¹

def factor (x : ℤ) : ℝ := cost x.natAbs

theorem cost_bound {n : ℕ} (hn : 0 < n) :
    2 * (n : ℝ) - 2 ≤ cost n ∧ cost n ≤ 2 * (n : ℝ) - 1 := by
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [cost, ite_eq_right hn.ne']
  have := inv_le_one_of_one_le₀ h
  have := inv_pos.mpr (show (0 : ℝ) < n by exact_mod_cast hn)
  constructor <;> linarith

theorem strong : StrongFactor factor where
  nonneg x := by
    by_cases h : x.natAbs = 0
    · simp [factor, cost, h]
    have hpos := Nat.pos_of_ne_zero h
    have h1 : (1 : ℝ) ≤ x.natAbs := by exact_mod_cast hpos
    exact le_trans (by linarith) (cost_bound hpos).1
  at_zero := by simp [factor, cost]
  even x := by simp [factor]
  superadditive u v := by
    simp only [factor, Int.natAbs_natCast]
    by_cases hu : u = 0
    · simp [cost, hu]
    by_cases hv : v = 0
    · simp [cost, hv]
    have hl := (cost_bound (show 0 < u+v by omega)).1
    rw [Nat.cast_add] at hl
    linarith [(cost_bound (Nat.pos_of_ne_zero hu)).2, (cost_bound (Nat.pos_of_ne_zero hv)).2]

def single := convolution (fun _ : Unit => 1) (fun _ => factor)

theorem sector (q : ℤ) : single q = {factor q} := by
  ext v
  rw [single, mem_convolution, Set.mem_singleton_iff]
  simp only [Fintype.sum_unique, one_mul]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [hx]
  · exact fun hv => ⟨fun _ => q, rfl, hv.symm⟩

theorem concave {k : ℕ} (hk : 0 < k) :
    cost k + cost (3*k) < cost (2*k) + cost (2*k) := by
  have hi := inv_pos.mpr (show (0 : ℝ) < k by exact_mod_cast hk)
  simp only [cost, ite_eq_right hk.ne', ite_eq_right (show 3*k ≠ 0 by omega),
    ite_eq_right (show 2*k ≠ 0 by omega), Nat.cast_mul, Nat.cast_ofNat, mul_inv_rev]
  linarith

/-- The exact weighted convolution theorem still applies, but no positive
step even makes the midpoint inequality hold at k, 2k, 3k. -/
theorem no_step : OnLattice single 1 ∧ ∀ k, ¬ OnResidues single k := by
  constructor
  · have h := weightedConvolution (fun _ : Unit => 1) (fun _ => factor)
      ⟨(), by decide⟩ (fun _ => strong)
    rw [show productUnit (fun _ : Unit => 1) = 1 by decide] at h
    exact h
  intro k h
  have hq : (single ↑k).Nonempty := by rw [sector]; exact Set.singleton_nonempty _
  have hh := h.compare _ hq 1 1
  rw [one_mul, ← Nat.cast_add, ← Nat.cast_add,
    show k+k = 2*k by omega, show k+(1+1)*k = 3*k by omega] at hh
  simp only [sector, csInf_singleton, factor, Int.natAbs_natCast] at hh
  exact (concave h.lattice.positive).not_ge hh

end

end Occupation.Interval.Limit
