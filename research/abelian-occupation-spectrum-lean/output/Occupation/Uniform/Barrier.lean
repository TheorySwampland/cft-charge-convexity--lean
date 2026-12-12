module

public import Occupation.Uniform.Split
public import Occupation.Sharp.Tower

@[expose] public section

/-!
# Positive fermionic modes detect every failure to split

For an admissible x, fill its box with cost-one modes and put a penalty
larger than the price of the entire box at the next mode of each species.
This yields a strictly positive divergent spectrum even if some xᵢ vanish.
-/

namespace Occupation.Uniform

open Finset

variable {I A : Type*} [Fintype I] [AddCommGroup A]

def size (x : I → ℕ) := ∑ i, x i

def barrier (x : I → ℕ) : Sharp.Tower I where
  weight _ := 1
  base := 1
  cap := x
  penalty _ := size x + 1
  limit := x
  weight_pos _ := Nat.zero_lt_one
  base_pos := Nat.zero_lt_one

theorem ground_bill (T : Sharp.Tower I) (y : I → ℕ) :
    groundEnergy (fun _ => .fermion) T.energy y =
      (↑(∑ i, T.prefixCost i (y i)) : ℝ) := by
  simp only [groundEnergy, Statistic.ground, Sharp.Tower.energy, Sharp.Tower.prefixCost, Nat.cast_sum]

theorem barrier_exact (x : I → ℕ) :
    groundEnergy (fun _ => .fermion) (barrier x).energy x = ↑(size x) := by
  rw [ground_bill]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [(barrier x).prefix_exact i (x i) le_rfl]
  simp [barrier]

theorem barrier_gap (x y : I → ℕ) (hy : ¬ y ≤ x) :
    (↑(size x + 1) : ℝ) ≤ groundEnergy (fun _ => .fermion) (barrier x).energy y := by
  obtain ⟨i, hi⟩ : ∃ i, x i < y i := by
    by_contra! h
    exact hy h
  rw [ground_bill]
  apply Nat.cast_le.mpr
  refine le_trans ?_ (single_le_sum (f := fun j => (barrier x).prefixCost j (y j))
    (fun _ _ => Nat.zero_le _) (mem_univ i))
  refine le_trans ?_ ((barrier x).prefix_lower i (y i))
  exact (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt hi)).trans (Nat.le_add_left _ _)

variable {χ : (I → ℕ) →+ A} {Q : Kernel χ →+ ℤ} {k : ℕ}

/-- A single barrier test detects a nonsplitting label. -/
theorem split_of_barrier (x : Kernel χ) (hd : (k : ℤ) ∣ Q x) (hp : 0 < Q x)
    (h : OnLattice (spectrum (fun _ => .fermion) χ Q (barrier x.val).energy) k) :
    ∃ y z, y + z = x ∧ Q y = ↑k := by
  have hk := h.positive
  obtain ⟨a, ha⟩ := hd
  have hpos : 0 < a := by
    by_contra! hle
    exact hp.not_ge (ha.le.trans (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg k) hle))
  let n := a.toNat
  have hn : 0 < n := by unfold n; omega
  have hx : Q x = ↑(n*k) := by
    rw [ha, Nat.cast_mul, show (n : ℤ) = a from Int.toNat_of_nonneg hpos.le, mul_comm]
  by_cases he : n = 1
  · exact ⟨x, 0, add_zero _, by simpa [he] using hx⟩
  by_contra hbad
  let T := barrier x.val
  let σ := fun _ : I => Statistic.fermion
  let S := spectrum σ χ Q T.energy
  have hL : OnLattice S k := h
  have h0 := fun i j => (T.positive i j).le
  have hmin : Attained S := spectrum_attained σ χ Q T.energy h0 T.monotone
  have low : (↑(size x.val + 1) : ℝ) ≤ sInf (S ↑k) := by
    apply le_csInf (by simpa only [one_mul] using hL.occupied 1 Nat.zero_lt_one)
    intro v hv
    obtain ⟨_, ⟨y, hy, rfl⟩, hle⟩ := (spectrum_reduction σ χ Q T.energy T.monotone).lower _ v hv
    refine (barrier_gap x.val y.val ?_).trans hle
    intro hs
    obtain ⟨z, hz⟩ := complement (x := x) (y := y) hs
    exact hbad ⟨y, z, hz, hy⟩
  have high : sInf (S ↑(n*k)) ≤ (size x.val : ℝ) := by
    apply (hmin _ (hL.occupied n hn)).2
    exact (spectrum_reduction σ χ Q T.energy T.monotone).realize _
      ⟨x, hx, barrier_exact x.val⟩
  have rest : 0 ≤ sInf (S ↑((n-1)*k)) := by
    apply le_csInf (hL.occupied _ (by omega))
    rintro _ ⟨c, _, rfl⟩
    exact (groundEnergy_nonneg σ T.energy h0 (counts σ c.val)).trans
      (groundEnergy_le σ T.energy T.monotone c.val)
  have hi := hL.superadditive 1 (n-1) Nat.zero_lt_one (by omega)
  rw [one_mul, show 1 + (n-1) = n by omega] at hi
  have hle := low.trans ((le_add_of_nonneg_right rest).trans (hi.trans high))
  exact (Nat.not_succ_le_self _ (Nat.cast_le.mp hle))

/-- A unit valid for all fermionic tests forces an admissible subvector
of charge k in every admissible label of positive k-divisible charge. -/
theorem Fermions.splits (h : Fermions χ Q k) : SplitsAt Q k := by
  have works (x : I → ℕ) :=
    h (barrier x).energy (barrier x).positive (barrier x).monotone (barrier x).diverges
  exact ⟨(works 0).positive, fun x hd hp => split_of_barrier x hd hp (works x.val)⟩

theorem all_iff_fermions (hp : ∃ x, 0 < Q x) :
    AllModes χ Q k ↔ Fermions χ Q k :=
  ⟨AllModes.fermions, fun h => all_of_splits hp h.splits⟩

theorem all_iff_splits (hp : ∃ x, 0 < Q x) :
    AllModes χ Q k ↔ SplitsAt Q k :=
  ⟨fun h => h.fermions.splits, all_of_splits hp⟩

end Occupation.Uniform
