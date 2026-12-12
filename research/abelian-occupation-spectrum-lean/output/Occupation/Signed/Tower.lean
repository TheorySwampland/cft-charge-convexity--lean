module

public import Occupation.Signed.Free
public import Occupation.Signed.Box

@[expose] public section

/-! # One asymmetric collection of positive divergent fermion energies -/

namespace Occupation.Signed.Family

open Finset

variable {t : ℕ} (F : Family t)

def budget := Uniform.size (F.box (t-1)) + 1

def tower : Sharp.Tower (Species t) where
  weight _ := 1
  base := 1
  cap := F.cap
  penalty i := if i = special t then F.budget else F.budget * (t * F.d 0)
  limit := F.box (t-1)
  weight_pos _ := Nat.zero_lt_one
  base_pos := Nat.zero_lt_one

noncomputable def raw : ℤ → Set ℝ :=
  spectrum (fun _ => .fermion) (unrestricted (Species t)) (restricted F.charge) F.tower.energy

def price (x : Species t → ℕ) := ∑ i, F.tower.prefixCost i (x i)

theorem reduction : Reduction F.raw (levels F.charge (fun x => (F.price x : ℝ))) := by
  have hr := spectrum_reduction (fun _ => .fermion) (unrestricted (Species t))
    (restricted F.charge) F.tower.energy F.tower.monotone
  constructor
  · rintro q _ ⟨x, hx, rfl⟩
    exact hr.realize q ⟨lift x, hx, Uniform.ground_bill F.tower x⟩
  · intro q v hv
    obtain ⟨_, ⟨y, hy, rfl⟩, hle⟩ := hr.lower q v hv
    exact ⟨_, ⟨y.val, hy, rfl⟩, (Uniform.ground_bill F.tower y.val).symm.le.trans hle⟩

theorem occupied (q : ℤ) : (F.raw q).Nonempty := by
  let n := q.natAbs
  let m := (↑(n * F.weight 0) - q).toNat
  have hq : q ≤ (↑(n * F.weight 0) : ℤ) :=
    le_trans (show q ≤ (n : ℤ) by unfold n; omega)
      (Int.ofNat_le.mpr (Nat.le_mul_of_pos_right _ (F.weight_pos _)))
  apply (F.reduction.nonempty_iff q).mpr
  refine (levels_nonempty _ _ q).mpr ⟨n • particle (some 0) + m • particle none, ?_⟩
  rw [map_add, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul, F.positive, F.negative,
    mul_neg_one, ← Nat.cast_mul, show (m : ℤ) = ↑(n * F.weight 0) - q from
      Int.toNat_of_nonneg (sub_nonneg.mpr hq)]
  omega

theorem attained : Attained F.raw :=
  spectrum_attained _ _ _ _ (fun i j => (F.tower.positive i j).le) F.tower.monotone

/-- Without any paired species, a large penalty outside the packing box
ensures the same first-window obstruction at the level of actual modes. -/
theorem low {u : ℕ} (hu : 0 < u) (hut : u < t) :
    (↑(F.budget * ((u-1) * F.d 0 + 1)) : ℝ) ≤ sInf (F.raw ↑(u * F.L)) := by
  apply le_csInf (F.occupied _)
  intro r hr
  obtain ⟨_, ⟨x, hx, rfl⟩, hle⟩ := F.reduction.lower _ r hr
  refine le_trans (Nat.cast_le.mpr ?_) hle
  by_contra! hsmall
  apply F.outside hu hut x hx
  intro i
  by_contra! hi
  have hp : F.tower.penalty i * (x i - F.cap i) ≤ F.price x :=
    ((Nat.le_add_left _ _).trans (F.tower.prefix_lower i (x i))).trans
      (single_le_sum (f := fun j => F.tower.prefixCost j (x j))
        (fun _ _ => Nat.zero_le _) (mem_univ i))
  apply hsmall.not_ge
  apply le_trans _ hp
  by_cases hs : i = special t
  · simp only [box, tower, ite_eq_left hs] at hi ⊢
    exact Nat.mul_le_mul_left _ (by omega)
  · simp only [box, tower, ite_eq_right hs] at hi ⊢
    have hn : (u-1) * F.d 0 + 1 ≤ t * F.d 0 :=
      Nat.mul_lt_mul_of_pos_right (by omega) (F.egyptian.pos _)
    exact (Nat.mul_le_mul_left _ hn).trans (Nat.le_mul_of_pos_right _ (by omega))

/-- The expanded box itself is realized within the final threshold. -/
theorem high {B : ℕ} (hB : B < t) :
    sInf (F.raw ↑((t+B) * F.L)) < (↑(F.budget * (B * F.d 0 + 1)) : ℝ) := by
  have hx (i : Species t) : F.box B i ≤ F.tower.limit i := by
    have hm := Nat.mul_le_mul_right (F.d 0) (show B ≤ t-1 by omega)
    simp only [tower, box]
    split <;> omega
  have he : F.price (F.box B) = Uniform.size (F.box B) + F.budget * (B * F.d 0) := by
    have hp : (∑ i, F.tower.penalty i * (F.box B i - F.tower.cap i)) =
        F.budget * (B * F.d 0) := by
      rw [sum_eq_single_of_mem (special t) (mem_univ _) (fun i _ hi => by simp [tower, box, hi])]
      simp [tower, box]
    rw [← hp, price, Uniform.size, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [F.tower.prefix_exact i _ (hx i)]
    simp [tower]
  have hc : Uniform.size (F.box B) < F.budget :=
    Nat.lt_succ_of_le (sum_le_sum fun i _ => hx i)
  have hw : (↑(F.price (F.box B)) : ℝ) ∈ F.raw ↑((t+B) * F.L) :=
    F.reduction.realize _ ⟨F.box B, F.charge_box B, rfl⟩
  refine lt_of_le_of_lt ((F.attained _ ⟨_, hw⟩).2 hw) (Nat.cast_lt.mpr ?_)
  rw [he, Nat.mul_succ]
  omega

end Occupation.Signed.Family
