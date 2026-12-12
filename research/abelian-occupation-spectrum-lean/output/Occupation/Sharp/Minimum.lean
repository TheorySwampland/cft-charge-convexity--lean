module

public import Occupation.Sharp.Arithmetic
public import Occupation.Sharp.Tower

@[expose] public section

/-!
# Exact minima in two consecutive charge windows

The tower parameters are fixed for each weight family. Costs are measured
from a linear function of the charge. The two explicit minimizers use,
respectively, just the distinguished species and the expanded capacity box.
-/

namespace Occupation.Sharp

open Finset

theorem Tower.baseline {I : Type*} [Fintype I] (T : Tower I) (q : ℕ) {r : ℝ}
    (hr : r ∈ T.spectrum ↑q) : (↑(T.base * q) : ℝ) ≤ r := by
  obtain ⟨_, ⟨x, hx, rfl⟩, hle⟩ := T.reduction.lower _ _ hr
  change T.charge x = ↑q at hx
  change (T.price x : ℝ) ≤ r at hle
  have hh : 0 ≤ ∑ i, T.loss i (x i) := sum_nonneg fun i _ => T.loss_nonneg i _
  rw [T.sum_loss, hx, ← Nat.cast_mul, sub_nonneg] at hh
  exact (Nat.cast_le.mpr (Int.ofNat_le.mp hh)).trans hle

namespace Family

variable {t : ℕ} (F : Family t)

def scale := t * F.d none

include F in
theorem t_pos : 0 < t := by
  have h : 0 < t * F.L := by
    rw [← F.mass_cap]
    exact lt_of_lt_of_le (show 0 < F.weight none * F.cap none from Nat.zero_lt_one)
      (single_le_sum (f := fun i => F.weight i * F.cap i)
        (fun _ _ => Nat.zero_le _) (mem_univ none))
  exact Nat.pos_of_ne_zero fun he => h.ne' ((congrArg (fun x => x * F.L) he).trans (Nat.zero_mul _))

def tower : Tower (Species t) where
  weight := F.weight
  base := F.scale
  cap := F.cap
  penalty i := if i = special t then 1 else F.scale
  limit := F.expand (t-1)
  weight_pos := F.weight_pos
  base_pos := Nat.mul_pos F.t_pos (F.d_pos none)

theorem occupied (q : ℤ) : (F.tower.spectrum q).Nonempty := by
  apply (F.tower.reduction.nonempty_iff q).mpr
  refine (levels_nonempty _ _ _).mpr ⟨fun i => if i = none then q else 0, ?_⟩
  simp [Tower.charge, total, Capacity.coefficient, tower, weight, mul_ite]

theorem attained : Attained F.tower.spectrum :=
  (Free.freeSpectrum (fun _ => .fermion) F.tower.energy (Capacity.coefficient F.weight)
    ⟨none, by simp [Capacity.coefficient, weight]⟩
    (fun i j => (F.tower.positive i j).le) F.tower.monotone).2.1

/-- The lower bound in the first window is forced by the arithmetic obstruction. -/
theorem first_lower {u : ℕ} (hu : 0 < u) (hut : u < t)
    {r : ℝ} (hr : r ∈ F.tower.spectrum ↑(u * F.L)) :
    (↑(F.scale * (u * F.L) + ((u-1) * F.d none + 1)) : ℝ) ≤ r := by
  have hk : (u-1) * F.d none + 1 ≤ F.scale := by
    unfold scale
    have := Nat.mul_lt_mul_of_pos_right (show u-1 < t by omega) (F.d_pos none)
    omega
  apply F.tower.gap (u * F.L) ((u-1) * F.d none + 1)
    (fun i => if i = special t then (u-1) * F.d none else 0) hk _ _ hr
  · intro i
    by_cases hi : i = special t
    · simp [tower, hi]
    · simpa [tower, hi] using hk
  · exact F.outside hu hut

def single (u : ℕ) (i : Species t) := if i = special t then u * F.d none else 0

/-- Filling only the distinguished species attains the lower bound. -/
theorem first_witness {u : ℕ} (hu : 0 < u) (hut : u < t) :
    (↑(F.scale * (u * F.L) + ((u-1) * F.d none + 1)) : ℝ) ∈
      F.tower.spectrum ↑(u * F.L) := by
  have hx (i : Species t) : F.single u i ≤ F.tower.limit i := by
    have hm := Nat.mul_le_mul_right (F.d none) (show u ≤ t-1 by omega)
    simp only [single, tower, expand]
    split <;> omega
  have hq : F.tower.mass (F.single u) = u * F.L := by
    simp only [Tower.mass, single, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
    change F.w none * (u * F.d none) = _
    rw [mul_left_comm, F.product]
  have hp : (∑ i, F.tower.penalty i * (F.single u i - F.tower.cap i)) =
      (u-1) * F.d none + 1 := by
    rw [sum_eq_single_of_mem (special t) (mem_univ _) (fun i _ hi => by simp [single, hi])]
    simp only [tower, single, ite_true, one_mul]
    change u * F.d none - (F.d none - 1) = _
    have h := F.d_pos none
    rw [show u * F.d none = (u-1) * F.d none + F.d none by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hu]]
    omega
  have hw := F.tower.realize (F.single u) hx
  rw [hq, hp] at hw
  exact hw

theorem first_minimum {u : ℕ} (hu : 0 < u) (hut : u < t) :
    sInf (F.tower.spectrum ↑(u * F.L)) =
      (↑(F.scale * (u * F.L) + ((u-1) * F.d none + 1)) : ℝ) :=
  IsLeast.csInf_eq ⟨F.first_witness hu hut, fun _ hr => F.first_lower hu hut hr⟩

/-- In the second window a cost strictly below the stated bound would
confine the occupation to a box of insufficient total charge. -/
theorem second_lower {B : ℕ} (hB : B < t)
    {r : ℝ} (hr : r ∈ F.tower.spectrum ↑((t+B) * F.L)) :
    (↑(F.scale * ((t+B) * F.L) + B * F.d none) : ℝ) ≤ r := by
  by_cases hb : B = 0
  · subst B
    rw [zero_mul, add_zero]
    exact F.tower.baseline _ hr
  have hk : B * F.d none ≤ F.scale := Nat.mul_le_mul_right _ hB.le
  let u := B * F.d none - 1
  have hu : u + 1 = B * F.d none :=
    Nat.sub_add_cancel (Nat.mul_pos (Nat.pos_of_ne_zero hb) (F.d_pos none))
  apply F.tower.gap ((t+B) * F.L) (B * F.d none)
    (fun i => if i = special t then u else 0) hk _ _ hr
  · intro i
    by_cases hi : i = special t
    · simp [tower, hi, hu]
    · simpa [tower, hi] using hk
  · intro x hx hcap
    change F.mass x = _ at hx
    have hlt : F.mass x < F.mass (F.expand B) := by
      apply sum_lt_sum
      · intro i _
        apply Nat.mul_le_mul_left
        have h := hcap i
        by_cases hi : i = special t <;> simp [tower, expand, hi] at h ⊢ <;> omega
      · refine ⟨special t, mem_univ _, Nat.mul_lt_mul_of_pos_left ?_ (F.weight_pos _)⟩
        have h := hcap (special t)
        simp only [tower, expand, ite_true] at h ⊢
        omega
    rw [hx, F.mass_expand] at hlt
    exact lt_irrefl _ hlt

theorem second_witness {B : ℕ} (hB : B < t) :
    (↑(F.scale * ((t+B) * F.L) + B * F.d none) : ℝ) ∈
      F.tower.spectrum ↑((t+B) * F.L) := by
  have hx (i : Species t) : F.expand B i ≤ F.tower.limit i := by
    have hm := Nat.mul_le_mul_right (F.d none) (show B ≤ t-1 by omega)
    simp only [tower, expand]
    split <;> omega
  have hp : (∑ i, F.tower.penalty i * (F.expand B i - F.tower.cap i)) = B * F.d none := by
    rw [sum_eq_single_of_mem (special t) (mem_univ _) (fun i _ hi => by simp [tower, expand, hi])]
    simp [tower, expand]
  have hw := F.tower.realize (F.expand B) hx
  rw [show F.tower.mass (F.expand B) = (t+B) * F.L from F.mass_expand B, hp] at hw
  exact hw

theorem second_minimum {B : ℕ} (hB : B < t) :
    sInf (F.tower.spectrum ↑((t+B) * F.L)) =
      (↑(F.scale * ((t+B) * F.L) + B * F.d none) : ℝ) :=
  IsLeast.csInf_eq ⟨F.second_witness hB, fun _ hr => F.second_lower hB hr⟩

end Family

end Occupation.Sharp
