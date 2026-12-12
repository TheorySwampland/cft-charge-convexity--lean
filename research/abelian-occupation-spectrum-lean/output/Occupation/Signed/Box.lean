module

public import Occupation.Sharp.Arithmetic
public import Occupation.Basis

@[expose] public section

/-!
# The positive-only count in the presence of an unpaired negative weight

The positive weights and capacities use the integer obstruction of
Muller–Paemurru, Theorem 8.8. The single species of charge -1 brings the
total down to an exact multiple. We need the obstruction after allowing
additional whole blocks in one specified coordinate.
-/

namespace Occupation.Signed

open Finset

abbrev Species (t : ℕ) := Option (Fin (t+1))

structure Family (t : ℕ) where
  d : Fin (t+1) → ℕ
  egyptian : Egyptian.IsSylvesterEgyptian d

namespace Family

variable {t : ℕ} (F : Family t)

def L := ∏ i, F.d i

def weight (i : Fin (t+1)) := ∏ j ∈ univ.erase i, F.d j

def cap (i : Species t) : ℕ := i.elim 1 (fun j => F.d j - 1)

def special (t : ℕ) : Species t := some 0

def box (B : ℕ) (i : Species t) : ℕ :=
  F.cap i + if i = special t then B * F.d 0 else 0

def mass (x : Species t → ℕ) : ℕ := ∑ i, F.weight i * x (some i)

def charge : (Species t → ℕ) →+ ℤ where
  toFun x := (F.mass x : ℤ) - x none
  map_zero' := by simp [mass]
  map_add' x y := by simp only [mass, Pi.add_apply, Nat.mul_add, sum_add_distrib, Nat.cast_add]; omega

theorem weight_pos (i : Fin (t+1)) : 0 < F.weight i :=
  prod_pos fun j _ => F.egyptian.pos j

theorem product (i : Fin (t+1)) : F.d i * F.weight i = F.L := mul_prod_erase _ _ (mem_univ i)

theorem cross (i j : Fin (t+1)) (h : i ≠ j) : F.d i ∣ F.weight j :=
  dvd_prod_of_mem F.d (mem_erase.mpr ⟨h, mem_univ _⟩)

theorem coprime (i : Fin (t+1)) : Nat.Coprime (F.d i) (F.weight i) :=
  Nat.coprime_prod_right_iff.mpr fun _ hj => F.egyptian.pairwise_coprime (mem_erase.mp hj).1.symm

theorem injective : Function.Injective F.weight := by
  intro i j he
  apply F.egyptian.injective
  apply Nat.eq_of_mul_eq_mul_right (F.weight_pos i)
  rw [F.product i, he, F.product j]

theorem lcm (ht : 2 ≤ t) : univ.lcm F.weight = F.L := by
  apply Nat.dvd_antisymm
  · exact Finset.lcm_dvd fun i _ => ⟨F.d i, by rw [mul_comm, F.product]⟩
  · rw [← F.product 0]
    apply (F.coprime 0).mul_dvd_of_dvd_of_dvd
    · let j : Fin (t+1) := ⟨1, by omega⟩
      exact (F.cross 0 j (by intro he; have := congrArg Fin.val he; simp [j] at this)).trans
        (Finset.dvd_lcm (f := F.weight) (mem_univ j))
    · exact Finset.dvd_lcm (f := F.weight) (mem_univ _)

theorem positive (i : Fin (t+1)) : F.charge (particle (some i)) = ↑(F.weight i) := by
  simp [charge, mass, particle, mul_ite]

theorem negative : F.charge (particle none) = -1 := by
  simp [charge, mass, particle]

theorem weights_eq : weights F.charge (particles (Species t)) = univ.image F.weight := by
  ext w
  constructor
  · intro h
    obtain ⟨h0, hw⟩ := mem_erase.mp h
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hw
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    cases i with
    | none => rw [F.negative] at h0; contradiction
    | some j => rw [F.positive, Int.toNat_natCast]; exact mem_image_of_mem _ (mem_univ _)
  · intro h
    obtain ⟨i, _, rfl⟩ := mem_image.mp h
    have hh := mem_weights (Q := F.charge) (s := particles (Species t))
      (mem_image_of_mem particle (mem_univ (some i)))
      (show 0 < F.charge (particle (some i)) by rw [F.positive]; exact Int.natCast_pos.mpr (F.weight_pos i))
    rwa [F.positive, Int.toNat_natCast] at hh

theorem mass_cap : F.mass F.cap = t * F.L + 1 := by
  have hsum : ∑ i, (F.weight i * (F.d i - 1) + F.weight i) = ∑ _ : Fin (t+1), F.L := by
    refine sum_congr rfl fun i _ => ?_
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (F.egyptian.pos i),
      mul_comm, F.product]
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, Nat.succ_mul] at hsum
  have h : F.L = ∑ i, F.weight i + 1 := F.egyptian.eq
  change (∑ i, F.weight i * (F.d i-1)) = _
  omega

theorem mass_box (B : ℕ) : F.mass (F.box B) = (t+B) * F.L + 1 := by
  unfold mass box
  simp only [special, Option.some.injEq, mul_add, mul_ite, mul_zero, sum_add_distrib, sum_ite_eq',
    mem_univ, ite_true]
  change F.mass F.cap + F.weight 0 * (B * F.d 0) = _
  rw [F.mass_cap, mul_left_comm, mul_comm (F.weight 0), F.product, add_mul, add_right_comm]

theorem charge_box (B : ℕ) : F.charge (F.box B) = ↑((t+B)*F.L) := by
  change (F.mass (F.box B) : ℤ) - ↑(F.box B none) = _
  rw [F.mass_box, show F.box B none = 1 by simp [box, cap, special]]
  omega

theorem mass_lt (x : Species t → ℕ) (B : ℕ) (hL : F.L ∣ F.mass x)
    (hcap : ∀ i, x i ≤ F.box B i) : F.mass x < (B+1) * F.L := by
  have hz (i : Fin (t+1)) (hi : i ≠ 0) : x (some i) = 0 := by
    have hd : F.d i ∣ F.mass x := (show F.d i ∣ F.L from ⟨_, (F.product i).symm⟩).trans hL
    rw [mass, ← sum_erase_add _ _ (mem_univ i)] at hd
    have hrest : F.d i ∣ ∑ j ∈ univ.erase i, F.weight j * x (some j) :=
      Finset.dvd_sum fun j hj => dvd_mul_of_dvd_left (F.cross i j (mem_erase.mp hj).1.symm) _
    have h := (F.coprime i).dvd_of_dvd_mul_left ((Nat.dvd_add_right hrest).mp hd)
    have hu := hcap (some i)
    simp [box, cap, special, hi] at hu
    by_contra! hne
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) h
    omega
  have hu := hcap (special t)
  change x (some 0) ≤ F.d 0 - 1 + B * F.d 0 at hu
  have hlt : x (some 0) < (B+1) * F.d 0 := by
    have := F.egyptian.pos 0
    rw [Nat.succ_mul]
    omega
  rw [mass, sum_eq_single_of_mem 0 (mem_univ _) (fun j _ hj => by rw [hz j hj, mul_zero])]
  exact (Nat.mul_lt_mul_of_pos_left hlt (F.weight_pos 0)).trans_eq
    (by rw [mul_left_comm, mul_comm (F.weight 0), F.product])

theorem outside {u : ℕ} (hu : 0 < u) (hut : u < t) (x : Species t → ℕ)
    (hx : F.charge x = ↑(u * F.L)) (hcap : ∀ i, x i ≤ F.box (u-1) i) : False := by
  have h0 := hcap none
  simp [box, cap, special] at h0
  change (F.mass x : ℤ) - ↑(x none) = _ at hx
  rcases (show x none = 0 ∨ x none = 1 by omega) with hz | hz
  · have hm : F.mass x = u * F.L := by omega
    have h := F.mass_lt x _ (by rw [hm]; exact dvd_mul_left _ _) hcap
    rw [hm, Nat.sub_add_cancel hu] at h
    exact lt_irrefl _ h
  · let y := fun i => F.box (u-1) i - x i
    have hs : F.mass y + F.mass x = F.mass (F.box (u-1)) := by
      unfold mass
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => by rw [← Nat.mul_add, Nat.sub_add_cancel (hcap (some i))]
    have hmy : F.mass y = (t-1) * F.L := by
      rw [F.mass_box, show t+(u-1) = t-1+u by omega, Nat.add_mul] at hs
      omega
    have h := F.mass_lt y (u-1) (by rw [hmy]; exact dvd_mul_left _ _) (fun i => Nat.sub_le _ _)
    rw [hmy, Nat.sub_add_cancel hu] at h
    exact h.not_ge (Nat.mul_le_mul_right _ (by omega))

end Family

end Occupation.Signed
