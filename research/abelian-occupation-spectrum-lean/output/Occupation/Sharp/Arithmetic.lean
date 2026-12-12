module

public import Occupation.Vendor.Sylvester
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.Fintype.Option
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A family of bounded suballocation obstructions

The integer decomposition obstruction belongs to the weighted Veronese
literature. We use a Sylvester–Znám tuple and a final denominator P - 1
to obtain a uniform family of boxes suitable for spectral minimization.
See map.md for attribution and the distinction between the two problems.
-/

namespace Occupation.Sharp

open Finset

/-- t+1 nonunit weights. The full set of species also contains weight one. -/
abbrev Index (t : ℕ) := Option (Fin t)
abbrev Species (t : ℕ) := Option (Index t)

structure Family (t : ℕ) where
  L : ℕ
  w : Index t → ℕ
  d : Index t → ℕ
  w_ge : ∀ i, 2 ≤ w i
  d_ge : ∀ i, 2 ≤ d i
  product : ∀ i, w i * d i = L
  coprime : ∀ i, Nat.Coprime (d i) (w i)
  cross : ∀ i j, i ≠ j → d i ∣ w j
  sum : ∑ i, w i = L + 1

/-- The extra denominator changes the reciprocal-sum defect from +1/P to
-1/(P(P-1)). All statements here are in integer arithmetic. -/
theorem family_exists (t : ℕ) (ht : 2 ≤ t) : Nonempty (Family t) := by
  obtain ⟨y, hy⟩ := Egyptian.exists_isSylvesterEgyptian t
  let P := ∏ i, y i
  let b := fun i => ∏ j ∈ univ.erase i, y j
  have hb (i : Fin t) : 0 < b i := prod_pos fun j _ => hy.pos j
  have hid : P = ∑ i, b i + 1 := hy.eq
  have hP : 3 ≤ P := by
    have h : (∑ _ : Fin t, (1 : ℕ)) ≤ ∑ i, b i := sum_le_sum (fun i _ => hb i)
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
    omega
  let m := P - 1
  have hm : 2 ≤ m := by unfold m; omega
  have hcop : Nat.Coprime P m :=
    (Nat.coprime_self_sub_right (by omega : 1 ≤ P)).mpr (Nat.coprime_one_right P)
  have hyP (i : Fin t) : y i ∣ P := dvd_prod_of_mem y (mem_univ i)
  let w : Index t → ℕ := fun i => i.elim P (fun j => m * b j)
  let d : Index t → ℕ := fun i => i.elim m y
  refine ⟨⟨P * m, w, d, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rintro (_ | i)
    · exact (show 2 ≤ P by omega)
    · exact hm.trans (Nat.le_mul_of_pos_right _ (hb i))
  · rintro (_ | i)
    · exact hm
    · exact hy.two_le i
  · rintro (_ | i)
    · rfl
    · change m * b i * y i = P * m
      have hi : y i * b i = P := mul_prod_erase _ _ (mem_univ i)
      rw [← hi]
      ring
  · rintro (_ | i)
    · exact hcop.symm
    · change Nat.Coprime (y i) (m * b i)
      exact (hcop.coprime_dvd_left (hyP i)).mul_right
        (Nat.coprime_prod_right_iff.mpr fun j hj => hy.pairwise_coprime (mem_erase.mp hj).1.symm)
  · rintro (_ | i) (_ | j) hij
    · exact (hij rfl).elim
    · exact dvd_mul_right m (b j)
    · exact hyP i
    · exact dvd_mul_of_dvd_right (dvd_prod_of_mem y
        (mem_erase.mpr ⟨fun he => hij (congrArg some he), mem_univ i⟩)) m
  · rw [Fintype.sum_option]
    change P + (∑ i, m * b i) = P * m + 1
    rw [← mul_sum]
    have hs : ∑ i, b i = m := by unfold m; omega
    rw [hs]
    have he : P = m + 1 := by unfold m; omega
    rw [he]
    ring

namespace Family

variable {t : ℕ} (F : Family t)

def weight (i : Species t) : ℕ := i.elim 1 F.w

def cap (i : Species t) : ℕ := i.elim 1 (fun j => F.d j - 1)

def special (t : ℕ) : Species t := some none

def expand (B : ℕ) (i : Species t) : ℕ :=
  F.cap i + if i = special t then B * F.d none else 0

def mass (x : Species t → ℕ) : ℕ := ∑ i, F.weight i * x i

lemma w_pos (i : Index t) : 0 < F.w i := lt_of_lt_of_le (by decide : 0 < 2) (F.w_ge _)
lemma d_pos (i : Index t) : 0 < F.d i := lt_of_lt_of_le (by decide : 0 < 2) (F.d_ge _)
lemma L_pos : 0 < F.L := F.product none ▸ Nat.mul_pos (F.w_pos none) (F.d_pos none)

theorem weight_pos (i : Species t) : 0 < F.weight i := by
  cases i with
  | none => exact Nat.zero_lt_one
  | some j => exact F.w_pos j

theorem weight_injective : Function.Injective F.weight := by
  rintro (_ | i) (_ | j) he
  · rfl
  · change 1 = F.w j at he
    have := F.w_ge j
    omega
  · change F.w i = 1 at he
    have := F.w_ge i
    omega
  · change F.w i = F.w j at he
    by_cases hij : i = j
    · exact congrArg some hij
    have hd := F.cross i j hij
    rw [← he] at hd
    have h := (F.coprime i).coprime_dvd_right hd
    have ho : F.d i = 1 := by simpa [Nat.gcd_self] using h.gcd_eq_one
    have := F.d_ge i
    omega

theorem lcm_weight (ht : 2 ≤ t) : univ.lcm F.weight = F.L := by
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    rintro (_ | i) _
    · exact one_dvd _
    · exact ⟨F.d i, (F.product i).symm⟩
  · rw [← F.product none]
    apply (F.coprime none).symm.mul_dvd_of_dvd_of_dvd
    · exact Finset.dvd_lcm (f := F.weight) (mem_univ (some none))
    · let i : Index t := some ⟨0, by omega⟩
      exact (F.cross none i (by simp [i])).trans
        (Finset.dvd_lcm (f := F.weight) (mem_univ (some i)))

theorem mass_cap : F.mass F.cap = t * F.L := by
  have hsum : ∑ i, (F.w i * (F.d i - 1) + F.w i) = ∑ _ : Index t, F.L := by
    refine sum_congr rfl fun i _ => ?_
    rw [← F.product i, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (F.d_pos i)]
  rw [sum_add_distrib, F.sum, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id] at hsum
  have hc : Fintype.card (Index t) = t + 1 := by simp [Index]
  rw [hc, Nat.succ_mul] at hsum
  rw [mass, Fintype.sum_option]
  change 1 * 1 + ∑ i, F.w i * (F.d i - 1) = t * F.L
  omega

theorem mass_expand (B : ℕ) : F.mass (F.expand B) = (t+B) * F.L := by
  unfold mass expand
  simp only [mul_add, mul_ite, mul_zero, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  change F.mass F.cap + F.w none * (B * F.d none) = _
  rw [mass_cap, mul_left_comm, product, add_mul]

/-- When the weight-one slot is empty, an exact multiple of L contains
only whole blocks. This uses separate divisibility at each denominator. -/
theorem block_dvd (x : Species t → ℕ) (hx : x none = 0) (hL : F.L ∣ F.mass x)
    (i : Index t) : F.d i ∣ x (some i) := by
  have hs : F.d i ∣ F.L := ⟨F.w i, by rw [mul_comm, F.product]⟩
  have h := hs.trans hL
  rw [mass, Fintype.sum_option, hx, mul_zero, zero_add] at h
  change F.d i ∣ ∑ j, F.w j * x (some j) at h
  rw [← sum_erase_add _ _ (mem_univ i)] at h
  have hrest : F.d i ∣ ∑ j ∈ univ.erase i, F.w j * x (some j) :=
    Finset.dvd_sum fun j hj => dvd_mul_of_dvd_left (F.cross i j (mem_erase.mp hj).1.symm) _
  exact (F.coprime i).dvd_of_dvd_mul_left ((Nat.dvd_add_right hrest).mp h)

theorem mass_lt (x : Species t → ℕ) (B : ℕ) (hx : x none = 0) (hL : F.L ∣ F.mass x)
    (hcap : ∀ i, x i ≤ F.expand B i) : F.mass x < (B+1) * F.L := by
  have hz (j : Index t) (hj : j ≠ none) : x (some j) = 0 := by
    have hu := hcap (some j)
    simp [expand, cap, special, hj] at hu
    have hd := F.block_dvd x hx hL j
    have hp := F.d_pos j
    by_contra! hne
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hd
    omega
  have hu := hcap (special t)
  change x (some none) ≤ F.d none - 1 + B * F.d none at hu
  have hlt : x (some none) < (B+1) * F.d none := by
    have := F.d_pos none
    rw [Nat.succ_mul]
    omega
  rw [mass, Fintype.sum_option, hx, mul_zero, zero_add]
  change ∑ j, F.w j * x (some j) < _
  rw [sum_eq_single_of_mem none (mem_univ _) (fun j _ hj => by rw [hz j hj, mul_zero])]
  exact (Nat.mul_lt_mul_of_pos_left hlt (F.w_pos none)).trans_eq
    (by rw [mul_left_comm, F.product])

/-- At target uL, u < t, allowing u-1 extra blocks in the special
coordinate still leaves no feasible point in the box. -/
theorem outside {u : ℕ} (hu : 0 < u) (hut : u < t) (x : Species t → ℕ)
    (hx : F.mass x = u * F.L) (hcap : ∀ i, x i ≤ F.expand (u-1) i) : False := by
  have h0 := hcap none
  simp [expand, cap, special] at h0
  rcases (show x none = 0 ∨ x none = 1 by omega) with hz | hz
  · have h := F.mass_lt x _ hz (hx.symm ▸ dvd_mul_left _ _) hcap
    rw [hx, Nat.sub_add_cancel hu] at h
    exact lt_irrefl _ h
  · let y := fun i => F.expand (u-1) i - x i
    have hy : y none = 0 := by simp [y, expand, cap, special, hz]
    have hsum : F.mass y + F.mass x = F.mass (F.expand (u-1)) := by
      unfold mass
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => by rw [← Nat.mul_add, Nat.sub_add_cancel (hcap i)]
    have hmy : F.mass y = (t-1) * F.L := by
      apply Nat.add_right_cancel (m := F.mass x)
      rw [hsum, mass_expand, hx, ← Nat.add_mul, show t + (u - 1) = t - 1 + u by omega]
    have h := F.mass_lt y (u-1) hy (by rw [hmy]; exact dvd_mul_left _ _)
      (fun i => Nat.sub_le _ _)
    rw [hmy, Nat.sub_add_cancel hu] at h
    exact h.not_ge (Nat.mul_le_mul_right _ (by omega))

end Family

end Occupation.Sharp
