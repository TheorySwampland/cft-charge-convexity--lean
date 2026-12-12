module

public import Occupation.Basis

@[expose] public section

/-!
# Weighted infimal convolution on signed allocations

A pair of nonnegative occupations replaces a signed coordinate. Cancelling a
pair preserves charge and never increases the energy. The abstract theorem
applies to pairs without assuming any superadditivity across opposite signs.
-/

namespace Occupation

open Finset

structure StrongFactor (f : ℤ → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ f x
  at_zero : f 0 = 0
  even : ∀ x, f (-x) = f x
  superadditive : ∀ u v : ℕ, f u + f v ≤ f ↑(u + v)

namespace StrongFactor

variable {f : ℤ → ℝ} (h : StrongFactor f)
include h

theorem monotone_nat : Monotone (fun u : ℕ => f u) := by
  intro u v huv
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le huv
  exact (le_add_of_nonneg_right (h.nonneg _)).trans (h.superadditive u w)

theorem cancel (p n : ℕ) : f ((p : ℤ) - n) ≤ f p + f n := by
  rcases le_total n p with hn | hp
  · rw [← Nat.cast_sub hn]
    exact (h.monotone_nat (Nat.sub_le p n)).trans (le_add_of_nonneg_right (h.nonneg _))
  · rw [← h.even ((p : ℤ) - n), neg_sub, ← Nat.cast_sub hp]
    exact (h.monotone_nat (Nat.sub_le n p)).trans (le_add_of_nonneg_left (h.nonneg _))

theorem canonical (x : ℤ) : f ↑x.toNat + f ↑(-x).toNat = f x := by
  rcases le_total 0 x with hx | hx
  · rw [Int.toNat_of_nonneg hx, Int.toNat_eq_zero.mpr (by omega), Nat.cast_zero, h.at_zero,
      add_zero]
  · rw [Int.toNat_of_nonneg (show 0 ≤ -x by omega), Int.toNat_eq_zero.mpr hx, Nat.cast_zero,
      h.at_zero, zero_add, h.even]

end StrongFactor

variable {I : Type*} [Fintype I]

/-- Original signed allocation. No limitation on the signs of either argument. -/
def total (a x : I → ℤ) : ℤ := ∑ i, a i * x i

noncomputable def convolution (a : I → ℤ) (f : I → ℤ → ℝ) : ℤ → Set ℝ :=
  levels (total a) (fun x => ∑ i, f i (x i))

theorem mem_convolution (a : I → ℤ) (f : I → ℤ → ℝ) (q : ℤ) (v : ℝ) :
    v ∈ convolution a f q ↔ ∃ x : I → ℤ, (∑ i, a i * x i) = q ∧ ∑ i, f i (x i) = v :=
  Iff.rfl

/-- The unused neutral coordinates need no weight in a common multiple. -/
def charged (a : I → ℤ) : Finset I := univ.filter fun i => a i ≠ 0

def productUnit (a : I → ℤ) : ℕ :=
  multiplier (charged a).card * (charged a).lcm (fun i => (a i).natAbs)

namespace Pair

abbrev Count (I : Type*) := I ⊕ I → ℕ

def net (p : Count I) : I → ℤ := fun i => (p (.inl i) : ℤ) - p (.inr i)

def lift (x : I → ℤ) : Count I :=
  Sum.elim (fun i => (x i).toNat) (fun i => (-x i).toNat)

omit [Fintype I] in
@[simp] theorem net_lift (x : I → ℤ) : net (lift x) = x := by
  funext i
  change ((x i).toNat : ℤ) - (-x i).toNat = x i
  omega

def charge (a : I → ℤ) : Count I →+ ℤ where
  toFun p := total a (net p)
  map_zero' := by simp [total, net]
  map_add' p r := by
    simp only [total, net, Pi.add_apply, Nat.cast_add, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring

noncomputable def cost (f : I → ℤ → ℝ) (p : Count I) : ℝ :=
  ∑ i, (f i (p (.inl i)) + f i (p (.inr i)))

variable {f : I → ℤ → ℝ}

theorem cost_nonneg (hf : ∀ i, StrongFactor (f i)) (x : Count I) : 0 ≤ cost f x :=
  sum_nonneg fun i _ => add_nonneg ((hf i).nonneg _) ((hf i).nonneg _)

theorem cost_add (hf : ∀ i, StrongFactor (f i)) (x y : Count I) :
    cost f x + cost f y ≤ cost f (x + y) := by
  unfold cost
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [add_add_add_comm]
  exact add_le_add ((hf i).superadditive _ _) ((hf i).superadditive _ _)

theorem cost_lift (hf : ∀ i, StrongFactor (f i)) (x : I → ℤ) :
    cost f (lift x) = ∑ i, f i (x i) :=
  sum_congr rfl fun i _ => (hf i).canonical _

theorem cost_net (hf : ∀ i, StrongFactor (f i)) (p : Count I) :
    ∑ i, f i (net p i) ≤ cost f p :=
  sum_le_sum fun i _ => (hf i).cancel _ _

theorem reduction (a : I → ℤ) (hf : ∀ i, StrongFactor (f i)) :
    Reduction (levels (charge a) (cost f)) (convolution a f) := by
  constructor
  · rintro q _ ⟨x, hx, rfl⟩
    refine ⟨lift x, ?_, cost_lift hf x⟩
    change total a (net (lift x)) = q
    rwa [net_lift]
  · rintro q _ ⟨x, hx, rfl⟩
    exact ⟨_, ⟨net x, hx, rfl⟩, cost_net hf x⟩

variable [DecidableEq I]

theorem charge_left (a : I → ℤ) (i : I) :
    charge a (particle (.inl i)) = a i := by
  simp [charge, total, net, particle, apply_ite]

theorem charge_right (a : I → ℤ) (i : I) :
    charge a (particle (.inr i)) = -a i := by
  simp [charge, total, net, particle, apply_ite]

theorem positive {a : I → ℤ} (ha : ∃ i, a i ≠ 0) : ∃ p, 0 < charge a p := by
  obtain ⟨i, hi⟩ := ha
  rcases lt_or_gt_of_ne hi with hn | hp
  · exact ⟨particle (.inr i), by rw [charge_right]; omega⟩
  · exact ⟨particle (.inl i), by rw [charge_left]; exact hp⟩

theorem weights_eq (a : I → ℤ) :
    weights (charge a) (particles (I ⊕ I)) = (charged a).image (fun i => (a i).natAbs) := by
  ext w
  constructor
  · intro hw
    obtain ⟨hw0, hw'⟩ := mem_erase.mp hw
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hw'
    obtain ⟨i, -, rfl⟩ := mem_image.mp hp
    cases i with
    | inl i =>
      rw [charge_left] at hw0 ⊢
      exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, by omega⟩, by omega⟩
    | inr i =>
      rw [charge_right] at hw0 ⊢
      exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, by omega⟩, by omega⟩
  · intro hw
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hw
    have hn := (mem_filter.mp hi).2
    apply mem_erase.mpr
    refine ⟨by omega, mem_image.mpr ?_⟩
    rcases lt_or_gt_of_ne hn with h | h
    · exact ⟨particle (.inr i), mem_image_of_mem _ (mem_univ _), by rw [charge_right]; omega⟩
    · exact ⟨particle (.inl i), mem_image_of_mem _ (mem_univ _), by rw [charge_left]; omega⟩

end Pair

/-- Cancelling opposite occupations identifies the two infima and proves actual
attainment even when a factor can have flat directions. -/
theorem convolution_attained (a : I → ℤ) (f : I → ℤ → ℝ) (hf : ∀ i, StrongFactor (f i)) :
    Attained (convolution a f) := by
  classical
  have hr := Pair.reduction a hf
  have hall := label_attained generates_particles (Pair.charge a) (Pair.cost f)
    (Pair.cost_nonneg hf) (Pair.cost_add hf)
  intro q hq
  have hl := hall q ((hr.nonempty_iff _).mpr hq)
  obtain ⟨v, hv, hle⟩ := hr.lower _ _ hl.1
  have hm : IsLeast (convolution a f q) v :=
    ⟨hv, fun _ hx => hle.trans (hl.2 (hr.realize _ hx))⟩
  rw [hm.csInf_eq]
  exact hm

theorem convolution_inf_eq (a : I → ℤ) (f : I → ℤ → ℝ) (hf : ∀ i, StrongFactor (f i))
    (q : ℤ) :
    sInf (convolution a f q) = sInf (levels (Pair.charge a) (Pair.cost f) q) :=
  ((Pair.reduction a hf).inf_eq (convolution_attained a f hf) q).symm

/-- Signed weights, including zeroes and repetitions. Among the nonzero weights
even multiplicities count in the multiplier. -/
theorem weightedConvolution (a : I → ℤ) (f : I → ℤ → ℝ) (ha : ∃ i, a i ≠ 0)
    (hf : ∀ i, StrongFactor (f i)) :
    OnLattice (convolution a f) (productUnit a) := by
  classical
  have hl : OnLattice (levels (Pair.charge a) (Pair.cost f)) (productUnit a) := by
    apply label_onLattice_with generates_particles _ (Pair.positive ha) _ (Pair.cost_nonneg hf)
      (Pair.cost_add hf) (multiplier_pos _)
    · apply Nat.pos_of_ne_zero
      rw [Finset.lcm_ne_zero_iff]
      intro i hi
      have := (mem_filter.mp hi).2
      omega
    · rw [Pair.weights_eq]
      intro w hw
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hw
      exact dvd_lcm hi
    · rw [Pair.weights_eq]
      exact card_image_le.trans (by unfold multiplier; omega)
  refine ⟨hl.positive, fun n hn => ((Pair.reduction a hf).nonempty_iff _).mp (hl.occupied n hn), ?_⟩
  intro m n hm hn
  simp only [convolution_inf_eq a f hf]
  exact hl.superadditive m n hm hn

/-- The original factor-count convention, with positive weights. -/
theorem weightedPositive [Nonempty I] (a : I → ℕ) (f : I → ℤ → ℝ) (ha : ∀ i, 0 < a i)
    (hf : ∀ i, StrongFactor (f i)) :
    OnLattice (convolution (fun i => ↑(a i)) f)
      (max 1 (Fintype.card I - 1) * univ.lcm a) := by
  let b : I → ℤ := fun i => a i
  have hb (i : I) : b i ≠ 0 := by dsimp [b]; exact_mod_cast (ha i).ne'
  obtain ⟨i⟩ := ‹Nonempty I›
  have h := weightedConvolution b f ⟨i, hb i⟩ hf
  have hset : charged b = univ := filter_true_of_mem (fun i _ => hb i)
  simpa only [productUnit, hset, card_univ, multiplier, b, Int.natAbs_natCast] using h

end Occupation
