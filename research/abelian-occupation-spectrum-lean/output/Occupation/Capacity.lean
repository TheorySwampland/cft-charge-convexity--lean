module

public import Occupation.Free
public import Occupation.Obstruction
public import Occupation.Cutoff

@[expose] public section

/-!
# Turning a failed bounded suballocation into a spectral obstruction

For species of positive integer charge a, make the first c modes cost a
and then increase their cost by one at each step. On the two conjugate
fermion towers, equality of the ground energy with the charge is equivalent
to a bounded nonnegative allocation. This yields a concrete counterexample
to using the unscaled LCM for every choice of factor spectra.
-/

namespace Occupation.Capacity

open Finset Filter

def quantum (a c j : ℕ) : ℤ := (a : ℤ) + ↑(j + 1 - c)

def subtotal (a c : ℕ) (x : ℤ) : ℤ := ∑ j ∈ range x.natAbs, quantum a c j

lemma lower_nat (a c : ℕ) (x : ℤ) : (a : ℤ) * x.natAbs ≤ subtotal a c x := by
  have hl (j : ℕ) (_ : j ∈ range x.natAbs) : (a : ℤ) ≤ quantum a c j := by
    unfold quantum
    omega
  simpa only [sum_const, card_range, nsmul_eq_mul, mul_comm, subtotal] using sum_le_sum hl

lemma lower (a c : ℕ) (x : ℤ) : (a : ℤ) * x ≤ subtotal a c x :=
  (mul_le_mul_of_nonneg_left (show x ≤ (x.natAbs : ℤ) by omega)
    (Int.natCast_nonneg a)).trans (lower_nat a c x)

/-- A negative net occupation costs strictly more than its signed contribution.
A positive one saturates the lower bound exactly up to the chosen degeneracy. -/
theorem saturates {a : ℕ} (ha : 0 < a) (c : ℕ) (x : ℤ) :
    (a : ℤ) * x = subtotal a c x ↔ 0 ≤ x ∧ x ≤ c := by
  have hl (j : ℕ) (_ : j ∈ range x.natAbs) : (a : ℤ) ≤ quantum a c j := by
    unfold quantum
    omega
  have hconst : (a : ℤ) * x.natAbs = ∑ _j ∈ range x.natAbs, (a : ℤ) := by
    rw [sum_const, card_range, nsmul_eq_mul, mul_comm]
  have hnat : (a : ℤ) * x.natAbs = subtotal a c x ↔ x.natAbs ≤ c := by
    rw [hconst, subtotal, sum_eq_sum_iff_of_le hl]
    constructor
    · intro h
      by_contra! hlt
      have he := h c (mem_range.mpr hlt)
      unfold quantum at he
      omega
    · intro h j hj
      have := mem_range.mp hj
      unfold quantum
      omega
  constructor
  · intro he
    have hl' := lower_nat a c x
    rw [← he] at hl'
    have hx := le_of_mul_le_mul_left hl' (show 0 < (a : ℤ) by omega)
    have heq : (x.natAbs : ℤ) = x := by omega
    have hcap := hnat.mp (by rw [heq, he])
    omega
  · rintro ⟨h0, hb⟩
    exact (congrArg ((a : ℤ) * ·) (show x = (x.natAbs : ℤ) by omega)).trans
      (hnat.mpr (by omega))

variable {I : Type*}

def coefficient (a : I → ℕ) (i : I) : ℤ := a i

noncomputable def tower (a c : I → ℕ) (i : I) (j : ℕ) : ℝ := quantum (a i) (c i) j

theorem tower_positive {a : I → ℕ} (ha : ∀ i, 0 < a i) (c : I → ℕ) (i : I) (j : ℕ) :
    0 < tower a c i j := by
  unfold tower
  have := ha i
  exact_mod_cast (show 0 < quantum (a i) (c i) j by unfold quantum; omega)

theorem tower_mono (a c : I → ℕ) (i : I) : Monotone (tower a c i) := by
  intro m n h
  unfold tower
  exact_mod_cast (show quantum (a i) (c i) m ≤ quantum (a i) (c i) n by unfold quantum; omega)

theorem tower_diverges (a c : I → ℕ) (i : I) : Tendsto (tower a c i) atTop atTop := by
  apply tendsto_atTop.2
  intro C
  obtain ⟨N, hN⟩ := exists_nat_gt C
  filter_upwards [eventually_ge_atTop (N + c i)] with n hn
  refine hN.le.trans ?_
  unfold tower
  exact_mod_cast (show (N : ℤ) ≤ quantum (a i) (c i) n by unfold quantum; omega)

variable [Fintype I]

def Fits (a c : I → ℕ) (q : ℤ) : Prop :=
  ∃ x : I → ℤ, total (coefficient a) x = q ∧ ∀ i, 0 ≤ x i ∧ x i ≤ c i

def price (a c : I → ℕ) (x : I → ℤ) : ℤ := ∑ i, subtotal (a i) (c i) (x i)

theorem price_lower (a c : I → ℕ) (x : I → ℤ) : total (coefficient a) x ≤ price a c x :=
  sum_le_sum fun i _ => lower (a i) (c i) (x i)

theorem price_eq {a : I → ℕ} (ha : ∀ i, 0 < a i) (c : I → ℕ) (x : I → ℤ) :
    total (coefficient a) x = price a c x ↔ ∀ i, 0 ≤ x i ∧ x i ≤ c i := by
  unfold total coefficient price
  rw [sum_eq_sum_iff_of_le (fun i _ => lower (a i) (c i) (x i))]
  exact ⟨fun h i => (saturates (ha i) _ _).mp (h i (mem_univ _)),
    fun h i _ => (saturates (ha i) _ _).mpr (h i)⟩

/-- Both particles and antiparticles admit only finite sets of distinct modes. -/
noncomputable def model (a c : I → ℕ) : ℤ → Set ℝ :=
  Free.raw (fun _ => .fermion) (tower a c) (coefficient a)

theorem reduction {a : I → ℕ} (ha : ∀ i, 0 < a i) (c : I → ℕ) :
    Reduction (model a c) (levels (total (coefficient a)) (fun x => (price a c x : ℝ))) := by
  have he : (fun x => (price a c x : ℝ)) =
      fun x : I → ℤ => ∑ i, Free.factor (fun _ => .fermion) (tower a c) i (x i) := by
    funext x
    simp only [price, subtotal, Int.cast_sum, Free.factor, Statistic.ground, tower]
  rw [he]
  exact Free.reduction _ _ _ (fun i j => (tower_positive ha c i j).le) (tower_mono _ _)

/-- The smallest level reaches the charge precisely when the bounded
nonnegative allocation exists. Empty sectors have no least element. -/
theorem least_iff_fits {a : I → ℕ} (ha : ∀ i, 0 < a i) (c : I → ℕ) (q : ℤ) :
    IsLeast (model a c q) (q : ℝ) ↔ Fits a c q := by
  have hr := reduction ha c
  constructor
  · intro hl
    obtain ⟨_, ⟨x, hx, rfl⟩, hle⟩ := hr.lower q _ hl.1
    change total (coefficient a) x = q at hx
    change (price a c x : ℝ) ≤ (q : ℝ) at hle
    have hb : price a c x ≤ q := by exact_mod_cast hle
    exact ⟨x, hx, (price_eq ha c x).mp ((price_lower _ _ _).antisymm (hb.trans hx.ge))⟩
  · rintro ⟨x, hx, hcap⟩
    apply hr.isLeast
    constructor
    · refine ⟨x, hx, ?_⟩
      change (price a c x : ℝ) = (q : ℝ)
      rw [← (price_eq ha c x).mpr hcap, hx]
    · rintro _ ⟨y, hy, rfl⟩
      change total (coefficient a) y = q at hy
      change (q : ℝ) ≤ (price a c y : ℝ)
      exact_mod_cast hy.ge.trans (price_lower a c y)

theorem gap_of_not_fits {a : I → ℕ} (ha : ∀ i, 0 < a i) (c : I → ℕ)
    {q : ℤ} (h : ¬ Fits a c q) {v : ℝ} (hv : v ∈ model a c q) :
    ((q + 1 : ℤ) : ℝ) ≤ v := by
  obtain ⟨_, ⟨x, hx, rfl⟩, hle⟩ := (reduction ha c).lower q v hv
  change total (coefficient a) x = q at hx
  have hne : total (coefficient a) x ≠ price a c x :=
    fun he => h ⟨x, hx, (price_eq ha c x).mp he⟩
  have hlt := lt_of_le_of_ne (price_lower a c x) hne
  apply le_trans _ hle
  change ((q + 1 : ℤ) : ℝ) ≤ (price a c x : ℝ)
  exact_mod_cast (show q + 1 ≤ price a c x by omega)

namespace Four

def charge : Fin 4 → ℕ := ![2, 12, 15, 20]
def cap : Fin 4 → ℕ := ![1, 4, 2, 2]

theorem positive : ∀ i, 0 < charge i := by decide

theorem no_sixty : ¬ Fits charge cap 60 := by
  rintro ⟨x, hx, hb⟩
  have h0 := hb 0
  have h1 := hb 1
  have h2 := hb 2
  have h3 := hb 3
  norm_num [total, coefficient, charge, cap, Fin.sum_univ_four] at hx h0 h1 h2 h3
  exact Obstruction.arithmetic_limit.2.2
    ⟨(x 0).toNat, (x 1).toNat, (x 2).toNat, (x 3).toNat,
      by omega, by omega, by omega, by omega, by omega⟩

theorem minimum_sixty : IsLeast (model charge cap 60) 61 := by
  constructor
  · apply (reduction positive cap).realize
    refine ⟨![0, 5, 0, 0], by decide, ?_⟩
    change (↑(price charge cap ![0, 5, 0, 0]) : ℝ) = 61
    exact_mod_cast (show price charge cap ![0, 5, 0, 0] = 61 by decide)
  · intro v hv
    simpa using gap_of_not_fits positive cap no_sixty hv

theorem minimum_full : IsLeast (model charge cap 120) 120 := by
  have hfit : Fits charge cap 120 := ⟨![1, 4, 2, 2], by decide, by decide⟩
  simpa using (least_iff_fits positive cap 120).mpr hfit

/-- The raw spectrum violates the inequality at 60 + 60. The original
sufficient unit 180 works at every positive pair. -/
theorem lcm_fails :
    univ.lcm charge = 60 ∧
    sInf (model charge cap 120) < sInf (model charge cap 60) + sInf (model charge cap 60) ∧
    ¬ OnLattice (model charge cap) 60 ∧ OnLattice (model charge cap) 180 := by
  have hlt : sInf (model charge cap 120) < sInf (model charge cap 60) + sInf (model charge cap 60) := by
    rw [minimum_full.csInf_eq, minimum_sixty.csInf_eq]
    norm_num
  refine ⟨by decide, hlt, ?_, ?_⟩
  · intro h
    apply hlt.not_ge
    simpa using h.superadditive 1 1 (by decide) (by decide)
  · have h := (Free.freeSpectrum (fun _ => .fermion) (tower charge cap) (coefficient charge)
      ⟨0, by decide⟩ (fun i j => (tower_positive positive cap i j).le) (tower_mono charge cap)).2.2
    rw [show productUnit (coefficient charge) = 180 by decide] at h
    exact h

end Four

end Occupation.Capacity
