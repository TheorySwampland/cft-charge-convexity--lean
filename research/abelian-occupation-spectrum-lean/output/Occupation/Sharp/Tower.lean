module

public import Occupation.Capacity

@[expose] public section

/-!
# Turning capacity bounds into simultaneous spectral gaps

A tower has a base energy proportional to its charge, a penalty for occupying
modes past a capacity, and a divergent tail. Below the tail the excess energy
is the penalty times the number of additional particles.
-/

namespace Occupation.Sharp

open Finset Filter

/-- All energy parameters are integers here. -/
def stepCost (a c p h j : ℕ) := a + (if j < c then 0 else p) + (j + 1 - h)

lemma penalty_sum (c p n : ℕ) : (∑ j ∈ range n, if j < c then 0 else p) = p * (n-c) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    by_cases hn : n < c
    · rw [ite_eq_left hn, Nat.sub_eq_zero_of_le hn.le, Nat.sub_eq_zero_of_le hn, add_zero]
    · rw [ite_eq_right hn, show n + 1 - c = (n - c) + 1 by omega, Nat.mul_succ]

lemma step_sum (a c p h n : ℕ) :
    ∑ j ∈ range n, stepCost a c p h j =
      a * n + p * (n-c) + ∑ j ∈ range n, (j+1-h) := by
  simp only [stepCost, sum_add_distrib, sum_const, card_range, smul_eq_mul, penalty_sum]
  rw [Nat.mul_comm n a]

structure Tower (I : Type*) where
  weight : I → ℕ
  base : ℕ
  cap : I → ℕ
  penalty : I → ℕ
  limit : I → ℕ
  weight_pos : ∀ i, 0 < weight i
  base_pos : 0 < base

namespace Tower

variable {I : Type*} (T : Tower I)

def step (i : I) (j : ℕ) : ℕ :=
  stepCost (T.base * T.weight i) (T.cap i) (T.penalty i) (T.limit i) j

noncomputable def energy (i : I) (j : ℕ) : ℝ := T.step i j

theorem positive (i : I) (j : ℕ) : 0 < T.energy i j := by
  have h := Nat.mul_pos T.base_pos (T.weight_pos i)
  have : 0 < T.step i j := by unfold step stepCost; omega
  exact Nat.cast_pos.mpr this

theorem monotone (i : I) : Monotone (T.energy i) := by
  intro j k hj
  apply Nat.cast_le.mpr
  unfold step stepCost
  split <;> split <;> omega

theorem diverges (i : I) : Tendsto (T.energy i) atTop atTop := by
  apply tendsto_atTop.2
  intro C
  obtain ⟨N, hN⟩ := exists_nat_gt C
  filter_upwards [eventually_ge_atTop (N + T.limit i)] with n hn
  exact hN.le.trans (Nat.cast_le.mpr (show N ≤ T.step i n by unfold step stepCost; omega))

def prefixCost (i : I) (n : ℕ) := ∑ j ∈ range n, T.step i j

theorem prefix_lower (i : I) (n : ℕ) :
    T.base * T.weight i * n + T.penalty i * (n - T.cap i) ≤ T.prefixCost i n := by
  unfold prefixCost step
  rw [step_sum]
  exact Nat.le_add_right _ _

theorem prefix_exact (i : I) (n : ℕ) (hn : n ≤ T.limit i) :
    T.prefixCost i n = T.base * T.weight i * n + T.penalty i * (n - T.cap i) := by
  unfold prefixCost step
  rw [step_sum, sum_eq_zero, add_zero]
  intro j hj
  have := mem_range.mp hj
  omega

def loss (i : I) (x : ℤ) : ℤ :=
  ↑(T.prefixCost i x.natAbs) - (T.base : ℤ) * (T.weight i * x)

theorem loss_lower (i : I) (x : ℤ) :
    (↑(T.penalty i * (x.natAbs - T.cap i)) : ℤ) ≤ T.loss i x := by
  have h := T.prefix_lower i x.natAbs
  have hw : 0 ≤ (↑(T.base * T.weight i) : ℤ) := Int.natCast_nonneg _
  have hle := mul_le_mul_of_nonneg_left (show x ≤ (x.natAbs : ℤ) by omega) hw
  unfold loss
  rw [← mul_assoc, ← Nat.cast_mul]
  rw [← Nat.cast_mul] at hle
  have hh := Int.ofNat_le.mpr h
  rw [Nat.cast_add] at hh
  omega

theorem loss_nonneg (i : I) (x : ℤ) : 0 ≤ T.loss i x :=
  (Int.natCast_nonneg _).trans (T.loss_lower i x)

theorem loss_negative (i : I) {x : ℤ} (hx : x < 0) : (T.base : ℤ) ≤ T.loss i x := by
  have ha : (T.weight i : ℤ) * x ≤ -1 := by
    have := mul_neg_of_pos_of_neg (Int.natCast_pos.mpr (T.weight_pos i)) hx
    omega
  have hb := mul_le_mul_of_nonneg_left ha (Int.natCast_nonneg T.base)
  rw [mul_neg_one] at hb
  unfold loss
  omega

variable [Fintype I]

def mass (x : I → ℕ) := ∑ i, T.weight i * x i

def charge (x : I → ℤ) : ℤ := total (Capacity.coefficient T.weight) x

def price (x : I → ℤ) : ℕ := ∑ i, T.prefixCost i (x i).natAbs

/-- The spectrum of both signs of each fermionic species. -/
noncomputable def spectrum : ℤ → Set ℝ :=
  Free.raw (fun _ => .fermion) T.energy (Capacity.coefficient T.weight)

theorem reduction :
    Reduction T.spectrum (levels T.charge (fun x => (T.price x : ℝ))) := by
  have he : (fun x => (T.price x : ℝ)) =
      fun x : I → ℤ => ∑ i, Free.factor (fun _ => .fermion) T.energy i (x i) := by
    funext x
    simp only [price, prefixCost, Nat.cast_sum, Free.factor, Statistic.ground, energy]
  rw [he]
  exact Free.reduction _ _ _ (fun i j => (T.positive i j).le) T.monotone

theorem charge_nat (x : I → ℕ) : T.charge (fun i => ↑(x i)) = ↑(T.mass x) := by
  simp only [charge, total, Capacity.coefficient, mass, Nat.cast_sum, Nat.cast_mul]

theorem sum_loss (x : I → ℤ) :
    ∑ i, T.loss i (x i) = ↑(T.price x) - (T.base : ℤ) * T.charge x := by
  simp only [loss, sum_sub_distrib, price, Nat.cast_sum, charge, total, Capacity.coefficient, mul_sum]

/-- If the bounded box is empty at q, a cost below the stated threshold
would force every net count into it. This also rules out negative counts. -/
theorem gap (q k : ℕ) (u : I → ℕ)
    (hk : k ≤ T.base) (hp : ∀ i, k ≤ T.penalty i * (u i + 1))
    (hbox : ∀ x, T.mass x = q → (∀ i, x i ≤ T.cap i + u i) → False)
    {r : ℝ} (hr : r ∈ T.spectrum ↑q) : (↑(T.base * q + k) : ℝ) ≤ r := by
  obtain ⟨_, ⟨x, hx, rfl⟩, hle⟩ := T.reduction.lower _ _ hr
  change T.charge x = ↑q at hx
  change (T.price x : ℝ) ≤ r at hle
  refine le_trans (Nat.cast_le.mpr ?_) hle
  by_contra! hlt
  have hsum : ∑ i, T.loss i (x i) < (k : ℤ) := by
    rw [sum_loss, hx, ← Nat.cast_mul]
    omega
  have hb (i : I) : T.loss i (x i) < (k : ℤ) :=
    lt_of_le_of_lt (single_le_sum (fun j _ => T.loss_nonneg j (x j)) (mem_univ i)) hsum
  have hn (i : I) : ((x i).natAbs : ℤ) = x i := by
    have h : 0 ≤ x i := by
      by_contra! hn'
      have h' := T.loss_negative i hn'
      have h'' := hb i
      omega
    omega
  apply hbox (fun i => (x i).natAbs)
  · apply Int.ofNat_inj.mp
    rw [← T.charge_nat]
    simpa only [hn] using hx
  · intro i
    by_contra! hi
    have hd := (hp i).trans (Nat.mul_le_mul_left (T.penalty i)
      (show u i + 1 ≤ (x i).natAbs - T.cap i by omega))
    exact (hb i).not_ge ((Int.ofNat_le.mpr hd).trans (T.loss_lower i _))

/-- An explicit nonnegative allocation with no occupation beyond the final
threshold has its energy given by a finite penalty sum. -/
theorem realize (x : I → ℕ) (hx : ∀ i, x i ≤ T.limit i) :
    (↑(T.base * T.mass x + ∑ i, T.penalty i * (x i - T.cap i)) : ℝ) ∈ T.spectrum ↑(T.mass x) := by
  have hp : T.price (fun i => ↑(x i)) = T.base * T.mass x + ∑ i, T.penalty i * (x i - T.cap i) := by
    unfold price mass
    simp only [Int.natAbs_natCast, mul_sum]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [T.prefix_exact i _ (hx i), mul_assoc]
  exact T.reduction.realize _ ⟨_, T.charge_nat x, congrArg (Nat.cast (R := ℝ)) hp⟩

end Tower

end Occupation.Sharp
