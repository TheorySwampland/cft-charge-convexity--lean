module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Multiset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Sort

@[expose] public section

/-!
# Exact minimization at fixed particle number

Modes are numbered from 0, with multiplicity. A repeated eigenvalue gives
several different mode numbers. Only bosons admit repetitions of a number.
-/

namespace Occupation

open Finset

inductive Statistic where
  | boson
  | fermion
  deriving DecidableEq

namespace Statistic

/-- A physical occupation at the level of the mode basis. -/
def State : Statistic → Type
  | boson => Multiset ℕ
  | fermion => Finset ℕ

def number : (s : Statistic) → s.State → ℕ
  | boson, x => Multiset.card x
  | fermion, x => Finset.card x

/-- The specified lowest-mode filling. -/
def fill : (s : Statistic) → ℕ → s.State
  | boson, n => Multiset.replicate n 0
  | fermion, n => Finset.range n

@[simp] theorem number_fill (s : Statistic) (n : ℕ) : s.number (s.fill n) = n := by
  cases s <;> simp [number, fill]

noncomputable section

def cost : (s : Statistic) → (ℕ → ℝ) → s.State → ℝ
  | boson, e, x => (Multiset.map e x).sum
  | fermion, e, x => ∑ j ∈ (x : Finset ℕ), e j

/-- Formula for the candidate minimum. -/
def ground : Statistic → (ℕ → ℝ) → ℕ → ℝ
  | boson, e, n => n • e 0
  | fermion, e, n => ∑ j ∈ range n, e j

@[simp] theorem ground_zero (s : Statistic) (e : ℕ → ℝ) : s.ground e 0 = 0 := by
  cases s <;> simp [ground]

@[simp] theorem cost_fill (s : Statistic) (e : ℕ → ℝ) (n : ℕ) :
    s.cost e (s.fill n) = s.ground e n := by
  cases s <;> simp [cost, fill, ground, Multiset.map_replicate]

/-- The j-th occupied mode cannot be earlier than j. -/
theorem fermion_index (x : Finset ℕ) (j : Fin x.card) :
    j.val ≤ x.orderEmbOfFin rfl j := by
  suffices h : ∀ i (hi : i < x.card), i ≤ x.orderEmbOfFin rfl ⟨i, hi⟩ from h j.val j.isLt
  intro i
  induction i with
  | zero => exact fun _ => Nat.zero_le _
  | succ i ih =>
    intro hi
    have hi' : i < x.card := Nat.lt_of_succ_lt hi
    have hlt : (⟨i, hi'⟩ : Fin x.card) < ⟨i+1, hi⟩ := Nat.lt_succ_self _
    exact Nat.succ_le_of_lt ((ih hi').trans_lt ((x.orderEmbOfFin rfl).strictMono hlt))

/-- Pauli exclusion with no assumption of a strict energy gap. -/
theorem fermion_min {e : ℕ → ℝ} (he : Monotone e) (x : Finset ℕ) :
    ∑ j ∈ range x.card, e j ≤ ∑ j ∈ x, e j := by
  rw [Finset.sum_range]
  calc
    _ ≤ ∑ j : Fin x.card, e (x.orderEmbOfFin rfl j) :=
      sum_le_sum fun j _ => he (fermion_index x j)
    _ = ∑ j ∈ x, e j := by
      have hm := Finset.sum_map (univ : Finset (Fin x.card))
        (x.orderEmbOfFin rfl).toEmbedding e
      rw [x.map_orderEmbOfFin_univ rfl] at hm
      exact hm.symm

theorem boson_min {e : ℕ → ℝ} (he : Monotone e) (x : Multiset ℕ) :
    x.card • e 0 ≤ (x.map e).sum := by
  have h : ∀ v ∈ x.map e, e 0 ≤ v := by
    intro v hv
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.mp hv
    exact he (Nat.zero_le j)
  simpa only [Multiset.card_map] using Multiset.card_nsmul_le_sum h

theorem ground_le (s : Statistic) {e : ℕ → ℝ} (he : Monotone e) (x : s.State) :
    s.ground e (s.number x) ≤ s.cost e x := by
  cases s with
  | boson => exact boson_min he x
  | fermion => exact fermion_min he x

theorem ground_isLeast (s : Statistic) {e : ℕ → ℝ} (he : Monotone e) (n : ℕ) :
    IsLeast (s.cost e '' {x | s.number x = n}) (s.ground e n) := by
  refine ⟨⟨s.fill n, s.number_fill n, s.cost_fill e n⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  change s.number x = n at hx
  rw [← hx]
  exact s.ground_le he x

theorem ground_nonneg (s : Statistic) {e : ℕ → ℝ} (h0 : ∀ j, 0 ≤ e j) (n : ℕ) :
    0 ≤ s.ground e n := by
  cases s with
  | boson => exact nsmul_nonneg (h0 _) _
  | fermion => exact sum_nonneg fun j _ => h0 j

theorem ground_add (s : Statistic) {e : ℕ → ℝ} (he : Monotone e) (u v : ℕ) :
    s.ground e u + s.ground e v ≤ s.ground e (u + v) := by
  cases s with
  | boson => exact (add_nsmul (e 0) u v).symm.le
  | fermion =>
    simp only [ground, sum_range_add]
    exact add_le_add_right (sum_le_sum fun j _ => he (Nat.le_add_left j u)) _

end

end Statistic

variable {I : Type*} (σ : I → Statistic)

/-- Independent mode choices for every species. -/
abbrev Config := ∀ i, (σ i).State

def counts (c : Config σ) : I → ℕ := fun i => (σ i).number (c i)

def filling (x : I → ℕ) : Config σ := fun i => (σ i).fill (x i)

@[simp] theorem counts_filling (x : I → ℕ) : counts σ (filling σ x) = x := by
  funext i
  exact (σ i).number_fill _

noncomputable section

variable [Fintype I] (e : I → ℕ → ℝ)

def energy (c : Config σ) : ℝ := ∑ i, (σ i).cost (e i) (c i)

def groundEnergy (x : I → ℕ) : ℝ := ∑ i, (σ i).ground (e i) (x i)

@[simp] theorem energy_filling (x : I → ℕ) :
    energy σ e (filling σ x) = groundEnergy σ e x :=
  sum_congr rfl fun i _ => (σ i).cost_fill _ _

theorem groundEnergy_le (he : ∀ i, Monotone (e i)) (c : Config σ) :
    groundEnergy σ e (counts σ c) ≤ energy σ e c :=
  sum_le_sum fun i _ => (σ i).ground_le (he i) (c i)

theorem groundEnergy_nonneg (h0 : ∀ i j, 0 ≤ e i j) (x : I → ℕ) :
    0 ≤ groundEnergy σ e x :=
  sum_nonneg fun i _ => (σ i).ground_nonneg (h0 i) _

theorem groundEnergy_add (he : ∀ i, Monotone (e i)) (x y : I → ℕ) :
    groundEnergy σ e x + groundEnergy σ e y ≤ groundEnergy σ e (x + y) := by
  unfold groundEnergy
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => (σ i).ground_add (he i) _ _

theorem groundEnergy_isLeast (he : ∀ i, Monotone (e i)) (x : I → ℕ) :
    IsLeast (energy σ e '' {c | counts σ c = x}) (groundEnergy σ e x) := by
  refine ⟨⟨filling σ x, counts_filling _ _, energy_filling _ _ _⟩, ?_⟩
  rintro _ ⟨c, hc, rfl⟩
  change counts σ c = x at hc
  rw [← hc]
  exact groundEnergy_le σ e he c

end

end Occupation
