module

public import Occupation.Effective
public import Occupation.Convolution
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Checks on concrete integral data

The verification of the mixed four-species example gives a small generator
certificate in addition to the general enumeration algorithm.
-/

namespace Occupation.Example

open Finset

/-- The first two species have the same positive charge but different labels. -/
def signed : (Fin 5 → ℕ) →+ ℤ where
  toFun x := 2 * (x 0 : ℤ) + 2 * x 1 - 3 * x 3 + 3 * x 4
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply, Nat.cast_add]; ring

theorem repeats_and_signs :
    (particle (0 : Fin 5) ≠ particle 1) ∧ signed (particle 0) = 2 ∧
    signed (particle 1) = 2 ∧ signed (particle 2) = 0 ∧ signed (particle 3) = -3 ∧
    weights signed (particles (Fin 5)) = {2, 3} ∧
    chargeUnit (weights signed (particles (Fin 5))) = 6 ∧
    productUnit (![2, 2, 0, -3, 3] : Fin 5 → ℤ) = 18 := by
  decide

theorem repeated_lattice (E : (Fin 5 → ℕ) → ℝ) (h0 : ∀ x, 0 ≤ E x)
    (he : ∀ x y, E x + E y ≤ E (x + y)) :
    OnLattice (levels signed E) 6 := by
  have hw : chargeUnit (weights signed (particles (Fin 5))) = 6 :=
    repeats_and_signs.2.2.2.2.2.2.1
  rw [← hw]
  exact label_onLattice generates_particles signed ⟨particle 0, by decide⟩ E h0 he

/-! A genuine finite torsion constraint. -/

def parity : (Fin 1 → ℕ) →+ ZMod 2 × (Fin 0 → ℤ) where
  toFun x := (x 0, 0)
  map_zero' := by simp
  map_add' x y := by simp

def evenCharge : Kernel parity →+ ℤ where
  toFun x := x.val 0
  map_zero' := by simp
  map_add' x y := by simp

theorem parity_occupied : ∃ x, 0 < evenCharge x :=
  ⟨⟨![2], by change parity ![2] = 0; decide⟩, by decide⟩

theorem parity_spectrum (s : Fin 1 → Statistic) (e : Fin 1 → ℕ → ℝ)
    (h0 : ∀ i j, 0 ≤ e i j) (he : ∀ i, Monotone (e i)) :
    OnLattice (spectrum s parity evenCharge e) (Algorithm.computedUnit parity evenCharge) :=
  (Algorithm.effectiveSpectrum parity s evenCharge e h0 he parity_occupied).2

/-! The normalization example of the independent review. -/

abbrev Vector := Fin 4 → ℕ

def mixed : Fin 4 → Statistic := ![.boson, .boson, .fermion, .fermion]

def balance (x : Vector) : ℤ := (x 0 : ℤ) - x 1 + x 2 - x 3

def twice (x : Vector) : ℤ := (x 0 : ℤ) - x 1 - x 2 + x 3

def neutral : Vector →+ ℤ where
  toFun := balance
  map_zero' := by simp [balance]
  map_add' x y := by simp only [balance, Pi.add_apply, Nat.cast_add]; omega

/-- The same single integer row, packed for numerical enumeration. -/
def packed : Vector →+ ZMod 1 × (Fin 1 → ℤ) where
  toFun x := (0, fun _ => neutral x)
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

theorem single_particle :
    ∀ i : Fin 4, neutral (particle i) ≠ 0 ∧ ¬ ∃ q : ℤ, twice (particle i) = 2 * q := by
  intro i
  fin_cases i <;> norm_num [neutral, balance, twice, particle] <;> omega

def observed (P : AddSubmonoid Vector) : P →+ ℤ where
  toFun x := (x.val 0 : ℤ) - x.val 1
  map_zero' := by simp
  map_add' x y := by simp; ring

theorem normalization (P : AddSubmonoid Vector) (hP : ∀ x, x ∈ P ↔ balance x = 0)
    (x : P) : twice x.val = 2 * observed P x := by
  have h := (hP _).mp x.property
  change twice x.val = 2 * ((x.val 0 : ℤ) - x.val 1)
  unfold balance at h
  unfold twice
  omega

def plus : Vector := ![1, 0, 0, 1]
def minus : Vector := ![0, 1, 1, 0]
def scalarPair : Vector := ![1, 1, 0, 0]
def spinorPair : Vector := ![0, 0, 1, 1]

theorem plus_realized :
    ∃ c : Config mixed, counts mixed c = plus ∧
      ∃ h : neutral (counts mixed c) = 0, observed (Kernel neutral) ⟨counts mixed c, h⟩ = 1 := by
  refine ⟨filling mixed plus, counts_filling _ _, ?_⟩
  simp only [counts_filling]
  exact ⟨by decide, rfl⟩

/-- Four pairs generate the entire neutral monoid. This proof does not
enumerate trial charges or truncate the mode index. -/
theorem mixed_certificate (P : AddSubmonoid Vector) (hP : ∀ x, x ∈ P ↔ balance x = 0) :
    (∃ x, 0 < observed P x) ∧
    ∃ s : Finset P, Generates s ∧ weights (observed P) s = {1} := by
  let a : P := ⟨scalarPair, (hP _).mpr (by decide)⟩
  let b : P := ⟨spinorPair, (hP _).mpr (by decide)⟩
  let p : P := ⟨plus, (hP _).mpr (by decide)⟩
  let n : P := ⟨minus, (hP _).mpr (by decide)⟩
  let s : Finset P := {a, b, p, n}
  have ha : observed P a = 0 := rfl
  have hb : observed P b = 0 := rfl
  have hp : observed P p = 1 := rfl
  have hn : observed P n = -1 := rfl
  refine ⟨⟨p, by rw [hp]; decide⟩, s, ?_, ?_⟩
  · apply top_unique
    intro x _
    have h := (hP _).mp x.property
    unfold balance at h
    have he : x = (min (x.val 0) (x.val 1)) • a + (min (x.val 2) (x.val 3)) • b +
        (x.val 0 - x.val 1) • p + (x.val 1 - x.val 0) • n := by
      apply Subtype.ext
      funext i
      fin_cases i <;> simp [a, b, p, n, scalarPair, spinorPair, plus, minus] <;> omega
    have hm (y : P) (hy : y ∈ s) (k : ℕ) : k • y ∈ AddSubmonoid.closure (s : Set P) :=
      AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure hy) _
    rw [he]
    exact AddSubmonoid.add_mem _ (AddSubmonoid.add_mem _ (AddSubmonoid.add_mem _
      (hm a (by simp [s]) _) (hm b (by simp [s]) _)) (hm p (by simp [s]) _))
      (hm n (by simp [s]) _)
  · simp [weights, s, ha, hb, hp, hn]
    decide

theorem mixed_all (e : Fin 4 → ℕ → ℝ) (h0 : ∀ i j, 0 ≤ e i j) (he : ∀ i, Monotone (e i)) :
    OnLattice (spectrum mixed neutral (observed (Kernel neutral)) e) 1 := by
  obtain ⟨hp, s, hs, hw⟩ := mixed_certificate (Kernel neutral) (fun _ => Iff.rfl)
  have hl := spectrum_onLattice mixed neutral _ e h0 he hp hs
  rw [hw, show chargeUnit {1} = 1 by decide] at hl
  exact hl

end Occupation.Example
