module

public import Occupation.Uniform.Test
public import Occupation.Uniform.Barrier
public import Occupation.Effective

@[expose] public section

/-!
# Computing the least unit uniform over all allowed energies and statistics

All computations take place on finite data. For a failed positive candidate,
the list of obstructions provides a finite table of occupation counts for
an explicit divergent fermion spectrum which rejects that candidate.
-/

namespace Occupation.Uniform

open Finset

variable {I A : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A] [DecidableEq A]
variable (χ : (I → ℕ) →+ A) (Q : Kernel χ →+ ℤ)

/-- Every listed vector supplies a counterexample by the barrier construction. -/
def obstructions (s : Finset (Kernel χ)) (k : ℕ) : Finset (Kernel χ) :=
  (Algorithm.sums s k).filter fun x =>
    (k : ℤ) ∣ Q x ∧ 0 < Q x ∧ inBox χ Q k x = false

theorem obstruction_iff (s : Finset (Kernel χ)) {k : ℕ} (hk : 0 < k) :
    (obstructions χ Q s k).Nonempty ↔ test χ Q s k = false := by
  simp [obstructions, Finset.Nonempty, test, hk]

theorem obstruction_fails {s : Finset (Kernel χ)} {k : ℕ} {x : Kernel χ}
    (hx : x ∈ obstructions χ Q s k) :
    ¬ OnLattice (spectrum (fun _ => .fermion) χ Q (barrier x.val).energy) k := by
  intro h
  obtain ⟨_, hd, hp, hb⟩ := mem_filter.mp hx
  have ht := (inBox_iff χ Q k x).mpr (split_of_barrier x hd hp h)
  rw [hb] at ht
  contradiction

theorem test_all {s : Finset (Kernel χ)} (hs : Generates s) (hp : ∃ x, 0 < Q x) (k : ℕ) :
    test χ Q s k = true ↔ AllModes χ Q k :=
  (test_iff χ Q hs k).trans (all_iff_splits hp).symm

/-- The set consists of the proved upper bound and every strictly smaller
candidate that passed the finite test. It is populated without a choice. -/
def candidates (s : Finset (Kernel χ)) : Finset ℕ :=
  let u := chargeUnit (weights Q s)
  insert u ((range u).filter fun k => test χ Q s k = true)

def leastUnit (s : Finset (Kernel χ)) : ℕ :=
  (candidates χ Q s).min' ⟨chargeUnit (weights Q s), mem_insert_self _ _⟩

theorem leastUnit_spec {s : Finset (Kernel χ)} (hs : Generates s) (hp : ∃ x, 0 < Q x) :
    IsLeast {k | AllModes χ Q k} (leastUnit χ Q s) := by
  let u := chargeUnit (weights Q s)
  have hu : AllModes χ Q u := fun σ e h0 he => spectrum_onLattice σ χ Q e h0 he hp hs
  constructor
  · have h : leastUnit χ Q s ∈ candidates χ Q s := min'_mem _ _
    rcases mem_insert.mp h with hu' | hsmall
    · rw [hu']
      exact hu
    · exact (test_all χ Q hs hp _).mp (mem_filter.mp hsmall).2
  · intro k hk
    by_cases hku : k < u
    · have h : k ∈ candidates χ Q s :=
        mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr hku, (test_all χ Q hs hp _).mpr hk⟩)
      exact min'_le _ _ h
    · have h : u ∈ candidates χ Q s := mem_insert_self _ _
      exact (min'_le _ _ h).trans (le_of_not_gt hku)

/-- Changing the generating set can change the cost of the search but cannot
affect the answer. All subvector tests take place in the full kernel. -/
theorem leastUnit_eq {s t : Finset (Kernel χ)} (hs : Generates s) (ht : Generates t)
    (hp : ∃ x, 0 < Q x) : leastUnit χ Q s = leastUnit χ Q t :=
  (leastUnit_spec χ Q hs hp).unique (leastUnit_spec χ Q ht hp)

end Occupation.Uniform

namespace Occupation.Algorithm

variable {I T : Type*} [Fintype I] [DecidableEq I] [AddCommGroup T] [Fintype T]
  [DecidableEq T] {d : ℕ}
variable (χ : (I → ℕ) →+ T × (Fin d → ℤ)) (Q : Kernel χ →+ ℤ)

/-- No generating family is needed as input to the executable optimum. -/
def optimalUnit : ℕ := Uniform.leastUnit χ Q (generators χ)

/-- The fixed data are χ and Q. Both sets allow varying all single-particle
energies within their respective hypotheses. Neither set fixes a spectrum. -/
theorem optimalUnit_spec (hp : ∃ x, 0 < Q x) :
    IsLeast {k | Uniform.AllModes χ Q k} (optimalUnit χ Q) ∧
    IsLeast {k | Uniform.Fermions χ Q k} (optimalUnit χ Q) := by
  have h := Uniform.leastUnit_spec χ Q (generates χ) hp
  refine ⟨h, ?_⟩
  rw [show {k | Uniform.Fermions χ Q k} = {k | Uniform.AllModes χ Q k} from
    Set.ext fun _ => (Uniform.all_iff_fermions hp).symm]
  exact h

end Occupation.Algorithm
