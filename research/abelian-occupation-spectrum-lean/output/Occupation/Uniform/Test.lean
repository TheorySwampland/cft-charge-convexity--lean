module

public import Occupation.Uniform.Split
public import Occupation.Generate
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-!
# A finite test for the exact splitting condition

Use the cyclic group of order k to generate the submonoid of all labels
whose integer charge is divisible by k. Test only the positive labels in
that finite family. Subvectors are sought in the full ambient box, allowing
relations among kernel generators.
-/

namespace Occupation.Uniform

open Finset

section
variable {Γ : Type*} [AddCommMonoid Γ]

def residue (Q : Γ →+ ℤ) (k : ℕ) : Γ →+ ZMod k where
  toFun x := ↑(Q x)
  map_zero' := by simp
  map_add' x y := by simp

theorem residue_eq (Q : Γ →+ ℤ) (k : ℕ) (x : Γ) :
    residue Q k x = 0 ↔ (k : ℤ) ∣ Q x := ZMod.intCast_zmod_eq_zero_iff_dvd _ _

/-- The cardinal bound k is on the number of summands, with repetitions. -/
theorem bounded_iff [DecidableEq Γ] {s : Finset Γ} (hs : Generates s)
    (Q : Γ →+ ℤ) {k : ℕ} (hk : 0 < k) :
    SplitsAt Q k ↔ ∀ x ∈ Algorithm.sums s k,
      (k : ℤ) ∣ Q x → 0 < Q x → ∃ y z, y + z = x ∧ Q y = ↑k := by
  refine ⟨fun h x _ => h.2 x, fun h => ⟨hk, ?_⟩⟩
  intro x hd
  let _ : NeZero k := ⟨hk.ne'⟩
  let φ := residue Q k
  have hb : Algorithm.LengthBound s φ k := by
    simpa only [ZMod.card] using Algorithm.bound_finite s φ
  have hx : x ∈ AddSubmonoid.closure (Algorithm.impose s φ k : Set Γ) :=
    (Algorithm.mem_closure_impose hb x).mpr
      ⟨by rw [hs]; trivial, (residue_eq Q k x).mpr hd⟩
  clear hd
  induction hx using AddSubmonoid.closure_induction with
  | mem a ha =>
    obtain ⟨ha, hz⟩ := mem_filter.mp ha
    exact h a ha ((residue_eq Q k a).mp hz)
  | zero => simp
  | add a b _ _ ia ib =>
    intro hp
    rw [map_add] at hp
    by_cases ha : 0 < Q a
    · obtain ⟨y, z, he, hy⟩ := ia ha
      exact ⟨y, z+b, by rw [← add_assoc, he], hy⟩
    · obtain ⟨y, z, he, hy⟩ := ib (by omega)
      exact ⟨y, z+a, by rw [← add_assoc, he, add_comm], hy⟩

end

variable {I A : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A] [DecidableEq A]
variable (χ : (I → ℕ) →+ A) (Q : Kernel χ →+ ℤ)

/-- Look for an allowed subvector in the finite Cartesian product. -/
def inBox (k : ℕ) (x : Kernel χ) : Bool :=
  let b : Finset (I → ℕ) := Fintype.piFinset (fun i => range (x.val i + 1))
  decide ((b.filter (fun y =>
    (if h : χ y = 0 then decide (Q ⟨y, h⟩ = ↑k) else false) = true)).Nonempty)

theorem inBox_iff (k : ℕ) (x : Kernel χ) :
    inBox χ Q k x = true ↔ ∃ y z, y + z = x ∧ Q y = ↑k := by
  simp only [inBox, decide_eq_true_eq, filter_nonempty_iff]
  constructor
  · rintro ⟨y, hy, h⟩
    split at h
    next hc =>
      have hy' : y ≤ x.val := fun i => Nat.le_of_lt_succ (mem_range.mp (Fintype.mem_piFinset.mp hy i))
      obtain ⟨z, hz⟩ := complement (x := x) (y := ⟨y, hc⟩) hy'
      exact ⟨⟨y, hc⟩, z, hz, of_decide_eq_true h⟩
    next => contradiction
  · rintro ⟨y, z, rfl, hy⟩
    refine ⟨y.val, Fintype.mem_piFinset.mpr (fun i => mem_range.mpr ?_), ?_⟩
    · exact Nat.lt_succ_of_le (Nat.le_add_right _ _)
    · rw [dite_eq_left (show χ y.val = 0 from y.property), decide_eq_true_eq]
      exact hy

/-- A Boolean decision procedure for a candidate unit. The zero case is false. -/
def test (s : Finset (Kernel χ)) (k : ℕ) : Bool :=
  decide (0 < k ∧ ∀ x ∈ Algorithm.sums s k,
    (k : ℤ) ∣ Q x → 0 < Q x → inBox χ Q k x = true)

theorem test_iff {s : Finset (Kernel χ)} (hs : Generates s) (k : ℕ) :
    test χ Q s k = true ↔ SplitsAt Q k := by
  simp only [test, decide_eq_true_eq, inBox_iff]
  exact ⟨fun h => (bounded_iff hs Q h.1).mpr h.2, fun h => ⟨h.1, (bounded_iff hs Q h.1).mp h⟩⟩

end Occupation.Uniform
