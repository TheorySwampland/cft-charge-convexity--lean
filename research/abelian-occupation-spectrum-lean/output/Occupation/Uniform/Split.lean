module

public import Occupation.Constraint
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

/-!
# Splitting every individual label at a proposed unit

The test concerns a fixed charge map. The energies and particle statistics
can vary. It will suffice to test one block at a time, and the converse
will only need positive divergent fermionic energies.
-/

namespace Occupation

open Filter

variable {Γ : Type*} [AddCommMonoid Γ]

/-- Every positive-multiple label contains one summand of charge k. -/
def SplitsAt (Q : Γ →+ ℤ) (k : ℕ) : Prop :=
  0 < k ∧ ∀ x, (k : ℤ) ∣ Q x → 0 < Q x → ∃ y z, y + z = x ∧ Q y = ↑k

namespace SplitsAt

variable {Q : Γ →+ ℤ} {k : ℕ} (h : SplitsAt Q k)
include h

theorem occupied (hp : ∃ x, 0 < Q x) (n : ℕ) : ∃ y, Q y = ↑(n*k) := by
  obtain ⟨x, hx⟩ := hp
  have he : Q (k • x) = (k : ℤ) * Q x := by rw [map_nsmul, nsmul_eq_mul]
  obtain ⟨y, _, _, hy⟩ := h.2 (k • x) ⟨Q x, he⟩
    (he.symm ▸ mul_pos (Int.natCast_pos.mpr h.1) hx)
  exact ⟨n • y, by rw [map_nsmul, nsmul_eq_mul, hy, Nat.cast_mul]⟩

theorem split (m n : ℕ) (x : Γ) (hx : Q x = ↑((m+n)*k)) :
    ∃ y z, y + z = x ∧ Q y = ↑(m*k) ∧ Q z = ↑(n*k) := by
  induction m generalizing x with
  | zero => exact ⟨0, x, zero_add _, by simp, by simpa using hx⟩
  | succ m ih =>
    have hd : (k : ℤ) ∣ Q x := by
      rw [hx, Nat.cast_mul]
      exact dvd_mul_left _ _
    have hp : 0 < Q x := by rw [hx]; exact Int.natCast_pos.mpr (Nat.mul_pos (by omega) h.1)
    obtain ⟨a, b, hab, ha⟩ := h.2 x hd hp
    have hb : Q b = ↑((m+n)*k) := by
      rw [← hab, map_add, ha, show m.succ+n = (m+n).succ by omega,
        Nat.succ_mul, Nat.cast_add] at hx
      omega
    obtain ⟨y, z, hyz, hy, hz⟩ := ih b hb
    exact ⟨a + y, z, by rw [add_assoc, hyz, hab],
      by rw [map_add, ha, hy, Nat.succ_mul, Nat.cast_add, add_comm], hz⟩

theorem onLattice {s : Finset Γ} (hs : Generates s) (hp : ∃ x, 0 < Q x)
    (E : Γ → ℝ) (h0 : ∀ x, 0 ≤ E x) (he : ∀ x y, E x + E y ≤ E (x+y)) :
    OnLattice (levels Q E) k := by
  have hocc (n : ℕ) := (levels_nonempty Q E ↑(n*k)).mpr (h.occupied hp n)
  have hmin := label_attained hs Q E h0 he
  refine ⟨h.1, fun n _ => hocc n, ?_⟩
  intro m n _ _
  obtain ⟨x, hx, hv⟩ := (hmin _ (hocc (m+n))).1
  obtain ⟨y, z, hyz, hy, hz⟩ := h.split m n x hx
  rw [← hv, ← hyz]
  exact (add_le_add ((hmin _ (hocc m)).2 ⟨y, hy, rfl⟩)
    ((hmin _ (hocc n)).2 ⟨z, hz, rfl⟩)).trans (he y z)

end SplitsAt

namespace Uniform

variable {I A : Type*} [Fintype I] [AddCommGroup A]
variable (χ : (I → ℕ) →+ A) (Q : Kernel χ →+ ℤ)

/-- A unit works simultaneously for all statistics and admissible energies
at these constraints and this charge. -/
def AllModes (k : ℕ) : Prop :=
  ∀ (σ : I → Statistic) (e : I → ℕ → ℝ),
    (∀ i j, 0 ≤ e i j) → (∀ i, Monotone (e i)) → OnLattice (spectrum σ χ Q e) k

/-- Test only fermions with positive nondecreasing unbounded one-particle spectra. -/
def Fermions (k : ℕ) : Prop :=
  ∀ e : I → ℕ → ℝ, (∀ i j, 0 < e i j) → (∀ i, Monotone (e i)) →
    (∀ i, Tendsto (e i) atTop atTop) → OnLattice (spectrum (fun _ => .fermion) χ Q e) k

variable {χ Q} {k : ℕ}

theorem all_of_splits (hp : ∃ x, 0 < Q x) (h : SplitsAt Q k) : AllModes χ Q k := by
  obtain ⟨s, hs⟩ := kernel_generators χ
  intro σ e h0 he
  apply (spectrum_reduction σ χ Q e he).onLattice (labelEnergy_attained σ χ Q e h0 he)
  exact h.onLattice hs hp _ (fun x => groundEnergy_nonneg σ e h0 x.val)
    (fun x y => groundEnergy_add σ e he x.val y.val)

theorem AllModes.fermions (h : AllModes χ Q k) : Fermions χ Q k :=
  fun e h0 he _ => h _ e (fun i j => (h0 i j).le) he

omit [Fintype I] in
/-- An admissible subvector has an admissible complement, even for torsion targets. -/
theorem complement {x y : Kernel χ} (h : y.val ≤ x.val) :
    ∃ z : Kernel χ, y + z = x := by
  let v := fun i => x.val i - y.val i
  have hv : y.val + v = x.val := funext fun i => Nat.add_sub_of_le (h i)
  have hx : χ x.val = 0 := x.property
  have hy : χ y.val = 0 := y.property
  rw [← hv, map_add, hy, zero_add] at hx
  exact ⟨⟨v, hx⟩, Subtype.ext hv⟩

end Uniform

end Occupation
