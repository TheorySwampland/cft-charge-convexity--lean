module

public import Occupation.Mode
public import Mathlib.Algebra.Order.Group.Multiset
public import Mathlib.Data.Multiset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

/-!
# Finitely many basis configurations below each energy cut

This stronger discreteness assertion uses strictly positive and diverging
one-particle energies. Neither extra assumption is needed for the minimum.
-/

namespace Occupation

open Filter

namespace Statistic

/-- Forget the no-repetitions certificate on fermions. -/
def modes : (s : Statistic) → s.State → Multiset ℕ
  | .boson, x => x
  | .fermion, x => (x : Finset ℕ).val

theorem modes_injective (s : Statistic) : Function.Injective s.modes := by
  cases s with
  | boson => exact Function.injective_id
  | fermion => exact Finset.val_injective

theorem cost_eq (s : Statistic) (e : ℕ → ℝ) (x : s.State) :
    s.cost e x = ((s.modes x).map e).sum := by
  cases s <;> rfl

theorem cost_nonneg (s : Statistic) {e : ℕ → ℝ} (h0 : ∀ j, 0 ≤ e j) (x : s.State) :
    0 ≤ s.cost e x := by
  rw [cost_eq]
  apply Multiset.sum_nonneg
  intro y hy
  obtain ⟨j, -, rfl⟩ := Multiset.mem_map.mp hy
  exact h0 j

theorem finite_cutoff (s : Statistic) {e : ℕ → ℝ} (hp : 0 < e 0)
    (he : Monotone e) (ht : Tendsto e atTop atTop) (C : ℝ) :
    {x : s.State | s.cost e x ≤ C}.Finite := by
  obtain ⟨B, _, hB⟩ := exists_lt_of_tendsto_atTop ht 0 C
  obtain ⟨N, hN⟩ := exists_nat_gt (C / e 0)
  let cap : Multiset ℕ := N • (Finset.range B).val
  apply Set.Finite.of_injOn _ s.modes_injective.injOn (Multiset.finite_toSet cap.powerset)
  intro x hx
  change s.cost e x ≤ C at hx
  rw [cost_eq] at hx
  have hn : (s.modes x).card ≤ N := by
    have h := (boson_min he (s.modes x)).trans hx
    rw [nsmul_eq_mul] at h
    exact_mod_cast ((le_div_iff₀ hp).mpr h).trans hN.le
  have hs : s.modes x ⊆ (Finset.range B).val := by
    intro j hj
    have hnn : ∀ y ∈ (s.modes x).map e, 0 ≤ y := by
      intro y hy
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hy
      exact hp.le.trans (he (Nat.zero_le i))
    have hle := (Multiset.single_le_sum hnn (e j) (Multiset.mem_map.mpr ⟨j, hj, rfl⟩)).trans hx
    exact Finset.mem_range.mpr (lt_of_not_ge fun h => hB.not_ge ((he h).trans hle))
  exact Multiset.mem_powerset.mpr ((Multiset.le_card_smul_iff_subset.mpr hs).trans
    (nsmul_le_nsmul_left (by exact bot_le) hn))

end Statistic

/-- Under the stronger hypotheses of the motivating Fock model, the full
configuration basis has a finite energy cutoff, even before projection. -/
theorem finite_cutoff {I : Type*} [Fintype I] (σ : I → Statistic) (e : I → ℕ → ℝ)
    (hp : ∀ i, 0 < e i 0) (he : ∀ i, Monotone (e i)) (ht : ∀ i, Tendsto (e i) atTop atTop)
    (C : ℝ) : {c : Config σ | energy σ e c ≤ C}.Finite := by
  have hf := Set.Finite.pi' (t := fun i => {x : (σ i).State | (σ i).cost (e i) x ≤ C})
    (fun i => (σ i).finite_cutoff (hp i) (he i) (ht i) C)
  refine hf.subset ?_
  intro c hc i
  have h0 (j : I) (_ : j ∈ Finset.univ) : 0 ≤ (σ j).cost (e j) (c j) :=
    (σ j).cost_nonneg (fun k => (hp j).le.trans (he j (Nat.zero_le k))) _
  exact (Finset.single_le_sum h0 (Finset.mem_univ i)).trans hc

end Occupation
