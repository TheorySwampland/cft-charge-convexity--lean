module

public import Occupation.Residue
public import Occupation.Constraint
public import Occupation.Free

@[expose] public section

/-!
# A second charge unit using all nonzero magnitudes

The original rule only uses *positive* generator values. The present rule
includes the magnitudes of negative-only charges. It can decrease the
multiplier when the weight set is symmetric. Both formulas remain valid.
-/

namespace Occupation

open Finset

variable {Γ : Type*} [AddCommMonoid Γ]

def magnitudes (Q : Γ →+ ℤ) (s : Finset Γ) : Finset ℕ :=
  (s.image fun g => (Q g).natAbs).erase 0

def absoluteUnit (W : Finset ℕ) : ℕ := max 1 (W.card - 2) * W.lcm id

lemma mem_magnitudes {s : Finset Γ} {Q : Γ →+ ℤ} {g : Γ}
    (hg : g ∈ s) (h : Q g ≠ 0) : (Q g).natAbs ∈ magnitudes Q s :=
  mem_erase.mpr ⟨by omega, mem_image_of_mem _ hg⟩

/-- Extract successive positive blocks by decomposing the remaining label.
The labels need no cancellation or ordering. -/
theorem split_absolute {s : Finset Γ} (hs : Generates s) (Q : Γ →+ ℤ)
    {L t : ℕ} (hL : 0 < L) (hdiv : ∀ w ∈ magnitudes Q s, w ∣ L)
    (hr : (magnitudes Q s).card ≤ t + 2) (d : ℕ) (x : Γ) (hx : Q x = ↑((d + t) * L)) :
    ∃ y z, y + z = x ∧ Q y = ↑(d * L) ∧ Q z = ↑(t * L) := by
  induction d generalizing x with
  | zero => exact ⟨0, x, zero_add _, by simp, by simpa using hx⟩
  | succ d ih =>
    obtain ⟨r, a, ha, he⟩ := sum_of_mem_closure (s := s) (x := x) (by rw [hs]; trivial)
    have hsum : ∑ i, Q (a i) = ↑((d + 1 + t) * L) := by rw [← map_sum, he, hx]
    obtain ⟨u, -, -, hu⟩ := extract_absolute univ (fun i => Q (a i)) (magnitudes Q s)
      (notMem_erase _ _) (fun i _ h => mem_magnitudes (ha i) h) hL hdiv
      (t := d+1+t) (by omega) (by omega) hsum
    let b := ∑ i ∈ u, a i
    let c := ∑ i ∈ uᶜ, a i
    have hbc : b + c = x := (sum_add_sum_compl _ a).trans he
    have hb : Q b = (L : ℤ) := by unfold b; rw [map_sum, hu]
    have hc : Q c = ↑((d + t) * L) := by
      have h := congrArg Q hbc
      rw [map_add, hb, hx, show d.succ + t = (d + t).succ by omega, Nat.succ_mul,
        Nat.cast_add] at h
      omega
    obtain ⟨y, z, hyz, hy, hz⟩ := ih c hc
    exact ⟨b + y, z, by rw [add_assoc, hyz, hbc],
      by rw [map_add, hb, hy, Nat.succ_mul, Nat.cast_add, add_comm], hz⟩

/-- Every sufficiently large multiplier works, including multipliers which
are not divisible by the smallest one supplied by this bound. -/
theorem absolute_onLattice_with {s : Finset Γ} (hs : Generates s) (Q : Γ →+ ℤ)
    (hp : ∃ x, 0 < Q x) (E : Γ → ℝ) (h0 : ∀ x, 0 ≤ E x)
    (hadd : ∀ x y, E x + E y ≤ E (x + y)) {M : ℕ}
    (hm : max 1 ((magnitudes Q s).card - 2) ≤ M) :
    OnLattice (levels Q E) (M * (magnitudes Q s).lcm id) := by
  let W := magnitudes Q s
  let L := W.lcm id
  change max 1 (W.card - 2) ≤ M at hm
  have hM : 0 < M := by omega
  have hL : 0 < L := lcm_pos (show 0 ∉ W from notMem_erase _ _)
  have hd (w : ℕ) (hw : w ∈ W) : w ∣ L := Finset.dvd_lcm (f := id) hw
  obtain ⟨g, hg, hq⟩ := hs.positive Q hp
  have hocc (n : ℕ) : (levels Q E ↑(n * (M * L))).Nonempty := by
    have hdiv : (Q g).natAbs ∣ n * (M * L) :=
      dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (hd _ (mem_magnitudes hg hq.ne')) _) _
    obtain ⟨j, hj⟩ := hdiv
    refine (levels_nonempty _ _ _).mpr ⟨j • g, ?_⟩
    rw [map_nsmul, nsmul_eq_mul, hj, Nat.cast_mul,
      show ((Q g).natAbs : ℤ) = Q g by omega, mul_comm]
  have hmin := label_attained hs Q E h0 hadd
  change OnLattice _ (M * L)
  refine ⟨Nat.mul_pos hM hL, fun n _ => hocc n, ?_⟩
  intro m n _ hn
  obtain ⟨x, hx, hv⟩ := (hmin _ (hocc (m + n))).1
  have hr : W.card ≤ n * M + 2 := by
    have h := Nat.le_mul_of_pos_left M hn
    omega
  have hq' : Q x = ↑((m * M + n * M) * L) := by
    rw [← Nat.add_mul, Nat.mul_assoc]
    exact hx
  obtain ⟨y, z, he, hy, hz⟩ := split_absolute hs Q hL hd hr (m*M) x hq'
  rw [Nat.mul_assoc] at hy hz
  rw [← hv, ← he]
  exact (add_le_add ((hmin _ (hocc m)).2 ⟨y, hy, rfl⟩)
    ((hmin _ (hocc n)).2 ⟨z, hz, rfl⟩)).trans (hadd y z)

/-- A second sufficient formula depending on all nonzero absolute generator charges. -/
theorem absolute_onLattice {s : Finset Γ} (hs : Generates s) (Q : Γ →+ ℤ)
    (hp : ∃ x, 0 < Q x) (E : Γ → ℝ) (h0 : ∀ x, 0 ≤ E x)
    (hadd : ∀ x y, E x + E y ≤ E (x + y)) :
    OnLattice (levels Q E) (absoluteUnit (magnitudes Q s)) :=
  absolute_onLattice_with hs Q hp E h0 hadd le_rfl

section
variable {I A : Type*} [Fintype I] [AddCommGroup A]

theorem spectrum_absolute (σ : I → Statistic) (χ : (I → ℕ) →+ A)
    (Q : Kernel χ →+ ℤ) (e : I → ℕ → ℝ)
    (h0 : ∀ i j, 0 ≤ e i j) (he : ∀ i, Monotone (e i))
    (hp : ∃ x, 0 < Q x) {s : Finset (Kernel χ)} (hs : Generates s) :
    OnLattice (spectrum σ χ Q e) (absoluteUnit (magnitudes Q s)) := by
  apply (spectrum_reduction σ χ Q e he).onLattice (labelEnergy_attained σ χ Q e h0 he)
  exact absolute_onLattice hs Q hp _ (fun x => groundEnergy_nonneg σ e h0 x.val)
    (fun x y => groundEnergy_add σ e he x.val y.val)

theorem Pair.magnitudes_eq [DecidableEq I] (a : I → ℤ) :
    magnitudes (Pair.charge a) (particles (I ⊕ I)) =
      (charged a).image (fun i => (a i).natAbs) := by
  ext w
  constructor
  · intro hw
    obtain ⟨hw0, hw'⟩ := mem_erase.mp hw
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hw'
    obtain ⟨i, -, rfl⟩ := mem_image.mp hp
    cases i with
    | inl i =>
      rw [Pair.charge_left] at hw0 ⊢
      exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, by omega⟩, rfl⟩
    | inr i =>
      rw [Pair.charge_right, Int.natAbs_neg] at hw0 ⊢
      exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, by omega⟩, rfl⟩
  · intro hw
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hw
    have hn := (mem_filter.mp hi).2
    exact mem_erase.mpr ⟨by omega, mem_image.mpr ⟨particle (.inl i),
      mem_image_of_mem _ (mem_univ _), by rw [Pair.charge_left]⟩⟩

def reducedUnit (a : I → ℤ) : ℕ :=
  absoluteUnit ((charged a).image fun i => (a i).natAbs)

/-- All multipliers at least the magnitude bound work for the signed convolution. -/
theorem weightedReduced_with (a : I → ℤ) (f : I → ℤ → ℝ) (ha : ∃ i, a i ≠ 0)
    (hf : ∀ i, StrongFactor (f i)) {M : ℕ}
    (hm : max 1 (((charged a).image fun i => (a i).natAbs).card - 2) ≤ M) :
    OnLattice (convolution a f) (M * ((charged a).image fun i => (a i).natAbs).lcm id) := by
  classical
  rw [← Pair.magnitudes_eq] at hm
  have h := absolute_onLattice_with generates_particles (Pair.charge a) (Pair.positive ha)
    (Pair.cost f) (Pair.cost_nonneg hf) (Pair.cost_add hf) hm
  rw [Pair.magnitudes_eq] at h
  refine ⟨h.positive, fun n hn => ((Pair.reduction a hf).nonempty_iff _).mp (h.occupied n hn), ?_⟩
  intro m n hm hn
  simp only [convolution_inf_eq a f hf]
  exact h.superadditive m n hm hn

/-- The improved convention counts distinct nonzero magnitudes, even for
signed allocations. The factor-count formula remains available separately. -/
theorem weightedReduced (a : I → ℤ) (f : I → ℤ → ℝ) (ha : ∃ i, a i ≠ 0)
    (hf : ∀ i, StrongFactor (f i)) :
    OnLattice (convolution a f) (reducedUnit a) :=
  weightedReduced_with a f ha hf le_rfl

theorem Free.reduced (σ : I → Statistic) (e : I → ℕ → ℝ) (a : I → ℤ)
    (ha : ∃ i, a i ≠ 0) (h0 : ∀ i j, 0 ≤ e i j) (he : ∀ i, Monotone (e i)) :
    OnLattice (Free.raw σ e a) (reducedUnit a) :=
  (Free.reduction σ e a h0 he).onLattice
    (convolution_attained a _ (Free.strong σ e h0 he))
    (weightedReduced a _ ha (Free.strong σ e h0 he))

end

end Occupation
