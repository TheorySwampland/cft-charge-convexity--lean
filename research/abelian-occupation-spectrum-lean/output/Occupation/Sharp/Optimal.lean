module

public import Occupation.Sharp.Minimum
public import Occupation.Absolute

@[expose] public section

/-!
# A sharp multiplier for genuine fermionic spectra and signed convolutions

The same tower family works for all multiplier tests in a given cardinality.
The equivalence concerns units M times the least common multiple. It does not
classify units outside this progression.
-/

namespace Occupation.Sharp

open Finset Filter

theorem card_species (t : ℕ) : Fintype.card (Species t) = t + 2 := by
  simp [Species, Index]

/-- The largest multiple of M strictly below t lies in the first window,
and twice that multiple lies in the second window. -/
theorem quotient_window {M t : ℕ} (hM : 0 < M) (hMt : M < t) :
    let n := (t-1) / M
    0 < n ∧ 0 < n * M ∧ n * M < t ∧ t ≤ 2 * (n * M) := by
  let n := (t-1) / M
  have hn : 0 < n := Nat.div_pos (by omega) hM
  have hp : M ≤ n * M := Nat.le_mul_of_pos_left M hn
  have hlo : n * M ≤ t-1 := Nat.div_mul_le_self _ _
  have hhi : t-1 < M * (n+1) := Nat.lt_mul_div_succ _ hM
  rw [Nat.mul_succ, Nat.mul_comm M n] at hhi
  have hu : n * M < t := by omega
  have h2 : t ≤ 2 * (n * M) := by omega
  exact ⟨hn, hM.trans_le hp, hu, h2⟩

namespace Family

variable {t : ℕ} (F : Family t)

/-- The defect is independent of u throughout the overlap of the two windows. -/
theorem defect (ht : 2 ≤ t) {u : ℕ} (hu : 0 < u) (hut : u < t) (h2 : t ≤ 2 * u) :
    sInf (F.tower.spectrum ↑(2*u * F.L)) + (↑((t-2) * F.d none + 2) : ℝ) =
      sInf (F.tower.spectrum ↑(u * F.L)) + sInf (F.tower.spectrum ↑(u * F.L)) := by
  have he := F.second_minimum (B := 2*u-t) (by omega)
  rw [show t + (2*u-t) = 2*u by omega] at he
  rw [he, F.first_minimum hu hut, ← Nat.cast_add, ← Nat.cast_add]
  have hd : (2*u-t + (t-2)) * F.d none = (u-1 + (u-1)) * F.d none := by
    congr 1
    omega
  rw [Nat.add_mul, Nat.add_mul] at hd
  rw [show 2*u * F.L = u * F.L + u * F.L by ring, Nat.mul_add]
  exact congrArg (Nat.cast (R := ℝ)) (by omega)

/-- A specific strict violation at n = floor((t-1)/M). All sectors are
occupied and the losses come from one fixed tower, independent of M. -/
theorem violates (ht : 2 ≤ t) {M : ℕ} (hM : 0 < M) (hMt : M < t) :
    let n := (t-1) / M
    0 < n ∧ sInf (F.tower.spectrum ↑((n+n) * (M * F.L))) <
      sInf (F.tower.spectrum ↑(n * (M * F.L))) + sInf (F.tower.spectrum ↑(n * (M * F.L))) := by
  let n := (t-1) / M
  obtain ⟨hn, hu, hut, h2⟩ := quotient_window hM hMt
  refine ⟨hn, ?_⟩
  have hd := F.defect ht hu hut h2
  rw [show (n+n) * (M * F.L) = 2 * (n*M) * F.L by ring, ← Nat.mul_assoc n M F.L, ← hd]
  exact lt_add_of_pos_right _ (Nat.cast_pos.mpr (by omega))

theorem magnitude_set :
    ((charged (Capacity.coefficient F.weight)).image
      fun i => (Capacity.coefficient F.weight i).natAbs) = univ.image F.weight := by
  have hc : charged (Capacity.coefficient F.weight) = univ := by
    ext i
    simp [charged, Capacity.coefficient, (F.weight_pos i).ne']
  rw [hc]
  simp only [Capacity.coefficient, Int.natAbs_natCast]

/-- Every multiplier at least t works by the general upper bound. -/
theorem works (ht : 2 ≤ t) {M : ℕ} (hm : t ≤ M) :
    OnLattice F.tower.spectrum (M * F.L) := by
  let a := Capacity.coefficient F.weight
  let σ := fun _ : Species t => Statistic.fermion
  have ha : ∃ i, a i ≠ 0 := ⟨none, by simp [a, Capacity.coefficient, weight]⟩
  have h0 := fun i j => (F.tower.positive i j).le
  have hf := Free.strong σ F.tower.energy h0 F.tower.monotone
  have hc : max 1 (((charged a).image fun i => (a i).natAbs).card - 2) ≤ M := by
    rw [F.magnitude_set, card_image_of_injective _ F.weight_injective, card_univ, card_species]
    omega
  have h := weightedReduced_with a _ ha hf hc
  rw [F.magnitude_set, ← Finset.lcm_eq_lcm_image, F.lcm_weight ht] at h
  exact (Free.reduction σ F.tower.energy a h0 F.tower.monotone).onLattice
    (convolution_attained a _ hf) h

theorem threshold (ht : 2 ≤ t) (M : ℕ) :
    OnLattice F.tower.spectrum (M * F.L) ↔ t ≤ M := by
  refine ⟨fun h => ?_, F.works ht⟩
  by_contra! hMt
  have hp : 0 < M := Nat.pos_of_ne_zero fun he => h.positive.ne' (by rw [he, zero_mul])
  obtain ⟨hn, hlt⟩ := F.violates ht hp hMt
  exact hlt.not_ge (h.superadditive _ _ hn hn)

end Family

/-- For each t ≥ 2 there are t+2 distinct weights including one, with
positive nondecreasing divergent fermionic mode energies. The raw spectrum
and the signed convolution both have *exactly* the LCM multipliers M ≥ t.
The violating pair for each smaller positive M is exhibited explicitly. -/
theorem sharp_multiplier (t : ℕ) (ht : 2 ≤ t) :
    ∃ (a : Species t → ℕ) (e : Species t → ℕ → ℝ),
      Function.Injective a ∧ (∀ i, 0 < a i) ∧ a none = 1 ∧
      (∀ i j, 0 < e i j) ∧ (∀ i, Monotone (e i)) ∧ (∀ i, Tendsto (e i) atTop atTop) ∧
      let L := univ.lcm a
      let S := Free.raw (fun _ => .fermion) e (Capacity.coefficient a)
      let f := Free.factor (fun _ => .fermion) e
      let C := convolution (Capacity.coefficient a) f
      (∀ q : ℤ, (S q).Nonempty) ∧ Attained S ∧ (∀ i, StrongFactor (f i)) ∧
      (∀ q : ℤ, sInf (S q) = sInf (C q)) ∧
      (∀ M : ℕ, OnLattice S (M * L) ↔ t ≤ M) ∧
      (∀ M : ℕ, OnLattice C (M * L) ↔ t ≤ M) ∧
      ∀ M : ℕ, 0 < M → M < t →
        let n := (t-1) / M
        0 < n ∧ sInf (S ↑((n+n) * (M * L))) <
          sInf (S ↑(n * (M * L))) + sInf (S ↑(n * (M * L))) := by
  obtain ⟨F⟩ := family_exists t ht
  refine ⟨F.weight, F.tower.energy, F.weight_injective, F.weight_pos, rfl,
    F.tower.positive, F.tower.monotone, F.tower.diverges, ?_⟩
  let a := Capacity.coefficient F.weight
  let σ := fun _ : Species t => Statistic.fermion
  have h0 := fun i j => (F.tower.positive i j).le
  have hf := Free.strong σ F.tower.energy h0 F.tower.monotone
  have hr := Free.reduction σ F.tower.energy a h0 F.tower.monotone
  have he := hr.inf_eq (convolution_attained a _ hf)
  dsimp only
  rw [F.lcm_weight ht]
  refine ⟨F.occupied, F.attained, hf, he, F.threshold ht, ?_, fun _ hM hMt => F.violates ht hM hMt⟩
  intro M
  rw [← F.threshold ht M]
  refine ⟨hr.onLattice (convolution_attained a _ hf), fun h => ?_⟩
  refine ⟨h.positive, fun n hn => (hr.nonempty_iff _).mp (h.occupied n hn), ?_⟩
  intro m n hm hn
  rw [← he, ← he, ← he]
  exact h.superadditive m n hm hn

end Occupation.Sharp
