module

public import Occupation.Sharp.Optimal

@[expose] public section

/-!
# Units uniform over paired fermion spectra at fixed weights

One spectrum obstructs every smaller LCM multiplier in the sharp family.
A different, elementary capacity profile can obstruct a unit which is
not a common multiple. The quantifier over profiles is essential here.
-/

namespace Occupation.Uniform

open Finset Filter Capacity

variable {I : Type*} [Fintype I]

/-- Both signs of a weight share the same energies. -/
def Paired (a : I → ℕ) (k : ℕ) : Prop :=
  ∀ e : I → ℕ → ℝ, (∀ i j, 0 < e i j) → (∀ i, Monotone (e i)) →
    (∀ i, Tendsto (e i) atTop atTop) →
    OnLattice (Free.raw (fun _ => .fermion) e (coefficient a)) k

def Factors (a : I → ℕ) (k : ℕ) : Prop :=
  ∀ f : I → ℤ → ℝ, (∀ i, StrongFactor (f i)) → OnLattice (convolution (coefficient a) f) k

variable {a : I → ℕ} {k : ℕ}

theorem Factors.paired (h : Factors a k) : Paired a k := by
  intro e h0 he _
  let σ := fun _ : I => Statistic.fermion
  have h0' := fun i j => (h0 i j).le
  have hf := Free.strong σ e h0' he
  exact (Free.reduction σ e _ h0' he).onLattice (convolution_attained _ _ hf) (h _ hf)

/-- Superadditivity propagates saturation of the charge lower bound to a
smaller sector. A capacity obstruction can therefore certify failure. -/
theorem fits_part (ha : ∀ i, 0 < a i) {c : I → ℕ} (h : OnLattice (model a c) k)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (ht : Fits a c ↑((m+n)*k)) :
    Fits a c ↑(m*k) := by
  by_contra hbad
  have h1 : (((↑(m*k) : ℤ) + 1 : ℤ) : ℝ) ≤ sInf (model a c ↑(m*k)) :=
    le_csInf (h.occupied m hm) fun _ hv => gap_of_not_fits ha c hbad hv
  have h2 : (↑(↑(n*k) : ℤ) : ℝ) ≤ sInf (model a c ↑(n*k)) := by
    apply le_csInf (h.occupied n hn)
    intro v hv
    obtain ⟨_, ⟨x, hx, rfl⟩, hle⟩ := (reduction ha c).lower _ v hv
    change total (coefficient a) x = ↑(n*k) at hx
    change (price a c x : ℝ) ≤ v at hle
    exact le_trans (Int.cast_le.mpr (hx.ge.trans (price_lower a c x))) hle
  have hi := (add_le_add h1 h2).trans (h.superadditive m n hm hn)
  rw [((least_iff_fits ha c _).mpr ht).csInf_eq, ← Int.cast_add, Nat.add_mul, Nat.cast_add] at hi
  have := Int.cast_le.mp hi
  omega

/-- Every weight must divide any unit valid across the whole paired class.
Only one tower needs a nonempty initial plateau for the counterexample. -/
theorem Paired.lcm_dvd (h : Paired a k) (ha : ∀ i, 0 < a i) : univ.lcm a ∣ k := by
  classical
  apply Finset.lcm_dvd
  intro i _
  by_cases ho : a i = 1
  · rw [ho]
    exact one_dvd _
  let c : I → ℕ := fun j => if j = i then k else 0
  have hn : 0 < a i - 1 := by have := ha i; omega
  have hL : OnLattice (model a c) k :=
    h (tower a c) (tower_positive ha c) (tower_mono a c) (tower_diverges a c)
  have htot : Fits a c ↑((1+(a i-1))*k) := by
    refine ⟨fun j => ↑(c j), ?_, fun j => ⟨Int.natCast_nonneg _, le_rfl⟩⟩
    rw [show 1+(a i-1) = a i by have := ha i; omega]
    simp [total, c, coefficient, apply_ite]
  have hfit := fits_part ha hL (by decide : 0 < 1) hn htot
  rw [one_mul] at hfit
  obtain ⟨x, hx, hb⟩ := hfit
  have hz (j : I) (hj : j ≠ i) : x j = 0 := by
    have := hb j
    simp [c, hj] at this
    omega
  rw [total, sum_eq_single_of_mem i (mem_univ _) (fun j _ hj => by rw [hz j hj, mul_zero])] at hx
  exact Int.natCast_dvd_natCast.mp ⟨x i, hx.symm⟩

/-- An exact classification of *all* uniform units at one weight table in
each cardinality. For units off the LCM progression the witness spectrum can
depend on the proposed unit. -/
theorem sharp_uniform (t : ℕ) (ht : 2 ≤ t) :
    ∃ a : Sharp.Species t → ℕ, Function.Injective a ∧ (∀ i, 0 < a i) ∧ a none = 1 ∧
      ∀ k : ℕ, (Paired a k ↔ ∃ M : ℕ, t ≤ M ∧ k = M * univ.lcm a) ∧
        (Factors a k ↔ ∃ M : ℕ, t ≤ M ∧ k = M * univ.lcm a) := by
  obtain ⟨F⟩ := Sharp.family_exists t ht
  refine ⟨F.weight, F.weight_injective, F.weight_pos, rfl, fun k => ?_⟩
  rw [F.lcm_weight ht]
  have necessary (h : Paired F.weight k) : ∃ M : ℕ, t ≤ M ∧ k = M * F.L := by
    have hd := h.lcm_dvd F.weight_pos
    rw [F.lcm_weight ht] at hd
    obtain ⟨M, hM⟩ := hd
    rw [Nat.mul_comm] at hM
    have hw : OnLattice F.tower.spectrum k :=
      h F.tower.energy F.tower.positive F.tower.monotone F.tower.diverges
    rw [hM] at hw
    exact ⟨M, (F.threshold ht M).mp hw, hM⟩
  have sufficient (h : ∃ M : ℕ, t ≤ M ∧ k = M * F.L) : Factors F.weight k := by
    obtain ⟨M, hm, rfl⟩ := h
    intro f hf
    let a := coefficient F.weight
    have ha : ∃ i, a i ≠ 0 := ⟨none, by simp [a, coefficient, Sharp.Family.weight]⟩
    have hc : max 1 (((charged a).image fun i => (a i).natAbs).card - 2) ≤ M := by
      rw [F.magnitude_set, card_image_of_injective _ F.weight_injective, card_univ, Sharp.card_species]
      omega
    have hw := weightedReduced_with a f ha hf hc
    rw [F.magnitude_set, ← Finset.lcm_eq_lcm_image, F.lcm_weight ht] at hw
    exact hw
  exact ⟨⟨necessary, fun h => (sufficient h).paired⟩, ⟨fun h => necessary h.paired, sufficient⟩⟩

end Occupation.Uniform
