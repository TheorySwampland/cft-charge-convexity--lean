module

public import Occupation.Label
public import Occupation.Mode
public import Mathlib.Algebra.Order.Pi
public import Mathlib.Algebra.Order.Group.Nat

@[expose] public section

/-!
# Abelian charge constraints

The conserved integral charge is defined only on the kernel. No extension
to all one-particle states and no torsion-freeness of the target are assumed.
-/

namespace Occupation

variable {I A : Type*} [AddCommGroup A]

/-- The additive monoid of admissible occupation vectors. -/
abbrev Kernel (χ : (I → ℕ) →+ A) := AddMonoidHom.mker χ

theorem kernel_fg [Finite I] (χ : (I → ℕ) →+ A) : (Kernel χ).FG := by
  apply AddSubmonoid.fg_of_subtractive
  intro x hx y hxy
  change χ x = 0 at hx
  change χ (x + y) = 0 at hxy
  change χ y = 0
  rwa [map_add, hx, zero_add] at hxy

theorem kernel_generators [Finite I] (χ : (I → ℕ) →+ A) :
    ∃ s : Finset (Kernel χ), Generates s :=
  AddMonoid.isAddFG_iff.mp (kernel_fg χ)

/-- The state type is made from actual mode choices, not just counts. -/
abbrev Allowed (σ : I → Statistic) (χ : (I → ℕ) →+ A) :=
  {c : Config σ // χ (counts σ c) = 0}

variable (σ : I → Statistic) (χ : (I → ℕ) →+ A)

def label (c : Allowed σ χ) : Kernel χ := ⟨counts σ c.val, c.property⟩

def realize (x : Kernel χ) : Allowed σ χ :=
  ⟨filling σ x.val, by rw [counts_filling]; exact x.property⟩

@[simp] theorem label_realize (x : Kernel χ) : label σ χ (realize σ χ x) = x :=
  Subtype.ext (counts_filling _ _)

noncomputable section

variable [Fintype I] (Q : Kernel χ →+ ℤ) (e : I → ℕ → ℝ)

/-- The raw spectrum minimizes over all allowed configurations in the charge fiber. -/
def spectrum : ℤ → Set ℝ :=
  levels (fun c : Allowed σ χ => Q (label σ χ c)) (fun c => energy σ e c.val)

/-- The cost of the lowest filling of each admissible label. -/
def labelEnergy (x : Kernel χ) : ℝ := groundEnergy σ e x.val

/-- Written without a subtype for auditing the exact sector and the raw configurations. -/
theorem mem_spectrum {q : ℤ} {v : ℝ} :
    v ∈ spectrum σ χ Q e q ↔
    ∃ c : Config σ, ∃ h : χ (counts σ c) = 0,
      Q ⟨counts σ c, h⟩ = q ∧ energy σ e c = v := by
  constructor
  · rintro ⟨⟨c, h⟩, hc, hv⟩
    exact ⟨c, h, hc, hv⟩
  · rintro ⟨c, h, hc, hv⟩
    exact ⟨⟨c, h⟩, hc, hv⟩

theorem spectrum_reduction (he : ∀ i, Monotone (e i)) :
    Reduction (spectrum σ χ Q e) (levels Q (labelEnergy σ χ e)) := by
  constructor
  · rintro q _ ⟨x, hx, rfl⟩
    refine ⟨realize σ χ x, ?_, energy_filling σ e x.val⟩
    change Q (label σ χ (realize σ χ x)) = q
    rwa [label_realize]
  · rintro q _ ⟨c, hc, rfl⟩
    exact ⟨_, ⟨label σ χ c, hc, rfl⟩, groundEnergy_le σ e he c.val⟩

theorem labelEnergy_attained (h0 : ∀ i j, 0 ≤ e i j) (he : ∀ i, Monotone (e i)) :
    Attained (levels Q (labelEnergy σ χ e)) := by
  obtain ⟨s, hs⟩ := kernel_generators χ
  exact label_attained hs Q _ (fun x => groundEnergy_nonneg σ e h0 x.val)
    (fun x y => groundEnergy_add σ e he x.val y.val)

theorem spectrum_inf_eq (h0 : ∀ i j, 0 ≤ e i j) (he : ∀ i, Monotone (e i)) (q : ℤ) :
    sInf (spectrum σ χ Q e q) = sInf (levels Q (labelEnergy σ χ e) q) :=
  (spectrum_reduction σ χ Q e he).inf_eq (labelEnergy_attained σ χ Q e h0 he) q

theorem spectrum_attained (h0 : ∀ i j, 0 ≤ e i j) (he : ∀ i, Monotone (e i)) :
    Attained (spectrum σ χ Q e) :=
  (spectrum_reduction σ χ Q e he).attained (labelEnergy_attained σ χ Q e h0 he)

/-- The unit can be computed from any certified finite generating set. -/
theorem spectrum_onLattice (h0 : ∀ i j, 0 ≤ e i j) (he : ∀ i, Monotone (e i))
    (hp : ∃ x, 0 < Q x) {s : Finset (Kernel χ)} (hs : Generates s) :
    OnLattice (spectrum σ χ Q e) (chargeUnit (weights Q s)) := by
  apply (spectrum_reduction σ χ Q e he).onLattice (labelEnergy_attained σ χ Q e h0 he)
  exact label_onLattice hs Q hp _ (fun x => groundEnergy_nonneg σ e h0 x.val)
    (fun x y => groundEnergy_add σ e he x.val y.val)

/-- Main theorem without an input generating set. Every nonempty fiber has a minimum.
The same unit works at all levels and for every pair, for any choice of generators. -/
theorem occupationSpectrum (h0 : ∀ i j, 0 ≤ e i j) (he : ∀ i, Monotone (e i))
    (hp : ∃ x, 0 < Q x) :
    (∃ s : Finset (Kernel χ), Generates s) ∧
    Attained (spectrum σ χ Q e) ∧
    ∀ s : Finset (Kernel χ), Generates s →
      OnLattice (spectrum σ χ Q e) (chargeUnit (weights Q s)) :=
  ⟨kernel_generators χ, spectrum_attained σ χ Q e h0 he,
    fun _ hs => spectrum_onLattice σ χ Q e h0 he hp hs⟩

end

end Occupation
