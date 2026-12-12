module

public import Occupation.Generate

@[expose] public section

/-!
# From a presentation to a numerical charge unit

The input is a finite group component and finitely many integer components.
All definitions on the evaluation path are computable. The general existence
theorem for a black-box abelian group does not supply this presentation.
-/

namespace Occupation.Algorithm

open Finset

variable {I A : Type*} [Fintype I] [AddCommGroup A]

/-- Repackage an ambient list of generators without extending the charge off the kernel. -/
def restrict (χ : (I → ℕ) →+ A) (s : Finset (I → ℕ))
    (hs : AddSubmonoid.closure (s : Set (I → ℕ)) = Kernel χ) : Finset (Kernel χ) :=
  s.attach.image fun y => (⟨y.val, by
    rw [← hs]
    exact AddSubmonoid.subset_closure y.property⟩ : Kernel χ)

theorem generates_restrict (χ : (I → ℕ) →+ A) (s : Finset (I → ℕ))
    (hs : AddSubmonoid.closure (s : Set (I → ℕ)) = Kernel χ) :
    Generates (restrict χ s hs) := by
  have him : (Kernel χ).subtype '' (restrict χ s hs : Set (Kernel χ)) = (s : Set (I → ℕ)) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨z, _, rfl⟩ := mem_image.mp hy
      exact z.property
    · intro hx
      let y : s := ⟨x, hx⟩
      exact ⟨_, mem_image_of_mem _ (mem_attach s y), rfl⟩
  apply top_unique
  intro x _
  have hx : x.val ∈ (AddSubmonoid.closure (restrict χ s hs : Set (Kernel χ))).map
      (Kernel χ).subtype := by
    rw [AddMonoidHom.map_mclosure, him, hs]
    exact x.property
  obtain ⟨y, hy, hxy⟩ := hx
  rwa [← show y = x from Subtype.ext hxy]

variable {T : Type*} [AddCommGroup T] {d : ℕ}
variable (χ : (I → ℕ) →+ T × (Fin d → ℤ))

def finitePart : (I → ℕ) →+ T where
  toFun x := (χ x).1
  map_zero' := by simp
  map_add' x y := by simp

def row (j : Fin d) : (I → ℕ) →+ ℤ where
  toFun x := (χ x).2 j
  map_zero' := by simp
  map_add' x y := by simp

variable [DecidableEq I] [Fintype T] [DecidableEq T]

def candidates : Finset (I → ℕ) :=
  imposeRows (impose (particles I) (finitePart χ) (Fintype.card T)) (List.ofFn (row χ))

theorem closure_candidates : AddSubmonoid.closure (candidates χ : Set (I → ℕ)) = Kernel χ := by
  ext x
  unfold candidates
  rw [mem_closure_rows, mem_closure_impose (bound_finite _ _), List.forall_mem_ofFn_iff,
    show AddSubmonoid.closure (particles I : Set (I → ℕ)) = ⊤ from generates_particles]
  change (x ∈ (⊤ : AddSubmonoid (I → ℕ)) ∧ (χ x).1 = 0) ∧
    (∀ j, (χ x).2 j = 0) ↔ χ x = 0
  constructor
  · rintro ⟨⟨-, ht⟩, hr⟩
    exact Prod.ext ht (funext hr)
  · intro hz
    simp [hz]

def generators : Finset (Kernel χ) :=
  restrict χ (candidates χ) (closure_candidates χ)

theorem generates : Generates (generators χ) :=
  generates_restrict _ _ _

/-- No chosen witnesses from a finite-generation theorem occur in this expression. -/
def computedUnit (Q : Kernel χ →+ ℤ) : ℕ := chargeUnit (weights Q (generators χ))

theorem effectiveSpectrum (σ : I → Statistic) (Q : Kernel χ →+ ℤ) (e : I → ℕ → ℝ)
    (h0 : ∀ i j, 0 ≤ e i j) (he : ∀ i, Monotone (e i)) (hp : ∃ x, 0 < Q x) :
    Attained (spectrum σ χ Q e) ∧ OnLattice (spectrum σ χ Q e) (computedUnit χ Q) :=
  ⟨spectrum_attained σ χ Q e h0 he, spectrum_onLattice σ χ Q e h0 he hp (generates χ)⟩

end Occupation.Algorithm
