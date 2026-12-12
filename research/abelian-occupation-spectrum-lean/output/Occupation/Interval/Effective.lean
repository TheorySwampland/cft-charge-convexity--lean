module

public import Occupation.Interval.Spectrum
public import Occupation.Uniform.Projection
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

/-! # Presenting the two constraint tests with one finite group and twice as many rows -/

namespace Occupation.Interval

variable {I T : Type*} [AddCommGroup T] {d : ℕ}

def join : (T × (Fin d → ℤ)) × (T × (Fin d → ℤ)) →+
    (T × T) × (Fin (d+d) → ℤ) where
  toFun u := ((u.1.1, u.2.1), Fin.append u.1.2 u.2.2)
  map_zero' := by
    refine Prod.ext ?_ ?_
    · rfl
    funext i
    cases i using Fin.addCases <;>
      simp only [Prod.snd_zero, Prod.fst_zero, Pi.zero_apply,
        Fin.append_left, Fin.append_right]
  map_add' u v := by
    refine Prod.ext ?_ ?_
    · rfl
    funext i
    cases i using Fin.addCases <;>
      simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply,
        Fin.append_left, Fin.append_right]

theorem join_eq (u : (T × (Fin d → ℤ)) × (T × (Fin d → ℤ))) :
    join u = 0 ↔ u = 0 := by
  refine ⟨fun h => ?_, fun h => h.symm ▸ map_zero _⟩
  have hf := congrArg Prod.fst h
  have hs := congrArg Prod.snd h
  change (u.1.1, u.2.1) = (0, 0) at hf
  change Fin.append u.1.2 u.2.2 = 0 at hs
  obtain ⟨hl, hr⟩ := Prod.mk.inj hf
  refine Prod.ext (Prod.ext hl ?_) (Prod.ext hr ?_)
  · funext i
    change u.1.2 i = 0
    simpa only [Fin.append_left, Pi.zero_apply] using congrFun hs (Fin.castAdd d i)
  · funext i
    change u.2.2 i = 0
    simpa only [Fin.append_right, Pi.zero_apply] using congrFun hs (Fin.natAdd d i)

variable [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T]
  (χ : (I → ℕ) →+ T × (Fin d → ℤ)) (Q : Kernel χ →+ ℤ)

def equations := join.comp (doubled χ)

theorem closure :
    AddSubmonoid.closure (Algorithm.candidates (equations χ) : Set (Slot I → ℕ)) =
      Kernel (doubled χ) := by
  rw [Algorithm.closure_candidates]
  ext x
  exact join_eq _

def generators : Finset (Triple χ) :=
  Algorithm.restrict (doubled χ) (Algorithm.candidates (equations χ)) (closure χ)

theorem generates : Generates (generators χ) := Algorithm.generates_restrict _ _ _

def computedStep : ℕ := absoluteUnit (magnitudes (delta χ Q) (generators χ))

theorem effective (σ : I → Statistic) (e : I → ℕ → ℝ)
    (h0 : ∀ i j, 0 ≤ e i j) (he : ∀ i, Monotone (e i)) (hp : ∃ x, 0 < Q x) :
    OnResidues (spectrum σ χ Q e) (computedStep χ Q) :=
  (intervalSpectrum σ χ Q e h0 he hp).2 _ (generates χ)

theorem presented {K : Type*} [Group K] (κ : I → K →* Circle)
    (hχ : ∀ x, χ x = 0 ↔ Projection.constraint κ x = 0)
    (R : Kernel (Projection.constraint κ) →+ ℤ)
    (hQ : ∀ x (h : χ x = 0), Q ⟨x, h⟩ = R ⟨x, (hχ x).mp h⟩)
    (σ : I → Statistic) (e : I → ℕ → ℝ)
    (h0 : ∀ i j, 0 ≤ e i j) (he : ∀ i, Monotone (e i)) (hp : ∃ x, 0 < Q x) :
    OnResidues (Projection.fixedSpectrum σ κ R e) (computedStep χ Q) := by
  rw [Projection.fixedSpectrum_presented κ χ hχ R Q hQ]
  exact effective χ Q σ e h0 he hp

end Occupation.Interval
