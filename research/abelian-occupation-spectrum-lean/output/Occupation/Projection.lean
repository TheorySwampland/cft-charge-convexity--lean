module

public import Occupation.Action
public import Occupation.Constraint
public import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
public import Mathlib.Algebra.Group.Hom.Instances
public import Mathlib.Topology.Algebra.Group.ZPow

@[expose] public section

/-!
# Actual invariant joint point spectrum

The flavor action is specified on *modes*, then multiplied on each occupied
configuration including repetitions. We derive its fixed subspace. Energy
and the integral charge are read off as characters of two unitary actions.
The auxiliary extension of the charge action by the identity on the discarded
basis vectors carries no additivity assertion on the parent occupations.
-/

namespace Occupation

open scoped lp Classical
open Diagonal

noncomputable section

namespace Diagonal

variable {X G : Type*} [Group G]

/-- Character eigenvector equation. -/
def HasWeight (a : X → G →* Circle) (b : G →* Circle) (v : ℓ²(X, ℂ)) : Prop :=
  ∀ g, act a g v = (b g : ℂ) • v

theorem weight_iff (a : X → G →* Circle) (b : G →* Circle) (v : ℓ²(X, ℂ)) :
    HasWeight a b v ↔ ∀ i, v i ≠ 0 → a i = b := by
  constructor
  · intro h i hi
    apply MonoidHom.ext
    intro g
    have he := congrArg (fun w : ℓ²(X, ℂ) => w i) (h g)
    change act a g v i = (b g : ℂ) * v i at he
    rw [act_apply] at he
    exact Subtype.ext (mul_right_cancel₀ hi he)
  · intro h g
    ext i
    change act a g v i = (b g : ℂ) * v i
    rw [act_apply]
    by_cases hi : v i = 0
    · simp [hi]
    · rw [h i hi]

theorem ket_weight (a : X → G →* Circle) {b : G →* Circle} {i : X} (h : a i = b) :
    HasWeight a b (ket i) := fun g => by rw [act_ket, h]

/-- The character of time translations with energy `r`. -/
def frequency (r : ℝ) : Multiplicative ℝ →* Circle where
  toFun t := Circle.exp (r * t.toAdd)
  map_one' := by simp
  map_mul' t u := by simp [mul_add]

theorem frequency_injective : Function.Injective frequency := by
  intro r s h
  by_contra hne
  let t := Real.pi / (r - s)
  have he : Circle.exp (r * t) = Circle.exp (s * t) :=
    DFunLike.congr_fun h (Multiplicative.ofAdd t)
  have ht : (r - s) * t = Real.pi := mul_div_cancel₀ _ (sub_ne_zero.mpr hne)
  apply Circle.exp_pi_ne_one
  rw [← ht, sub_mul, Circle.exp_sub, he, div_self']

theorem continuous_frequency (r : ℝ) : Continuous (frequency r) :=
  Circle.exp.continuous.comp (continuous_const.mul continuous_id)

/-- The weight-`q` character of the charge circle. -/
def circleWeight (q : ℤ) : Circle →* Circle where
  toFun z := z ^ q
  map_one' := one_zpow _
  map_mul' z w := mul_zpow z w q

theorem circleWeight_injective : Function.Injective circleWeight := by
  intro p q h
  have hh : frequency (p : ℝ) = frequency (q : ℝ) := by
    apply MonoidHom.ext
    intro t
    change Circle.exp ((p : ℝ) * t.toAdd) = Circle.exp ((q : ℝ) * t.toAdd)
    rw [Circle.exp_intCast_mul, Circle.exp_intCast_mul]
    exact DFunLike.congr_fun h (Circle.exp t.toAdd)
  exact_mod_cast frequency_injective hh

theorem continuous_circleWeight (q : ℤ) : Continuous (circleWeight q) :=
  continuous_id.zpow q

end Diagonal

variable {I K : Type*} [Group K]

/-- Multiply the character of each occupied mode. -/
def Statistic.modeProduct : (s : Statistic) → (ℕ → K →* Circle) → s.State → K →* Circle
  | .boson, ρ, x => (Multiset.map ρ x).prod
  | .fermion, ρ, x => ∏ j ∈ (x : Finset ℕ), ρ j

theorem Statistic.modeProduct_const (s : Statistic) (ρ : K →* Circle) (x : s.State) :
    s.modeProduct (fun _ => ρ) x = ρ ^ s.number x := by
  cases s with
  | boson =>
    exact (congrArg Multiset.prod (Multiset.map_const' (x : Multiset ℕ) ρ)).trans
      (Multiset.prod_replicate _ _)
  | fermion => exact Finset.prod_const (s := (x : Finset ℕ)) ρ

namespace Projection

variable [Fintype I] (σ : I → Statistic) (κ : I → K →* Circle)

/-- Each flavor character acts on all modes of its species. -/
def character (c : Config σ) : K →* Circle :=
  ∏ i, (σ i).modeProduct (fun _ => κ i) (c i)

def constraint : (I → ℕ) →+ Additive (K →* Circle) where
  toFun x := Additive.ofMul (∏ i, κ i ^ x i)
  map_zero' := by simp
  map_add' x y := by simp [pow_add, Finset.prod_mul_distrib]

theorem character_formula (c : Config σ) :
    character σ κ c = ∏ i, κ i ^ counts σ c i :=
  Finset.prod_congr rfl fun i _ => (σ i).modeProduct_const _ _

theorem invariant_iff (c : Config σ) :
    character σ κ c = 1 ↔ constraint κ (counts σ c) = 0 := by
  rw [character_formula]
  rfl

theorem continuous_character [TopologicalSpace K] (hκ : ∀ i, Continuous (κ i)) (c : Config σ) :
    Continuous (character σ κ c) := by
  rw [character_formula]
  change Continuous (fun g => (∏ i, κ i ^ counts σ c i) g)
  simp only [MonoidHom.finsetProd_apply, MonoidHom.pow_apply]
  exact continuous_finsetProd _ fun i _ => (hκ i).pow _

theorem fixed_support (v : ℓ²(Config σ, ℂ)) :
    v ∈ fixed (character σ κ) ↔ ∀ c, v c ≠ 0 → constraint κ (counts σ c) = 0 := by
  simp only [fixed_iff, invariant_iff]

theorem fixed_span :
    fixed (character σ κ) =
      (Submodule.span ℂ (ket '' {c : Config σ | constraint κ (counts σ c) = 0})).topologicalClosure := by
  rw [fixed_eq_closed_span]
  simp only [invariant_iff]

theorem invariant_projection :
    IsStarProjection (project (character σ κ)) ∧
      LinearMap.range (project (character σ κ)).toLinearMap =
        (Submodule.span ℂ (ket '' {c : Config σ | constraint κ (counts σ c) = 0})).topologicalClosure :=
  ⟨project_orthogonal _, (project_range _).trans (fixed_span σ κ)⟩

variable (Q : Kernel (constraint κ) →+ ℤ) (e : I → ℕ → ℝ)

/-- An auxiliary action which is trivial on the orthogonal complement of the
invariants. Its only prescribed weights are on the invariant subspace. -/
def chargeChar (c : Config σ) : Circle →* Circle :=
  if h : constraint κ (counts σ c) = 0 then circleWeight (Q ⟨counts σ c, h⟩) else 1

theorem chargeChar_allowed (c : Config σ) (h : constraint κ (counts σ c) = 0) :
    chargeChar σ κ Q c = circleWeight (Q ⟨counts σ c, h⟩) := by
  rw [chargeChar, dite_eq_left h]

def timeChar (c : Config σ) : Multiplicative ℝ →* Circle := frequency (energy σ e c)

/-- Strong continuity of all three actions. No finite-dimensional truncation. -/
theorem continuous_actions [TopologicalSpace K] (hκ : ∀ i, Continuous (κ i))
    (v : ℓ²(Config σ, ℂ)) :
    Continuous (fun g => act (character σ κ) g v) ∧
    Continuous (fun z => act (chargeChar σ κ Q) z v) ∧
    Continuous (fun t => act (timeChar σ e) t v) := by
  refine ⟨continuous_act _ (continuous_character σ κ hκ) v, continuous_act _ ?_ v,
    continuous_act _ (fun _ => continuous_frequency _) v⟩
  intro c
  unfold chargeChar
  split
  · exact continuous_circleWeight _
  · exact continuous_const

/-- Definition by joint eigenvectors in the full Hilbert space. It makes no
reference to minima, generator families, or a choice of ground configurations. -/
def fixedSpectrum (q : ℤ) : Set ℝ :=
  {r | ∃ v : ℓ²(Config σ, ℂ), v ≠ 0 ∧ v ∈ fixed (character σ κ) ∧
    HasWeight (chargeChar σ κ Q) (circleWeight q) v ∧
    HasWeight (timeChar σ e) (frequency r) v}

/-- A nonzero coordinate witnesses each joint eigenvalue. A single basis
vector supplies the converse. This identifies all levels, not just the infimum. -/
theorem fixedSpectrum_eq : fixedSpectrum σ κ Q e = spectrum σ (constraint κ) Q e := by
  funext q
  ext r
  rw [mem_spectrum]
  constructor
  · rintro ⟨v, hv, hfix, hq, hr⟩
    obtain ⟨c, hc⟩ : ∃ c, v c ≠ 0 := by
      by_contra! h
      exact hv (lp.ext (funext h))
    have h := (fixed_support σ κ v).mp hfix c hc
    have hw := (weight_iff _ _ _).mp hq c hc
    rw [chargeChar_allowed σ κ Q c h] at hw
    exact ⟨c, h, circleWeight_injective hw, frequency_injective ((weight_iff _ _ _).mp hr c hc)⟩
  · rintro ⟨c, h, rfl, rfl⟩
    exact ⟨ket c, ket_ne_zero c, (ket_mem_fixed _ _).mpr ((invariant_iff _ _ _).mpr h),
      ket_weight _ (chargeChar_allowed _ _ _ _ h), ket_weight _ rfl⟩

/-- Discrete invariant spectrum for an arbitrary diagonal character family.
For continuous characters on a compact abelian group this is the abelian
projection theorem. Compactness is unnecessary after diagonalization. -/
theorem projectedSpectrum (h0 : ∀ i j, 0 ≤ e i j) (he : ∀ i, Monotone (e i))
    (hp : ∃ x, 0 < Q x) :
    (∃ s : Finset (Kernel (constraint κ)), Generates s) ∧
    Attained (fixedSpectrum σ κ Q e) ∧
    ∀ s : Finset (Kernel (constraint κ)), Generates s →
      OnLattice (fixedSpectrum σ κ Q e) (chargeUnit (weights Q s)) := by
  rw [fixedSpectrum_eq]
  exact occupationSpectrum σ (constraint κ) Q e h0 he hp

end Projection

end

end Occupation
