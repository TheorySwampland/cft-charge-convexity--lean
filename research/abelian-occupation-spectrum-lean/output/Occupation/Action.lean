module

public import Occupation.Vendor.Diagonal
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.UniformSpace.UniformApproximation

@[expose] public section

/-!
# Diagonal character actions on the Hilbert space of configurations

A phase at each basis vector gives a genuine isometric action. The orthogonal
projection is the 0/1 multiplier. Its range equals both the fixed subspace
and the closed span of the basis vectors of trivial character.
-/

namespace Occupation.Diagonal

open scoped lp ENNReal Classical
open Filter

noncomputable section

variable {X K : Type*} [Group K]

def bounded (d : X → ℂ) (h : ∀ x, ‖d x‖ ≤ 1) : ℓ^∞(X, ℂ) :=
  ⟨d, memℓp_infty (by
    refine ⟨1, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact h x)⟩

/-- Standard coordinate vector, with no finiteness assumption on the basis. -/
def ket (x : X) : ℓ²(X, ℂ) := lp.single 2 x (1 : ℂ)

@[simp] theorem ket_self (x : X) : ket x x = 1 := lp.single_apply_self _ _ _

theorem ket_other {x y : X} (h : y ≠ x) : ket x y = 0 :=
  lp.single_apply_ne _ _ _ h

theorem ket_ne_zero (x : X) : ket x ≠ 0 := by
  intro h
  have h' := ket_self x
  rw [h] at h'
  exact zero_ne_one h'

variable (α : X → K →* Circle)

def phase (g : K) : ℓ^∞(X, ℂ) :=
  bounded (fun x => α x g) fun _ => (Circle.norm_coe _).le

def act (g : K) : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) := Tau.diagonalCLM (phase α g)

@[simp] theorem act_apply (g : K) (v : ℓ²(X, ℂ)) (x : X) :
    act α g v x = (α x g : ℂ) * v x :=
  Tau.diagonalCLM_apply (phase α g) v x

theorem act_ket (g : K) (x : X) : act α g (ket x) = (α x g : ℂ) • ket x := by
  unfold act ket
  rw [Tau.diagonalCLM_single, ← lp.single_smul]
  rfl

@[simp] theorem act_one (v : ℓ²(X, ℂ)) : act α 1 v = v := by
  ext x
  simp

theorem act_mul (g h : K) : act α (g * h) = (act α g).comp (act α h) := by
  have he : phase α (g * h) = phase α g * phase α h := by
    ext x
    change (α x (g * h) : ℂ) = (α x g : ℂ) * (α x h : ℂ)
    rw [map_mul, Circle.coe_mul]
  unfold act
  rw [he, Tau.diagonalCLM_mul]

theorem act_norm (g : K) (v : ℓ²(X, ℂ)) : ‖act α g v‖ = ‖v‖ := by
  apply Tau.norm_eq_of_forall_norm_eq
  intro x
  rw [act_apply, norm_mul, Circle.norm_coe, one_mul]

/-- The inverse acts by the inverse group element. -/
def unitaryAction (g : K) : ℓ²(X, ℂ) ≃ₗᵢ[ℂ] ℓ²(X, ℂ) where
  toLinearMap := (act α g).toLinearMap
  invFun := act α g⁻¹
  left_inv v := by
    change (act α g⁻¹).comp (act α g) v = v
    rw [← act_mul, inv_mul_cancel, act_one]
  right_inv v := by
    change (act α g).comp (act α g⁻¹) v = v
    rw [← act_mul, mul_inv_cancel, act_one]
  norm_map' := act_norm α g

/-- Continuity of each character implies strong continuity even in infinitely
many modes. Approximate in Hilbert norm, uniformly in the group element. -/
theorem continuous_act [TopologicalSpace K] (hα : ∀ x, Continuous (α x)) (v : ℓ²(X, ℂ)) :
    Continuous (fun g => act α g v) := by
  let u := fun s : Finset X => ∑ i ∈ s, lp.single (E := fun _ : X => ℂ) 2 i (v i)
  have hu : Tendsto u atTop (nhds v) := lp.hasSum_single (by simp) v
  have hl : TendstoUniformly (fun s g => act α g (u s)) (fun g => act α g v) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hu ε hε] with s hs g
    rw [dist_eq_norm, ← map_sub, act_norm, ← dist_eq_norm, dist_comm]
    exact hs
  apply hl.continuous
  apply Filter.Eventually.frequently
  apply Filter.Eventually.of_forall
  intro s
  simp only [u, map_sum]
  apply continuous_finsetSum
  intro i _
  have he : lp.single (E := fun _ : X => ℂ) 2 i (v i) = v i • ket i := by
    rw [ket, ← lp.single_smul, smul_eq_mul, mul_one]
  simp only [he, map_smul, act_ket]
  have hc : Continuous (fun g => (α i g : ℂ)) := continuous_subtypeVal.comp (hα i)
  have hk : Continuous (fun _ : K => ket i) := continuous_const
  have hv : Continuous (fun _ : K => v i) := continuous_const
  exact hv.smul (hc.smul hk)

def fixed : Submodule ℂ ℓ²(X, ℂ) where
  carrier := {v | ∀ g, act α g v = v}
  zero_mem' g := map_zero _
  add_mem' {u v} hu hv g := by rw [map_add, hu g, hv g]
  smul_mem' r v hv g := by rw [map_smul, hv g]

theorem fixed_iff (v : ℓ²(X, ℂ)) :
    v ∈ fixed α ↔ ∀ x, v x ≠ 0 → α x = 1 := by
  constructor
  · intro hv x hx
    ext g
    have he := congrArg (fun w : ℓ²(X, ℂ) => w x) (hv g)
    change act α g v x = v x at he
    rw [act_apply] at he
    exact mul_right_cancel₀ hx (he.trans (one_mul _).symm)
  · intro hv g
    ext x
    by_cases h : v x = 0
    · simp [h]
    · simp [hv x h]

def mask : ℓ^∞(X, ℂ) :=
  bounded (fun x => if α x = 1 then 1 else 0) fun x => by split <;> simp

def project : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) := Tau.diagonalCLM (mask α)

theorem project_apply (v : ℓ²(X, ℂ)) (x : X) :
    project α v x = if α x = 1 then v x else 0 := by
  rw [project, Tau.diagonalCLM_apply]
  change (if α x = 1 then (1 : ℂ) else 0) * v x = _
  split <;> simp

theorem project_mem (v : ℓ²(X, ℂ)) : project α v ∈ fixed α := by
  rw [fixed_iff]
  intro x hx
  by_contra h
  exact hx (by rw [project_apply, ite_eq_right h])

theorem project_eq_self (v : ℓ²(X, ℂ)) : project α v = v ↔ v ∈ fixed α := by
  refine ⟨fun h => h ▸ project_mem α v, ?_⟩
  intro hv
  ext x
  rw [project_apply]
  split
  · rfl
  · rename_i h
    exact (not_ne_iff.mp (mt ((fixed_iff α v).mp hv x) h)).symm

theorem project_range : LinearMap.range (project α).toLinearMap = fixed α := by
  ext v
  exact ⟨by rintro ⟨u, rfl⟩; exact project_mem α u,
    fun hv => ⟨v, (project_eq_self α v).mpr hv⟩⟩

theorem project_orthogonal : IsStarProjection (project α) := by
  constructor
  · exact ContinuousLinearMap.ext fun v => (project_eq_self α _).mpr (project_mem α v)
  · rw [project, Tau.isSelfAdjoint_diagonalCLM_iff]
    intro x
    change star (if α x = 1 then (1 : ℂ) else 0) = _
    split <;> simp [mask, bounded, *]

theorem closed_fixed : IsClosed (fixed α : Set ℓ²(X, ℂ)) := by
  have he : (fixed α : Set ℓ²(X, ℂ)) = {v | project α v = v} :=
    Set.ext fun v => (project_eq_self α v).symm
  rw [he]
  exact isClosed_eq (project α).continuous continuous_id

theorem ket_mem_fixed (x : X) : ket x ∈ fixed α ↔ α x = 1 := by
  rw [fixed_iff]
  refine ⟨fun h => h x (by simp), ?_⟩
  intro hx y hy
  by_cases he : y = x
  · exact he.symm ▸ hx
  · exact (hy (ket_other he)).elim

/-- The invariant Hilbert subspace contains no additional vectors outside the
closed span of invariant modes. -/
theorem fixed_eq_closed_span :
    fixed α = (Submodule.span ℂ (ket '' {x | α x = 1})).topologicalClosure := by
  let S := Submodule.span ℂ (ket '' {x | α x = 1})
  apply le_antisymm
  · intro v hv
    have hmem (i : X) : lp.single (E := fun _ : X => ℂ) 2 i (v i) ∈ S := by
      by_cases h : v i = 0
      · rw [h, lp.single_zero]
        exact S.zero_mem
      have hk : ket i ∈ S := Submodule.subset_span ⟨i, (fixed_iff α v).mp hv i h, rfl⟩
      have hs := S.smul_mem (v i) hk
      rwa [ket, ← lp.single_smul, smul_eq_mul, mul_one] at hs
    exact mem_closure_of_tendsto (lp.hasSum_single (by simp) v)
      (Eventually.of_forall fun s => S.sum_mem fun i _ => hmem i)
  · apply Submodule.topologicalClosure_minimal _ _ (closed_fixed α)
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    exact (ket_mem_fixed α i).mpr hi

end

end Occupation.Diagonal
