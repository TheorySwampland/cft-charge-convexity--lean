module

public import Occupation.Convolution
public import Occupation.Mode

@[expose] public section

/-!
# Free conjugate pairs with signed charges

One copy of each mode tower is assigned to particles, another to antiparticles.
We minimize over arbitrary finite mode choices in both towers. No absence of
neutral pairs is imposed on the input configuration.
-/

namespace Occupation.Free

noncomputable section

variable {I : Type*} (σ : I → Statistic) (e : I → ℕ → ℝ)

def factor (i : I) (x : ℤ) : ℝ := (σ i).ground (e i) x.natAbs

theorem strong (h0 : ∀ i j, 0 ≤ e i j) (he : ∀ i, Monotone (e i)) (i : I) :
    StrongFactor (factor σ e i) where
  nonneg _ := (σ i).ground_nonneg (h0 i) _
  at_zero := by simp [factor]
  even x := by simp [factor]
  superadditive u v := by
    simpa only [factor, Int.natAbs_natCast] using (σ i).ground_add (he i) u v

variable [Fintype I]

def raw (a : I → ℤ) : ℤ → Set ℝ :=
  levels (fun c => Pair.charge a (counts (Sum.elim σ σ) c))
    (energy (Sum.elim σ σ) (Sum.elim e e))

theorem paired_cost (x : Pair.Count I) :
    groundEnergy (Sum.elim σ σ) (Sum.elim e e) x = Pair.cost (factor σ e) x := by
  simp only [groundEnergy, Pair.cost, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    factor, Int.natAbs_natCast, Finset.sum_add_distrib]

theorem reduction (a : I → ℤ) (h0 : ∀ i j, 0 ≤ e i j) (he : ∀ i, Monotone (e i)) :
    Reduction (raw σ e a) (convolution a (factor σ e)) := by
  have hf := strong σ e h0 he
  constructor
  · rintro q _ ⟨x, hx, rfl⟩
    refine ⟨filling (Sum.elim σ σ) (Pair.lift x), ?_, ?_⟩
    · change total a (Pair.net (counts (Sum.elim σ σ) (filling _ (Pair.lift x)))) = q
      rwa [counts_filling, Pair.net_lift]
    · rw [energy_filling, paired_cost, Pair.cost_lift hf]
  · rintro q _ ⟨c, hc, rfl⟩
    let p := counts (Sum.elim σ σ) c
    have hm : ∀ i, Monotone (Sum.elim e e i) := by
      rintro (i | i) <;> exact he i
    have hle := groundEnergy_le (Sum.elim σ σ) (Sum.elim e e) hm c
    rw [paired_cost] at hle
    exact ⟨_, ⟨Pair.net p, hc, rfl⟩, (Pair.cost_net hf p).trans hle⟩

/-- Exact equality of the signed infimal convolution and the lowest free
energy, with realization in every occupied sector. -/
theorem freeSpectrum (a : I → ℤ) (ha : ∃ i, a i ≠ 0)
    (h0 : ∀ i j, 0 ≤ e i j) (he : ∀ i, Monotone (e i)) :
    (∀ q, sInf (raw σ e a q) = sInf (convolution a (factor σ e) q)) ∧
    Attained (raw σ e a) ∧ OnLattice (raw σ e a) (productUnit a) := by
  have hf := strong σ e h0 he
  have ht := convolution_attained a _ hf
  have hr := reduction σ e a h0 he
  exact ⟨hr.inf_eq ht, hr.attained ht, hr.onLattice ht (weightedConvolution a _ ha hf)⟩

end

end Occupation.Free
