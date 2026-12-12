module

public import Occupation.Interval.Spectrum
public import Occupation.Signed.Free

@[expose] public section

/-! # A step depending only on the distinct nonzero magnitudes in a free system -/

namespace Occupation.Interval

open Finset Signed

variable {I : Type*}

def difference (Q : (I → ℕ) →+ ℤ) : (Slot I → ℕ) →+ ℤ :=
  Q.comp left - Q.comp right

theorem free_split (Q : (I → ℕ) →+ ℤ) {k : ℕ} (h : SplitsAt (difference Q) k) :
    SplitsAt (delta (unrestricted I) (restricted Q)) k := by
  refine ⟨h.1, fun x hd hp => ?_⟩
  obtain ⟨y, z, he, hy⟩ := h.2 x.val hd hp
  exact ⟨⟨y, rfl⟩, ⟨z, rfl⟩, Subtype.ext he, hy⟩

section
variable [DecidableEq I]

theorem common_zero (Q : (I → ℕ) →+ ℤ) (i : I) :
    difference Q (particle (.inl i)) = 0 := by
  simp [difference, left, right, particle]

theorem positive_axis (Q : (I → ℕ) →+ ℤ) (i : I) :
    difference Q (particle (.inr (.inl i))) = Q (particle i) := by
  have h : right (particle (.inr (.inl i))) = 0 := by ext; simp [right, particle]
  have g : left (particle (.inr (.inl i))) = particle i := by ext; simp [left, particle]
  simp [difference, h, g]

theorem negative_axis (Q : (I → ℕ) →+ ℤ) (i : I) :
    difference Q (particle (.inr (.inr i))) = -Q (particle i) := by
  have h : left (particle (.inr (.inr i))) = 0 := by ext; simp [left, particle]
  have g : right (particle (.inr (.inr i))) = particle i := by ext; simp [right, particle]
  simp [difference, h, g]

variable [Fintype I]

theorem free_magnitudes (Q : (I → ℕ) →+ ℤ) :
    magnitudes (difference Q) (particles (Slot I)) = magnitudes Q (particles I) := by
  ext w
  simp only [magnitudes, mem_erase, mem_image, particles, mem_univ, true_and]
  apply and_congr_right
  intro hw
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    rcases i with i | (i | i)
    · simp [common_zero] at hw
    · exact ⟨particle i, ⟨i, rfl⟩, by rw [positive_axis]⟩
    · exact ⟨particle i, ⟨i, rfl⟩, by rw [negative_axis, Int.natAbs_neg]⟩
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨particle (.inr (.inl i)), ⟨_, rfl⟩, by rw [positive_axis]⟩

theorem independent (σ : I → Statistic) (Q : (I → ℕ) →+ ℤ) (e : I → ℕ → ℝ)
    (h0 : ∀ i j, 0 ≤ e i j) (he : ∀ i, Monotone (e i)) (hp : ∃ x, 0 < Q x)
    {M : ℕ} (hm : max 1 ((magnitudes Q (particles I)).card - 2) ≤ M) :
    OnResidues (spectrum σ (unrestricted I) (restricted Q) e)
      (M * (magnitudes Q (particles I)).lcm id) := by
  obtain ⟨x, hx⟩ := hp
  apply of_difference σ _ _ e h0 he ⟨lift x, hx⟩
  apply free_split
  rw [← free_magnitudes] at hm ⊢
  exact splits_magnitude generates_particles _ hm

end

variable [Fintype I]

theorem raw_eq (σ : I → Statistic) (e : I → ℕ → ℝ) (a : I → ℤ) :
    Free.raw σ e a =
      spectrum (Sum.elim σ σ) (unrestricted (I ⊕ I)) (restricted (Pair.charge a)) (Sum.elim e e) := by
  funext q
  ext v
  rw [mem_spectrum]
  constructor
  · rintro ⟨c, hc, hv⟩
    exact ⟨c, rfl, hc, hv⟩
  · rintro ⟨c, _, hc, hv⟩
    exact ⟨c, hc, hv⟩

theorem paired_with (σ : I → Statistic) (e : I → ℕ → ℝ) (a : I → ℤ)
    (ha : ∃ i, a i ≠ 0) (h0 : ∀ i j, 0 ≤ e i j) (he : ∀ i, Monotone (e i)) {M : ℕ}
    (hm : max 1 (((charged a).image fun i => (a i).natAbs).card - 2) ≤ M) :
    OnResidues (Free.raw σ e a) (M * ((charged a).image fun i => (a i).natAbs).lcm id) := by
  classical
  rw [← Pair.magnitudes_eq] at hm
  rw [raw_eq, ← Pair.magnitudes_eq]
  apply independent _ _ _ _ _ (Pair.positive ha) hm
  · rintro (i | i) <;> exact h0 i
  · rintro (i | i) <;> exact he i

/-- The stronger progression conclusion holds with exactly the magnitude
unit already used for the free paired superadditivity theorem. -/
theorem paired (σ : I → Statistic) (e : I → ℕ → ℝ) (a : I → ℤ)
    (ha : ∃ i, a i ≠ 0) (h0 : ∀ i j, 0 ≤ e i j) (he : ∀ i, Monotone (e i)) :
    OnResidues (Free.raw σ e a) (reducedUnit a) :=
  paired_with σ e a ha h0 he le_rfl

theorem reduce {S T : ℤ → Set ℝ} (hr : Reduction S T) (ht : Attained T)
    {k : ℕ} (h : OnResidues S k) : OnResidues T k := by
  refine ⟨⟨h.lattice.positive, fun n hn => (hr.nonempty_iff _).mp (h.lattice.occupied n hn), ?_⟩,
    fun q hq n => (hr.nonempty_iff _).mp (h.occupied q ((hr.nonempty_iff _).mpr hq) n), ?_⟩
  · intro m n hm hn
    simpa only [hr.inf_eq ht] using h.lattice.superadditive m n hm hn
  · intro q hq m n
    simpa only [hr.inf_eq ht] using h.compare q ((hr.nonempty_iff _).mpr hq) m n

/-- For general signed factors, add discrete convexity on the nonnegative
integers. The original strong-factor result does not need this hypothesis. -/
theorem convexConvolution (a : I → ℤ) (f : I → ℤ → ℝ) (ha : ∃ i, a i ≠ 0)
    (hf : ∀ i, StrongFactor (f i))
    (hc : ∀ i, IsDiscreteConvex (fun n : ℕ => f i ↑n)) :
    OnResidues (convolution a f) (reducedUnit a) := by
  let σ := fun _ : I => Statistic.fermion
  let e := fun i (n : ℕ) => f i ↑(n+1) - f i ↑n
  have h0 : ∀ i j, 0 ≤ e i j :=
    fun i j => sub_nonneg.mpr ((hf i).monotone_nat (Nat.le_succ j))
  have he : ∀ i, Monotone (e i) := fun i => isDiscreteConvex_iff_monotone_sub.mp (hc i)
  have hsum (i : I) (n : ℕ) : ∑ j ∈ range n, e i j = f i ↑n := by
    induction n with
    | zero => simp [(hf i).at_zero]
    | succ n ih =>
      rw [sum_range_succ, ih]
      unfold e
      rw [add_comm, sub_add_cancel]
  have hfac : Free.factor σ e = f := by
    funext i x
    change ∑ j ∈ range x.natAbs, e i j = f i x
    rw [hsum]
    rcases le_total 0 x with hx | hx
    · rw [show (x.natAbs : ℤ) = x by omega]
    · rw [show (x.natAbs : ℤ) = -x by omega, (hf i).even]
  have hr := Free.reduction σ e a h0 he
  rw [hfac] at hr
  exact reduce hr (convolution_attained a f hf) (paired σ e a ha h0 he)

end Occupation.Interval
