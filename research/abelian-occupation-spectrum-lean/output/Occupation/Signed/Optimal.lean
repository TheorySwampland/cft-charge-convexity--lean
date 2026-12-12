module

public import Occupation.Signed.Tower
public import Occupation.Sharp.Optimal

@[expose] public section

/-!
# Sharpness of the multiplier based only on positive values

For t+1 distinct positive values and one negative species, the factor t
cannot in general be reduced. This is an occupation model without a
charge-conjugation requirement.
-/

namespace Occupation.Signed

open Finset Filter

theorem sufficient {Γ : Type*} [AddCommMonoid Γ] {s : Finset Γ} (hs : Generates s)
    (Q : Γ →+ ℤ) (hp : ∃ x, 0 < Q x) {M L : ℕ} (hM : 0 < M) (hL : 0 < L)
    (hdiv : ∀ w ∈ weights Q s, w ∣ L) (hr : (weights Q s).card ≤ M + 1) :
    SplitsAt Q (M * L) := by
  refine ⟨Nat.mul_pos hM hL, ?_⟩
  rintro x ⟨a, ha⟩ hx
  have hpos : 0 < a := by
    by_contra! hle
    exact hx.not_ge (ha.le.trans (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) hle))
  have hq : Q x = ↑(a.toNat * (M*L)) := by
    rw [Nat.cast_mul, Int.toNat_of_nonneg hpos.le, mul_comm, ha]
  by_cases h : a.toNat = 1
  · exact ⟨x, 0, add_zero _, by simpa [h] using hq⟩
  have he : Q x = ↑((1 + (a.toNat-1)) * (M*L)) := by
    rwa [show 1 + (a.toNat - 1) = a.toNat by omega]
  obtain ⟨y, z, hyz, hy, _⟩ := splitLabel hs Q hp hL hdiv hr 1 (a.toNat-1) (by omega) x he
  exact ⟨y, z, hyz, by simpa using hy⟩

namespace Family

variable {t : ℕ} (F : Family t)

theorem hp : ∃ x, 0 < F.charge x :=
  ⟨particle (some 0), by rw [F.positive]; exact Int.natCast_pos.mpr (F.weight_pos 0)⟩

theorem works (ht : 2 ≤ t) {M : ℕ} (hM : t ≤ M) :
    Uniform.AllModes (unrestricted (Species t)) (restricted F.charge) (M * F.L) := by
  apply (uniform_iff _ F.hp _).mpr
  have hL : 0 < F.L := prod_pos fun j _ => F.egyptian.pos j
  apply sufficient generates_particles _ F.hp (by omega) hL
  · rw [F.weights_eq]
    intro w hw
    obtain ⟨i, _, rfl⟩ := mem_image.mp hw
    exact ⟨F.d i, by rw [mul_comm, F.product]⟩
  · rw [F.weights_eq, card_image_of_injective _ F.injective, card_univ, Fintype.card_fin]
    omega

theorem violation (ht : 2 ≤ t) {u : ℕ} (hu : 0 < u) (hut : u < t) (h2 : t ≤ 2*u) :
    sInf (F.raw ↑(2*u * F.L)) < sInf (F.raw ↑(u * F.L)) + sInf (F.raw ↑(u * F.L)) := by
  have high := F.high (B := 2*u-t) (by omega)
  rw [show t + (2*u-t) = 2*u by omega] at high
  apply lt_of_lt_of_le high
  refine le_trans ?_ (add_le_add (F.low hu hut) (F.low hu hut))
  rw [← Nat.cast_add, ← Nat.mul_add]
  apply Nat.cast_le.mpr
  apply Nat.mul_le_mul_left
  have hd := Nat.mul_le_mul_right (F.d 0) (show 2*u-t ≤ (u-1)+(u-1) by omega)
  rw [Nat.add_mul] at hd
  omega

theorem threshold (ht : 2 ≤ t) (M : ℕ) : OnLattice F.raw (M * F.L) ↔ t ≤ M := by
  refine ⟨fun h => ?_, fun hm => F.works ht hm (fun _ => .fermion) F.tower.energy
    (fun i j => (F.tower.positive i j).le) F.tower.monotone⟩
  by_contra! hMt
  have hp : 0 < M := Nat.pos_of_ne_zero fun he => h.positive.ne' (by rw [he, zero_mul])
  let n := (t-1) / M
  obtain ⟨hn, hu, hut, h2⟩ := Sharp.quotient_window hp hMt
  have he := h.superadditive n n hn hn
  rw [show (n+n) * (M * F.L) = 2 * (n*M) * F.L by ring, ← Nat.mul_assoc n M F.L] at he
  exact (F.violation ht hu hut h2).not_ge he

theorem uniform (ht : 2 ≤ t) (k : ℕ) :
    Uniform.AllModes (unrestricted (Species t)) (restricted F.charge) k ↔
      ∃ M : ℕ, t ≤ M ∧ k = M * F.L := by
  constructor
  · intro h
    have hd := lcm_dvd ((uniform_iff _ F.hp _).mp h)
    rw [F.weights_eq, ← Finset.lcm_eq_lcm_image, F.lcm ht] at hd
    obtain ⟨M, hm⟩ := hd
    rw [Nat.mul_comm] at hm
    have hw : OnLattice F.raw k :=
      h (fun _ => .fermion) F.tower.energy (fun i j => (F.tower.positive i j).le) F.tower.monotone
    rw [hm] at hw
    exact ⟨M, (F.threshold ht M).mp hw, hm⟩
  · rintro ⟨M, hm, rfl⟩
    exact F.works ht hm

end Family

/-- The positive-only rule has sharp multiplier r-1 when negative-only weights
are allowed, even for one collection of divergent fermionic energies.
The final equivalence classifies unrestricted units under the uniform quantifier. -/
theorem sharp_positive (t : ℕ) (ht : 2 ≤ t) :
    ∃ (Q : (Species t → ℕ) →+ ℤ) (e : Species t → ℕ → ℝ),
      Q (particle none) = -1 ∧ (∀ i, 0 < Q (particle (some i))) ∧
      (∀ i j, 0 < e i j) ∧ (∀ i, Monotone (e i)) ∧ (∀ i, Tendsto (e i) atTop atTop) ∧
      let W := weights Q (particles (Species t))
      let L := W.lcm id
      let χ := unrestricted (Species t)
      let S := spectrum (fun _ => .fermion) χ (restricted Q) e
      W.card = t+1 ∧ (∀ q : ℤ, (S q).Nonempty) ∧ Attained S ∧
      (∀ M : ℕ, OnLattice S (M*L) ↔ t ≤ M) ∧
      (∀ k : ℕ, Uniform.AllModes χ (restricted Q) k ↔ ∃ M : ℕ, t ≤ M ∧ k = M*L) := by
  obtain ⟨d, hd⟩ := Egyptian.exists_isSylvesterEgyptian (t+1)
  let F : Family t := ⟨d, hd⟩
  refine ⟨F.charge, F.tower.energy, F.negative, fun i => ?_,
    F.tower.positive, F.tower.monotone, F.tower.diverges, ?_⟩
  · rw [F.positive]
    exact Int.natCast_pos.mpr (F.weight_pos _)
  · dsimp only
    rw [F.weights_eq, ← Finset.lcm_eq_lcm_image, F.lcm ht, card_image_of_injective _ F.injective,
      card_univ, Fintype.card_fin]
    exact ⟨rfl, F.occupied, F.attained, F.threshold ht, F.uniform ht⟩

end Occupation.Signed
