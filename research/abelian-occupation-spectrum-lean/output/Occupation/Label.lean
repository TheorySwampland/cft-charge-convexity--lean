module

public import Occupation.Block
public import Occupation.Sector
public import Mathlib.Algebra.Group.Submonoid.Membership
public import Mathlib.Algebra.Group.Submonoid.Finsupp
public import Mathlib.GroupTheory.Finiteness

@[expose] public section

/-!
# A signed grading of a finitely generated commutative monoid

Addition concerns labels. No addition or multiplication of fermion configurations
is needed. An elementary lower-bound argument proves the lattice inequality.
A separate argument using Dickson's lemma proves attainment on *every* inhabited
fiber, even for noncoercive energies.
-/

namespace Occupation

open Finset

variable {Γ : Type*} [AddCommMonoid Γ]

def Generates (s : Finset Γ) : Prop := AddSubmonoid.closure (s : Set Γ) = ⊤

/-- Only distinct, strictly positive values count. A group structure or a
decidable equality on the label type is unnecessary. -/
def weights (Q : Γ →+ ℤ) (s : Finset Γ) : Finset ℕ :=
  (s.image fun g => (Q g).toNat).erase 0

@[simp] lemma zero_notMem_weights (Q : Γ →+ ℤ) (s : Finset Γ) : 0 ∉ weights Q s :=
  notMem_erase _ _

lemma mem_weights {s : Finset Γ} {Q : Γ →+ ℤ} {g : Γ}
    (hg : g ∈ s) (h : 0 < Q g) : (Q g).toNat ∈ weights Q s :=
  mem_erase.mpr ⟨by omega, mem_image_of_mem _ hg⟩

theorem Generates.positive {s : Finset Γ} (hs : Generates s) (Q : Γ →+ ℤ)
    (hp : ∃ x, 0 < Q x) : ∃ g ∈ s, 0 < Q g := by
  obtain ⟨x, hx⟩ := hp
  by_contra! h
  have hxc : x ∈ AddSubmonoid.closure (s : Set Γ) := by rw [hs]; trivial
  have hnon : ∀ z ∈ AddSubmonoid.closure (s : Set Γ), Q z ≤ 0 := by
    intro z hz
    induction hz using AddSubmonoid.closure_induction with
    | mem y hy => exact h y hy
    | zero => simp
    | add y z _ _ hy hz => rw [map_add]; exact add_nonpos hy hz
  exact hx.not_ge (hnon x hxc)

/-- A decomposition into indexed occurrences. Repeated labels are retained. -/
theorem sum_of_mem_closure {s : Finset Γ} {x : Γ} (hx : x ∈ AddSubmonoid.closure (s : Set Γ)) :
    ∃ n : ℕ, ∃ a : Fin n → Γ, (∀ i, a i ∈ s) ∧ ∑ i, a i = x := by
  obtain ⟨l, hl, he⟩ := AddSubmonoid.exists_list_of_mem_closure hx
  exact ⟨l.length, fun i => l[i.val], fun i => hl _ (List.getElem_mem i.isLt),
    (Fin.sum_univ_getElem l).trans he⟩

/-- Split an arbitrary high-charge label, even in the presence of relations. -/
theorem splitLabel {s : Finset Γ} (hs : Generates s) (Q : Γ →+ ℤ)
    (hp : ∃ x, 0 < Q x) {M L : ℕ} (hL : 0 < L)
    (hdiv : ∀ w ∈ weights Q s, w ∣ L) (hM : (weights Q s).card ≤ M + 1)
    (m n : ℕ) (hn : 0 < n) (x : Γ) (hx : Q x = ↑((m + n) * (M * L))) :
    ∃ y z, y + z = x ∧ Q y = ↑(m * (M * L)) ∧ Q z = ↑(n * (M * L)) := by
  obtain ⟨g, hg, hgpos⟩ := hs.positive Q hp
  obtain ⟨r, a, ha, hsum⟩ := sum_of_mem_closure (s := s) (x := x) (by rw [hs]; trivial)
  have hr : (weights Q s).card ≤ n * M + 1 :=
    hM.trans (Nat.add_le_add_right (Nat.le_mul_of_pos_left M hn) 1)
  have ht : (↑((m * M + n * M) * L) : ℤ) ≤ ∑ i, Q (a i) := by
    rw [← map_sum, hsum, hx, ← Nat.add_mul, Nat.mul_assoc]
  obtain ⟨u, -, -, hu⟩ := extract univ (fun i => Q (a i)) (weights Q s)
    ⟨_, mem_weights hg hgpos⟩ (zero_notMem_weights Q s) (fun i _ h => mem_weights (ha i) h)
    hL hdiv hr ht
  have he : (∑ i ∈ u, a i) + ∑ i ∈ uᶜ, a i = x := (sum_add_sum_compl _ a).trans hsum
  have hy : Q (∑ i ∈ u, a i) = ↑(m * (M * L)) := by
    rw [map_sum, hu, Nat.mul_assoc]
  refine ⟨_, _, he, hy, ?_⟩
  apply add_left_cancel (a := Q (∑ i ∈ u, a i))
  rw [← map_add, he, hx, hy, Nat.add_mul, Nat.cast_add]

/-- Any inhabited fiber of a finite presentation has an attained minimum.
The proof uses well-quasi-ordering on exponent vectors, not a gap in energy. -/
theorem label_attained {s : Finset Γ} (hs : Generates s) (Q : Γ →+ ℤ)
    (E : Γ → ℝ) (h0 : ∀ x, 0 ≤ E x) (hadd : ∀ x y, E x + E y ≤ E (x + y)) :
    Attained (levels Q E) := by
  classical
  let build := fun a : s → ℕ => ∑ i : s, a i • i.val
  have hsurj : Function.Surjective build := by
    intro x
    obtain ⟨a, he⟩ := AddSubmonoid.mem_closure_finset'.mp
      (show x ∈ AddSubmonoid.closure (s : Set Γ) by rw [hs]; trivial)
    exact ⟨a, he.symm⟩
  have hmono : Monotone (E ∘ build) := by
    intro a b hab
    let c := fun i => b i - a i
    have he : build b = build a + build c := by
      unfold build
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => by dsimp [c]; rw [← add_nsmul, Nat.add_sub_of_le (hab i)]
    change E (build a) ≤ E (build b)
    rw [he]
    exact (le_add_of_nonneg_right (h0 _)).trans (hadd _ _)
  apply attained_of_isPWO
  intro q
  apply ((Set.isPWO_of_wellQuasiOrderedLE (Set.univ : Set (s → ℕ))).image_of_monotone hmono).mono
  rintro _ ⟨x, _, rfl⟩
  obtain ⟨a, rfl⟩ := hsurj x
  exact ⟨a, Set.mem_univ _, rfl⟩

/-- The common multiple and its multiplier can be enlarged independently. -/
theorem label_onLattice_with {s : Finset Γ} (hs : Generates s) (Q : Γ →+ ℤ)
    (hp : ∃ x, 0 < Q x) (E : Γ → ℝ) (h0 : ∀ x, 0 ≤ E x)
    (hadd : ∀ x y, E x + E y ≤ E (x + y))
    {M L : ℕ} (hM : 0 < M) (hL : 0 < L)
    (hdiv : ∀ w ∈ weights Q s, w ∣ L) (hr : (weights Q s).card ≤ M + 1) :
    OnLattice (levels Q E) (M * L) := by
  obtain ⟨g, hg, hpos⟩ := hs.positive Q hp
  have hocc (n : ℕ) : (levels Q E ↑(n * (M * L))).Nonempty := by
    have hd : (Q g).toNat ∣ n * (M * L) :=
      dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (hdiv _ (mem_weights hg hpos)) _) _
    obtain ⟨b, hb⟩ := hd
    refine (levels_nonempty _ _ _).mpr ⟨b • g, ?_⟩
    rw [map_nsmul, nsmul_eq_mul, hb, Nat.cast_mul, Int.toNat_of_nonneg hpos.le, mul_comm]
  have hbd (q : ℤ) : BddBelow (levels Q E q) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, _, rfl⟩
    exact h0 x
  refine ⟨Nat.mul_pos hM hL, fun n _ => hocc n, ?_⟩
  intro m n _ hn
  apply le_csInf (hocc (m + n))
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, z, rfl, hy, hz⟩ := splitLabel hs Q hp hL hdiv hr m n hn x hx
  exact (add_le_add (csInf_le (hbd _) ⟨y, hy, rfl⟩)
    (csInf_le (hbd _) ⟨z, hz, rfl⟩)).trans (hadd y z)

/-- The signed label theorem with the distinct-weight formula. -/
theorem label_onLattice {s : Finset Γ} (hs : Generates s) (Q : Γ →+ ℤ)
    (hp : ∃ x, 0 < Q x) (E : Γ → ℝ) (h0 : ∀ x, 0 ≤ E x)
    (hadd : ∀ x y, E x + E y ≤ E (x + y)) :
    OnLattice (levels Q E) (chargeUnit (weights Q s)) :=
  label_onLattice_with hs Q hp E h0 hadd (multiplier_pos _) (lcm_pos (zero_notMem_weights Q s))
    (fun _ hw => Finset.dvd_lcm (f := id) hw) (by unfold multiplier; omega)

end Occupation
