module

public import Occupation.Vendor.CountSelection
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Selecting whole blocks of signed charge

The capacity selection lemma comes from OpenAI math. The quotient/remainder
calculation in `selectCounts` adapts WeightedVeroneseExtraction at 231fff3d
(Apache-2.0, see vendor/README.md). Here the total is only bounded below.
The selected counts omit *all* remainders. This allows negative charges.
-/

namespace Occupation

open Finset

/-- A sufficient multiplier of a common multiple for `r` distinct positive weights. -/
def multiplier (r : ℕ) : ℕ := max 1 (r - 1)

/-- An executable expression. All callers supplying a spectrum exclude 0 from `W`. -/
def chargeUnit (W : Finset ℕ) : ℕ := multiplier W.card * W.lcm id

lemma multiplier_pos (r : ℕ) : 0 < multiplier r := by unfold multiplier; omega

lemma lcm_pos {W : Finset ℕ} (hW : 0 ∉ W) : 0 < W.lcm id :=
  Nat.pos_of_ne_zero <| Finset.lcm_ne_zero_iff.mpr fun _ hw h => hW (h ▸ hw)

lemma chargeUnit_pos {W : Finset ℕ} (hW : 0 ∉ W) : 0 < chargeUnit W :=
  Nat.mul_pos (multiplier_pos _) (lcm_pos hW)

private lemma selectCapacity {J : Type*} [Fintype J] (a : J → ℕ) (d : ℕ)
    (hd : d ≤ ∑ i, a i) : ∃ b : J → ℕ, (∀ i, b i ≤ a i) ∧ ∑ i, b i = d := by
  let e := Fintype.equivFin J
  obtain ⟨b, hb, hbSum⟩ :=
    OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Bounded.CountSelection.exists_bounded_counts_with_sum
      (fun i => a (e.symm i)) d ((e.symm.sum_comp a).symm ▸ hd)
  refine ⟨fun i => b (e i), fun i => ?_, (e.sum_comp b).trans hbSum⟩
  simpa using hb (e i)

/-- There are at least `d` pure blocks of weight `L` when the positive charge
covers `(d+t)L` and `t+1` covers the number of weight classes. -/
theorem selectCounts {J : Type*} [Fintype J] [Nonempty J]
    (w a : J → ℕ) (hw : ∀ i, 0 < w i) {L d t : ℕ}
    (hL : 0 < L) (hwL : ∀ i, w i ∣ L) (hr : Fintype.card J ≤ t + 1)
    (ha : (d + t) * L ≤ ∑ i, a i * w i) :
    ∃ b : J → ℕ, (∀ i, b i ≤ a i) ∧ ∑ i, b i * w i = d * L := by
  let q := fun i => L / w i
  let rem := fun i => a i % q i
  let quot := fun i => a i / q i
  have hq (i : J) : q i * w i = L := Nat.div_mul_cancel (hwL i)
  have hqpos (i : J) : 0 < q i := Nat.div_pos (Nat.le_of_dvd hL (hwL i)) (hw i)
  have hrem (i : J) : rem i * w i < L := by
    rw [← hq i]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (hqpos i)) (hw i)
  have hblocks (b : J → ℕ) : ∑ i, q i * b i * w i = L * ∑ i, b i := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun i _ => by rw [Nat.mul_right_comm, hq i]
  have hsplit : ∑ i, a i * w i = ∑ i, rem i * w i + L * ∑ i, quot i := by
    rw [← hblocks, ← Finset.sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [← Nat.add_mul, Nat.mod_add_div]
  have hremLt : ∑ i, rem i * w i < Fintype.card J * L := by
    simpa only [sum_const, card_univ, smul_eq_mul] using
      sum_lt_sum_of_nonempty (univ_nonempty : (univ : Finset J).Nonempty) (fun i _ => hrem i)
  have hcap : d ≤ ∑ i, quot i := by
    by_contra! hlt
    have hcount : Fintype.card J + ∑ i, quot i ≤ d + t := by omega
    have hle := Nat.mul_le_mul_left L hcount
    rw [Nat.mul_add, Nat.mul_comm L (Fintype.card J), Nat.mul_comm L (d + t)] at hle
    omega
  obtain ⟨b, hb, hsum⟩ := selectCapacity quot d hcap
  refine ⟨fun i => q i * b i, fun i => ?_, ?_⟩
  · exact (Nat.mul_le_mul_left _ (hb i)).trans (Nat.mul_div_le (a i) (q i))
  · rw [hblocks, hsum, Nat.mul_comm]

/-- Select *occurrences*, keeping the original labels even when several labels
have the same charge. All zero and negative occurrences stay in the complement. -/
theorem extract {ι : Type*} (s : Finset ι) (f : ι → ℤ) (W : Finset ℕ)
    (hne : W.Nonempty) (h0 : 0 ∉ W)
    (hw : ∀ i ∈ s, 0 < f i → (f i).toNat ∈ W)
    {L d t : ℕ} (hL : 0 < L) (hdiv : ∀ w ∈ W, w ∣ L) (hr : W.card ≤ t + 1)
    (htotal : (↑((d + t) * L) : ℤ) ≤ ∑ i ∈ s, f i) :
    ∃ u ⊆ s, (∀ i ∈ u, 0 < f i) ∧ ∑ i ∈ u, f i = ↑(d * L) := by
  classical
  let pool := fun w : ℕ => s.filter (fun i => (f i).toNat = w)
  have hpos (w : ℕ) (h : w ∈ W) : 0 < w := Nat.pos_of_ne_zero fun e => h0 (e ▸ h)
  have hvalue {w : ℕ} (h : w ∈ W) {i : ι} (hi : i ∈ pool w) : f i = (w : ℤ) := by
    have := (mem_filter.mp hi).2
    have := hpos w h
    omega
  have hsum (w : ℕ) (h : w ∈ W) (u : Finset ι) (hu : u ⊆ pool w) :
      ∑ i ∈ u, f i = (↑(u.card * w) : ℤ) := by
    rw [sum_congr rfl (g := fun _ => (w : ℤ)) (fun _ hi => hvalue h (hu hi)), sum_const,
      nsmul_eq_mul, Nat.cast_mul]
  have hcovered : (↑((d + t) * L) : ℤ) ≤ ↑(∑ w : W, (pool w).card * w.val) := by
    apply htotal.trans
    calc
      _ ≤ ∑ i ∈ s with (f i).toNat ∈ W, f i :=
        sum_le_sum_of_subset_of_nonpos (filter_subset _ _) fun i hi hi' =>
          le_of_not_gt fun hp => hi' (mem_filter.mpr ⟨hi, hw i hi hp⟩)
      _ = ∑ w ∈ W, ∑ i ∈ pool w, f i :=
        (sum_fiberwise_eq_sum_filter s W (fun i => (f i).toNat) f).symm
      _ = ↑(∑ w : W, (pool w).card * w.val) := by
        rw [sum_coe_sort W (fun w => (pool w).card * w), Nat.cast_sum]
        exact sum_congr rfl (fun w h => hsum w h _ Subset.rfl)
  let _ : Nonempty W := hne.to_subtype
  obtain ⟨b, hb, hbSum⟩ :=
    selectCounts (fun w : W => w.val) (fun w => (pool w).card) (fun w => hpos w w.property)
      hL (fun w => hdiv w w.property) (t := t) (d := d)
      (by simpa using hr) (by exact_mod_cast hcovered)
  choose u hu hcard using fun w : W => exists_subset_card_eq (hb w)
  have hdisj : Set.PairwiseDisjoint (↑(univ : Finset W)) u := by
    intro w _ v _ hne'
    exact disjoint_left.mpr fun _ hi hj => hne' <| Subtype.ext <|
      (mem_filter.mp (hu w hi)).2.symm.trans (mem_filter.mp (hu v hj)).2
  refine ⟨univ.biUnion u, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨w, _, hi⟩ := mem_biUnion.mp hi
    exact (mem_filter.mp (hu w hi)).1
  · intro i hi
    obtain ⟨w, _, hi⟩ := mem_biUnion.mp hi
    rw [hvalue w.property (hu w hi)]
    exact_mod_cast hpos w w.property
  · rw [sum_biUnion hdisj, ← hbSum, Nat.cast_sum]
    exact sum_congr rfl fun w _ => by rw [hsum w w.property _ (hu w), hcard w]

end Occupation
