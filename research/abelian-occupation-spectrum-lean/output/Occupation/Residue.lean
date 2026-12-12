module

public import Occupation.Block
public import Mathlib.Data.Int.DivMod

@[expose] public section

/-!
# Complementary residues and absolute weights

When every nonzero charge magnitude divides L, t L units of signed charge
already contain an all-positive block of weight L for t ≥ r - 1, t > 0.
Here r counts distinct nonzero magnitudes, including the negative-only ones.
This gives another sufficient unit and reduces the multiplier in the
conjugate-pair setting.
-/

namespace Occupation

open Finset

/-- For a positive partition of L with each part smaller than L, some
multiple reduced termwise modulo L has sum L and fits into the complementary
capacities. If a coordinate overflows strictly, adding the original vector
and reducing again preserves the sum L. This cannot continue up to multiple L. -/
theorem complementary_residues {J : Type*} (s : Finset J) (a : J → ℤ) (L : ℤ)
    (hL : 0 < L) (ha : ∀ i ∈ s, 0 < a i ∧ a i < L) (hs : ∑ i ∈ s, a i = L) :
    ∃ n : ℕ, (∑ i ∈ s, ((n : ℤ) * a i) % L) = L ∧
      ∀ i ∈ s, ((n : ℤ) * a i) % L ≤ L - a i := by
  classical
  let b (n : ℕ) (i : J) := ((n : ℤ) * a i) % L
  have hb (n : ℕ) (i : J) : 0 ≤ b n i ∧ b n i < L :=
    ⟨Int.emod_nonneg _ hL.ne', Int.emod_lt_of_pos _ hL⟩
  have hsuc (n : ℕ) (i : J) : b (n+1) i = (b n i + a i) % L := by
    simp only [b, Nat.cast_add, Nat.cast_one, add_mul, one_mul, Int.emod_add_emod]
  by_contra hnone
  have loop : ∀ n : ℕ, (∑ i ∈ s, b (n+1) i) = L := by
    intro n
    induction n with
    | zero =>
      refine (sum_congr rfl ?_).trans hs
      intro i hi
      simp only [b, Nat.zero_add, Nat.cast_one, one_mul]
      exact Int.emod_eq_of_lt (ha i hi).1.le (ha i hi).2
    | succ n ih =>
      let v (i : J) := b (n+1) i + a i
      obtain ⟨j, hj, hover⟩ : ∃ j ∈ s, L < v j := by
        by_contra! h
        apply hnone
        refine ⟨n+1, ih, ?_⟩
        intro i hi
        exact le_sub_iff_add_le.mpr (h i hi)
      have hn (i : J) (hi : i ∈ s) : 0 ≤ v i := add_nonneg (hb _ _).1 (ha i hi).1.le
      have hsum : ∑ i ∈ s, v i = L + L := by
        unfold v
        rw [sum_add_distrib, ih, hs]
      have herase := (sum_erase_add s v hj).trans hsum
      have hrest : ∑ i ∈ s.erase j, b (n.succ + 1) i = ∑ i ∈ s.erase j, v i := by
        apply sum_congr rfl
        intro i hi
        have hle := single_le_sum (f := v) (fun k hk => hn k (mem_of_mem_erase hk)) hi
        have hlt : v i < L := by omega
        rw [hsuc]
        exact Int.emod_eq_of_lt (hn i (mem_of_mem_erase hi)) hlt
      have hjmod : b (n.succ + 1) j = v j - L := by
        rw [hsuc]
        change v j % L = v j - L
        rw [← Int.sub_emod_right (v j) L]
        apply Int.emod_eq_of_lt
        · omega
        · have hlt := (ha j hj).2
          have hlt' := (hb (n+1) j).2
          unfold v
          omega
      rw [← sum_erase_add _ _ hj, hrest, hjmod]
      omega
  have hz := loop (L.toNat - 1)
  rw [Nat.sub_add_cancel (show 1 ≤ L.toNat by omega)] at hz
  simp [b, Int.toNat_of_nonneg hL.le] at hz
  omega

private theorem select_equal {ι : Type*} (s : Finset ι) (f : ι → ℤ) (w : ℕ)
    (hw : 0 < w) (h : ∀ i ∈ s, f i = ↑w) {b : ℤ} (hb : 0 ≤ b)
    (hd : (w : ℤ) ∣ b) (hle : b ≤ (s.card : ℤ) * w) :
    ∃ u ⊆ s, ∑ i ∈ u, f i = b := by
  obtain ⟨k, rfl⟩ := hd
  have hw' : 0 < (w : ℤ) := by omega
  have hk : 0 ≤ k := by
    by_contra! hn
    exact (mul_neg_of_pos_of_neg hw' hn).not_ge hb
  rw [mul_comm (s.card : ℤ)] at hle
  have hcard := le_of_mul_le_mul_left hle hw'
  obtain ⟨u, hu, hc⟩ := exists_subset_card_eq (show k.toNat ≤ s.card by omega)
  refine ⟨u, hu, ?_⟩
  rw [sum_congr rfl (g := fun _ => (w : ℤ)) (fun i hi => h i (hu hi)), sum_const,
    nsmul_eq_mul, hc, Int.toNat_of_nonneg hk, mul_comm]

/-- A block of positive occurrences can be extracted even from a signed
sequence. Unlike `extract`, this lemma requires the divisibility and cardinality
tests to include the absolute values of negative weights. -/
theorem extract_absolute {ι : Type*} (s : Finset ι) (f : ι → ℤ) (W : Finset ℕ)
    (h0 : 0 ∉ W) (hw : ∀ i ∈ s, f i ≠ 0 → (f i).natAbs ∈ W)
    {L t : ℕ} (hL : 0 < L) (hdiv : ∀ w ∈ W, w ∣ L) (ht : 0 < t)
    (hr : W.card ≤ t + 1) (htotal : ∑ i ∈ s, f i = ↑(t * L)) :
    ∃ u ⊆ s, (∀ i ∈ u, 0 < f i) ∧ ∑ i ∈ u, f i = (L : ℤ) := by
  classical
  let pool (w : ℕ) := s.filter fun i => f i = (w : ℤ)
  let fiber (w : ℕ) := s.filter fun i => (f i).natAbs = w
  let net (w : ℕ) := ∑ i ∈ fiber w, f i
  have hsum : ∑ w ∈ W, net w = ↑(t * L) := by
    unfold net fiber
    rw [sum_fiberwise_eq_sum_filter, sum_filter_of_ne hw, htotal]
  have hne : W.Nonempty := by
    by_contra! he
    rw [he, sum_empty] at hsum
    exact (Int.natCast_pos.mpr (Nat.mul_pos ht hL)).ne hsum
  have hwpos (w : ℕ) (h : w ∈ W) : 0 < w := Nat.pos_of_ne_zero fun e => h0 (e ▸ h)
  have hwL (w : ℕ) (h : w ∈ W) : (w : ℤ) ∣ (L : ℤ) := by exact_mod_cast hdiv w h
  have hcap (w : ℕ) (_h : w ∈ W) : net w ≤ ((pool w).card : ℤ) * w := by
    have hsub : pool w ⊆ fiber w := by
      intro i hi
      obtain ⟨hi, he⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hi, by rw [he, Int.natAbs_natCast]⟩
    calc
      net w ≤ ∑ i ∈ pool w, f i := by
        apply sum_le_sum_of_subset_of_nonpos hsub
        intro i hi hni
        obtain ⟨hi, ha⟩ := mem_filter.mp hi
        exact le_of_not_gt fun hp => hni (mem_filter.mpr ⟨hi, by omega⟩)
      _ = _ := by
        rw [sum_congr rfl (g := fun _ => (w : ℤ)) (fun _ hi => (mem_filter.mp hi).2),
          sum_const, nsmul_eq_mul]
  have hchoose (w : ℕ) (h : w ∈ W) (b : ℤ) (hb : 0 ≤ b) (hd : (w : ℤ) ∣ b)
      (hle : b ≤ net w) : ∃ u ⊆ pool w, ∑ i ∈ u, f i = b :=
    select_equal _ f w (hwpos w h) (fun _ hi => (mem_filter.mp hi).2)
      hb hd (hle.trans (hcap w h))
  by_cases hall : ∀ w ∈ W, net w < (L : ℤ)
  · let gap (w : ℕ) := (L : ℤ) - net w
    have hgp (w : ℕ) (h : w ∈ W) : 0 < gap w := sub_pos.mpr (hall w h)
    have hg : ∑ w ∈ W, gap w = (W.card : ℤ) * L - (t : ℤ) * L := by
      unfold gap
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hsum, Nat.cast_mul]
    have hcard : W.card = t + 1 := by
      have hpos := sum_pos hgp hne
      rw [hg, sub_pos] at hpos
      have := lt_of_mul_lt_mul_right hpos (Int.natCast_nonneg L)
      omega
    have hgL : ∑ w ∈ W, gap w = (L : ℤ) := by
      rw [hg, hcard, Nat.cast_add, Nat.cast_one]
      ring
    have hsmall (w : ℕ) (h : w ∈ W) : 0 < gap w ∧ gap w < (L : ℤ) := by
      have hn : (W.erase w).Nonempty := card_pos.mp (by rw [card_erase_of_mem h, hcard]; omega)
      have hpos := sum_pos (fun i hi => hgp i (mem_of_mem_erase hi)) hn
      have he := (sum_erase_add W gap h).trans hgL
      exact ⟨hgp w h, by omega⟩
    obtain ⟨n, hn, hfit⟩ := complementary_residues W gap L (by omega) hsmall hgL
    have hd (w : ℕ) (h : w ∈ W) : (w : ℤ) ∣ ((n : ℤ) * gap w) % (L : ℤ) := by
      have hdnet : (w : ℤ) ∣ net w := by
        apply Finset.dvd_sum
        intro i hi
        have he := (mem_filter.mp hi).2
        rcases (show f i = ↑w ∨ f i = -(w : ℤ) by omega) with hh | hh <;> simp [hh]
      have hdg : (w : ℤ) ∣ gap w := dvd_sub (hwL w h) hdnet
      apply Int.dvd_of_emod_eq_zero
      rw [Int.emod_emod_of_dvd _ (hwL w h)]
      exact Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_right hdg _)
    choose u hu hval using fun w : W =>
      hchoose w w.property _ (Int.emod_nonneg _ (by omega)) (hd w w.property)
        (by simpa [gap] using hfit w w.property)
    have hdisj : Set.PairwiseDisjoint (↑(univ : Finset W)) u := by
      intro w _ v _ hne'
      apply disjoint_left.mpr
      intro i hi hj
      have he := (mem_filter.mp (hu w hi)).2.symm.trans (mem_filter.mp (hu v hj)).2
      exact hne' (Subtype.ext (by exact_mod_cast he))
    refine ⟨univ.biUnion u, ?_, ?_, ?_⟩
    · intro i hi
      obtain ⟨w, _, hi⟩ := mem_biUnion.mp hi
      exact (mem_filter.mp (hu w hi)).1
    · intro i hi
      obtain ⟨w, _, hi⟩ := mem_biUnion.mp hi
      rw [(mem_filter.mp (hu w hi)).2]
      exact_mod_cast hwpos w w.property
    · rw [sum_biUnion hdisj]
      exact (sum_congr rfl (fun w _ => hval w)).trans
        ((sum_coe_sort W (fun w => ((n : ℤ) * gap w) % (L : ℤ))).trans hn)
  · push Not at hall
    obtain ⟨w, h, hle⟩ := hall
    obtain ⟨u, hu, hv⟩ := hchoose w h L (by omega) (hwL w h) hle
    refine ⟨u, hu.trans (filter_subset _ _), ?_, hv⟩
    intro i hi
    rw [(mem_filter.mp (hu hi)).2]
    exact_mod_cast hwpos w h

end Occupation
