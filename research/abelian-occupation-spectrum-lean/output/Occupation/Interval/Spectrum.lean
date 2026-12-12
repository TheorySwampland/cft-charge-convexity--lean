module

public import Occupation.Interval.Difference
public import Occupation.Absolute
public import Occupation.Uniform.Least

@[expose] public section

/-!
# Discrete convexity above every occupied charge

The common step depends on the constraints and the grading. Occupancy
of the starting sector suffices, even for negative starting charges.
-/

namespace Occupation.Interval

open Finset

/-- One step for all occupied origins and all pairs of increments. -/
structure OnResidues (S : ℤ → Set ℝ) (k : ℕ) : Prop where
  lattice : OnLattice S k
  occupied : ∀ q, (S q).Nonempty → ∀ n : ℕ, (S (q + ↑(n*k))).Nonempty
  compare : ∀ q, (S q).Nonempty → ∀ m n : ℕ,
    sInf (S (q + ↑(m*k))) + sInf (S (q + ↑(n*k))) ≤
      sInf (S q) + sInf (S (q + ↑((m+n)*k)))

theorem OnResidues.forward {S : ℤ → Set ℝ} {k : ℕ} (h : OnResidues S k)
    (q : ℤ) (hq : (S q).Nonempty) :
    Monotone (fun n : ℕ => sInf (S (q + ↑((n+1)*k))) - sInf (S (q + ↑(n*k)))) := by
  let f := fun n : ℕ => sInf (S (q + ↑(n*k)))
  apply (isDiscreteConvex_iff_monotone_sub (g := f)).mp
  intro n
  have hc := h.compare _ (h.occupied q hq n) 1 1
  rw [add_comm (f (n+2)) (f n)]
  simpa only [f, Nat.add_mul n, Nat.cast_add, add_assoc] using hc

theorem transfer {S T : ℤ → Set ℝ} (hr : Reduction S T) (ht : Attained T)
    {k : ℕ} (h : OnResidues T k) : OnResidues S k where
  lattice := hr.onLattice ht h.lattice
  occupied q hq n := (hr.nonempty_iff _).mpr (h.occupied q ((hr.nonempty_iff q).mp hq) n)
  compare q hq m n := by
    simp only [hr.inf_eq ht]
    exact h.compare q ((hr.nonempty_iff q).mp hq) m n

/-- A common magnitude bound for a difference charge, including both signs. -/
theorem splits_magnitude {Γ : Type*} [AddCommMonoid Γ] {s : Finset Γ} (hs : Generates s)
    (Q : Γ →+ ℤ) {M : ℕ} (hm : max 1 ((magnitudes Q s).card - 2) ≤ M) :
    SplitsAt Q (M * (magnitudes Q s).lcm id) := by
  let W := magnitudes Q s
  let L := W.lcm id
  have hL : 0 < L := lcm_pos (show 0 ∉ W from notMem_erase _ _)
  change max 1 (W.card - 2) ≤ M at hm
  change SplitsAt Q (M*L)
  refine ⟨Nat.mul_pos (by omega) hL, ?_⟩
  rintro x ⟨a, ha⟩ hx
  have hpos : 0 < a := by
    by_contra! hle
    exact hx.not_ge (ha.le.trans (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) hle))
  have hq : Q x = ↑(a.toNat * (M*L)) := by
    rw [Nat.cast_mul, Int.toNat_of_nonneg hpos.le, mul_comm, ha]
  by_cases h : a.toNat = 1
  · exact ⟨x, 0, add_zero _, by simpa [h] using hq⟩
  have he : Q x = ↑((M + (a.toNat-1)*M)*L) := by
    rw [Nat.add_comm M, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega), Nat.mul_assoc]
    exact hq
  have hr : W.card ≤ (a.toNat-1)*M + 2 := by
    have := Nat.le_mul_of_pos_left M (show 0 < a.toNat-1 by omega)
    omega
  obtain ⟨y, z, hyz, hy, _⟩ :=
    split_absolute hs Q hL (fun _ hw => Finset.dvd_lcm (f := id) hw) hr M x he
  exact ⟨y, z, hyz, hy⟩

variable {I A : Type*} [Fintype I] [AddCommGroup A]
  (σ : I → Statistic) (χ : (I → ℕ) →+ A) (Q : Kernel χ →+ ℤ) (e : I → ℕ → ℝ)
  (h0 : ∀ i j, 0 ≤ e i j) (he : ∀ i, Monotone (e i)) (hp : ∃ x, 0 < Q x)

include h0 he hp

theorem of_difference {k : ℕ} (h : SplitsAt (delta χ Q) k) :
    OnResidues (spectrum σ χ Q e) k := by
  have hr := spectrum_reduction σ χ Q e he
  have ht := labelEnergy_attained σ χ Q e h0 he
  apply transfer hr ht
  obtain ⟨s, hs⟩ := kernel_generators χ
  have hq := splits_original Q h
  let T := levels Q (labelEnergy σ χ e)
  have ht' (q : ℤ) (hocc : (T q).Nonempty) (n : ℕ) : (T (q + ↑(n*k))).Nonempty := by
    obtain ⟨x, hx⟩ := (levels_nonempty Q _ _).mp hocc
    obtain ⟨y, hy⟩ := hq.occupied hp n
    exact (levels_nonempty _ _ _).mpr ⟨x+y, by rw [map_add, hx, hy]⟩
  refine ⟨hq.onLattice hs hp _ (fun x => groundEnergy_nonneg σ e h0 x.val)
    (fun x y => groundEnergy_add σ e he x.val y.val), ht', ?_⟩
  intro q hocc m n
  obtain ⟨x, hx, vx⟩ := (ht _ (ht' q hocc (m+n))).1
  obtain ⟨y, hy, vy⟩ := (ht _ hocc).1
  change Q x = q + ↑((m+n)*k) at hx
  change Q y = q at hy
  have hd : delta χ Q (encode χ x y) = ↑((m+n)*k) := by
    rw [delta_encode, hx, hy, add_sub_cancel_left]
  obtain ⟨u, v, huv, hu, hv⟩ := h.split m n _ hd
  have h1 : Q (mix χ u v) = q + ↑(m*k) := by rw [mix_charge Q huv, hy, hu]
  have h2 : Q (mix χ v u) = q + ↑(n*k) := by
    rw [mix_charge Q ((add_comm v u).trans huv), hy, hv]
  have ha := (ht _ (ht' q hocc m)).2 ⟨mix χ u v, h1, rfl⟩
  have hb := (ht _ (ht' q hocc n)).2 ⟨mix χ v u, h2, rfl⟩
  exact (add_le_add ha hb).trans ((mix_energy σ e he huv).trans_eq
    (by rw [vx, vy, add_comm]))

theorem intervalSpectrum :
    (∃ s : Finset (Triple χ), Generates s) ∧
    ∀ s : Finset (Triple χ), Generates s →
      OnResidues (spectrum σ χ Q e) (absoluteUnit (magnitudes (delta χ Q) s)) :=
  ⟨kernel_generators _, fun _ hs => of_difference σ χ Q e h0 he hp (splits_magnitude hs _ le_rfl)⟩

/-- The least uniform unit of the auxiliary problem is a valid step here.
No minimality among steps in the original problem is implied. -/
theorem searchedStep [DecidableEq I] [DecidableEq A] {s : Finset (Triple χ)} (hs : Generates s) :
    OnResidues (spectrum σ χ Q e) (Uniform.leastUnit (doubled χ) (delta χ Q) s) := by
  have h := Uniform.leastUnit_spec (doubled χ) (delta χ Q) hs (delta_pos χ Q hp)
  apply of_difference σ χ Q e h0 he hp
  exact (Uniform.all_iff_splits (delta_pos χ Q hp)).mp h.1

end Occupation.Interval
