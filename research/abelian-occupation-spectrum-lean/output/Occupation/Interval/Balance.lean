module

public import Occupation.Interval.Discrete

@[expose] public section

/-! # Balancing two ground occupations without changing their sum -/

namespace Occupation.Interval

open Finset

theorem ground_convex (s : Statistic) {e : ℕ → ℝ} (he : Monotone e) :
    IsDiscreteConvex (s.ground e) := by
  apply isDiscreteConvex_iff_monotone_sub.mpr
  cases s with
  | boson => simp [Statistic.ground, add_mul, monotone_const]
  | fermion => simpa [Statistic.ground, sum_range_succ] using he

/-- Transfer any number of particles while the two new counts remain
between the two old ones. -/
theorem balance {g : ℕ → ℝ} (hg : IsDiscreteConvex g) (r a b : ℕ) :
    g (r+a) + g (r+b) ≤ g r + g (r+a+b) := by
  induction a generalizing r b with
  | zero => simp
  | succ a ih =>
    cases b with
    | zero => simp [add_comm]
    | succ b =>
      have ht := hg.add_le_add_of_lt (a := r) (b := r+a.succ+b.succ) (by omega)
      rw [show r+a.succ+b.succ-1 = r+1+a+b by omega] at ht
      rw [show r+a.succ = r+1+a by omega, show r+b.succ = r+1+b by omega]
      exact (ih (r+1) b).trans (by simpa only [show r+1+a = r+a.succ by omega] using ht)

/-- A split of the positive and negative differences, after the common
occupation has been set aside, is automatically a balancing transfer. -/
theorem exchange {g : ℕ → ℝ} (hg : IsDiscreteConvex g) {x y a b c d r s : ℕ}
    (hp : a+b = x-y) (hn : c+d = y-x) (hr : r+s = min x y) :
    g ((r+a)+(s+d)) + g ((r+c)+(s+b)) ≤ g x + g y := by
  rcases le_total x y with h | h
  · rw [show r+a+(s+d) = x+d by omega, show r+c+(s+b) = x+c by omega]
    exact (balance hg x d c).trans_eq (by rw [show x+d+c = y by omega])
  · rw [show r+a+(s+d) = y+a by omega, show r+c+(s+b) = y+b by omega]
    exact (balance hg y a b).trans_eq (by rw [show y+a+b = x by omega, add_comm])

end Occupation.Interval
