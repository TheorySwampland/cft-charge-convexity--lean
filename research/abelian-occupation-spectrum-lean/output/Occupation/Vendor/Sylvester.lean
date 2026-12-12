/-
Extract from Google DeepMind PaperLib at 6fbdced1be1cb1154052f19f5ca64052e32dc819.
Apache-2.0. See vendor/README.md and vendor/deepmind/LICENSE.
The local namespace and imports isolate the integer Sylvester–Znám results.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Occupation.Egyptian

open Finset

/-! ### Definition and equivalent formulations -/

/-- A tuple `y : Fin n → ℕ` solves the **Sylvester–Znám Egyptian fraction equation** if every
entry is positive and $\prod_i y_i = \sum_i \prod_{j \ne i} y_j + 1$, equivalently
$\sum_i 1/y_i + 1/\prod_i y_i = 1$ in any characteristic-zero field. -/
def IsSylvesterEgyptian {n : ℕ} (y : Fin n → ℕ) : Prop :=
  (∀ i, 0 < y i) ∧ ∏ i, y i = (∑ i, ∏ j ∈ univ.erase i, y j) + 1

/-- Definitional unfolding lemma for `Nat.IsSylvesterEgyptian`. -/
theorem isSylvesterEgyptian_def {n : ℕ} {y : Fin n → ℕ} :
    IsSylvesterEgyptian y ↔
      (∀ i, 0 < y i) ∧ ∏ i, y i = (∑ i, ∏ j ∈ univ.erase i, y j) + 1 :=
  (Iff.rfl)

/-- Every coordinate of a Sylvester–Znám solution is strictly positive. -/
theorem IsSylvesterEgyptian.pos {n : ℕ} {y : Fin n → ℕ} (h : IsSylvesterEgyptian y)
    (i : Fin n) : 0 < y i :=
  h.1 i

/-- The defining integer product-sum identity of a Sylvester–Znám solution. -/
theorem IsSylvesterEgyptian.eq {n : ℕ} {y : Fin n → ℕ} (h : IsSylvesterEgyptian y) :
    ∏ i, y i = (∑ i, ∏ j ∈ univ.erase i, y j) + 1 :=
  h.2

/-- Strict positivity of every entry follows automatically from the natural-number product-sum
identity $\prod_i y_i = \sum_i \prod_{j \ne i} y_j + 1$. -/
theorem isSylvesterEgyptian_iff_prod_eq {n : ℕ} {y : Fin n → ℕ} :
    IsSylvesterEgyptian y ↔ ∏ i, y i = (∑ i, ∏ j ∈ univ.erase i, y j) + 1 := by
  refine ⟨fun h ↦ h.eq, fun h ↦ ⟨fun i ↦ ?_, h⟩⟩
  by_contra h0
  have hprod0 : ∏ j, y j = 0 := prod_eq_zero (mem_univ i) (Nat.eq_zero_of_not_pos h0)
  omega

/-- The empty tuple vacuously solves the Sylvester–Znám equation ($1 = 0 + 1$). -/
@[simp]
theorem isSylvesterEgyptian_fin_zero (y : Fin 0 → ℕ) : IsSylvesterEgyptian y := by
  simp [isSylvesterEgyptian_iff_prod_eq]


private lemma prod_comp_equiv {m n : ℕ} (y : Fin n → ℕ) (e : Fin m ≃ Fin n) :
    ∏ i, y (e i) = ∏ i, y i :=
  Fintype.prod_equiv e (fun i ↦ y (e i)) y fun _ ↦ rfl

private lemma sum_prod_erase_comp_equiv {m n : ℕ} (y : Fin n → ℕ) (e : Fin m ≃ Fin n) :
    ∑ i, ∏ j ∈ univ.erase i, y (e j) = ∑ i, ∏ j ∈ univ.erase i, y j := by
  refine Fintype.sum_equiv e _ _ fun i ↦ ?_
  refine prod_nbij e (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ e.injective h) (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [mem_erase, mem_univ, and_true] at hj ⊢
    exact fun h ↦ hj (e.injective h)
  · simp only [mem_coe, mem_erase, mem_univ, and_true] at hj
    refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
    simp only [mem_coe, mem_erase, mem_univ, and_true]
    exact fun h ↦ hj (by simpa [h] using (e.apply_symm_apply j).symm)

/-! ### Core arithmetic properties -/

/-- Every entry of a Sylvester–Znám solution satisfies $y_i \ge 2$. -/
theorem IsSylvesterEgyptian.two_le {n : ℕ} {y : Fin n → ℕ} (h : IsSylvesterEgyptian y)
    (i : Fin n) : 2 ≤ y i := by
  by_contra hlt
  have hpos := h.pos i
  have hy1 : y i = 1 := by omega
  have hprod : ∏ j, y j = ∏ j ∈ univ.erase i, y j := by
    rw [← mul_prod_erase univ y (mem_univ i), hy1, one_mul]
  have hle : ∏ j ∈ univ.erase i, y j ≤ ∑ k, ∏ j ∈ univ.erase k, y j :=
    single_le_sum (f := fun k ↦ ∏ j ∈ univ.erase k, y j) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
  have := h.eq
  omega

/-- Znám divisibility: for every coordinate $i$, $y_i$ divides $(\prod_{j \ne i} y_j) + 1$. -/
theorem IsSylvesterEgyptian.dvd_prod_erase_add_one {n : ℕ} {y : Fin n → ℕ}
    (h : IsSylvesterEgyptian y) (i : Fin n) :
    y i ∣ (∏ j ∈ univ.erase i, y j) + 1 := by
  have hdvd_prod : y i ∣ ∏ j, y j := dvd_prod_of_mem y (mem_univ i)
  have hdvd_rest : y i ∣ ∑ k ∈ univ.erase i, ∏ j ∈ univ.erase k, y j :=
    dvd_sum fun k hk ↦
      dvd_prod_of_mem y (mem_erase.mpr ⟨(mem_erase.mp hk).1.symm, mem_univ i⟩)
  have hsplit :
      ∏ j, y j =
        (∑ k ∈ univ.erase i, ∏ j ∈ univ.erase k, y j) + ((∏ j ∈ univ.erase i, y j) + 1) := by
    rw [h.eq, ← add_sum_erase univ (fun k ↦ ∏ j ∈ univ.erase k, y j) (mem_univ i)]
    omega
  rw [hsplit] at hdvd_prod
  exact (Nat.dvd_add_right hdvd_rest).mp hdvd_prod

/-- Distinct entries of a Sylvester–Znám solution are pairwise coprime. -/
theorem IsSylvesterEgyptian.pairwise_coprime {n : ℕ} {y : Fin n → ℕ}
    (h : IsSylvesterEgyptian y) :
    Pairwise fun i j ↦ Nat.Coprime (y i) (y j) := by
  intro i j hij
  rw [Nat.coprime_iff_gcd_eq_one]
  set d := Nat.gcd (y i) (y j)
  have hd_prod : d ∣ ∏ k ∈ univ.erase i, y k :=
    dvd_trans (Nat.gcd_dvd_right _ _)
      (dvd_prod_of_mem y (mem_erase.mpr ⟨hij.symm, mem_univ j⟩))
  have hd_succ : d ∣ (∏ k ∈ univ.erase i, y k) + 1 :=
    dvd_trans (Nat.gcd_dvd_left _ _) (h.dvd_prod_erase_add_one i)
  exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right hd_prod).mp hd_succ)

/-- All entries of a Sylvester–Znám solution are pairwise distinct. -/
theorem IsSylvesterEgyptian.injective {n : ℕ} {y : Fin n → ℕ} (h : IsSylvesterEgyptian y) :
    Function.Injective y := by
  intro i j hij
  by_contra hne
  have hcop : Nat.Coprime (y i) (y i) := by simpa [hij] using h.pairwise_coprime hne
  have h1 : y i = 1 := by simpa [Nat.gcd_self] using hcop.gcd_eq_one
  have := h.two_le i
  omega

/-! ### `Fin.cons` / `Fin.snoc` recurrences and the Sylvester extension -/

private lemma prod_cons {n : ℕ} (z : ℕ) (t : Fin n → ℕ) :
    ∏ i : Fin (n + 1), Fin.cons z t i = z * ∏ i, t i := by
  rw [Fin.prod_univ_succ]; simp

private lemma prod_erase_cons_zero {n : ℕ} (z : ℕ) (t : Fin n → ℕ) :
    ∏ j ∈ univ.erase (0 : Fin (n + 1)), Fin.cons z t j = ∏ j, t j := by
  symm
  refine prod_nbij Fin.succ (fun j _ ↦ by simp [Fin.succ_ne_zero])
    (fun _ _ _ _ h ↦ Fin.succ_injective _ h) (fun j hj ↦ ?_) (fun _ _ ↦ by simp)
  simp only [mem_coe, mem_erase, mem_univ, and_true] at hj
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
  · exact (hj rfl).elim
  · exact ⟨k, mem_coe.mpr (mem_univ k), rfl⟩

private lemma prod_erase_cons_succ {n : ℕ} (z : ℕ) (t : Fin n → ℕ) (k : Fin n) :
    ∏ j ∈ univ.erase k.succ, Fin.cons z t j = z * ∏ j ∈ univ.erase k, t j := by
  have h0 : (0 : Fin (n + 1)) ∈ univ.erase k.succ :=
    mem_erase.mpr ⟨(Fin.succ_ne_zero k).symm, mem_univ 0⟩
  rw [← mul_prod_erase _ _ h0, Fin.cons_zero]
  congr 1; symm
  refine prod_nbij Fin.succ (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ Fin.succ_injective _ h)
    (fun j hj ↦ ?_) (fun _ _ ↦ by simp)
  · simp only [mem_erase, mem_univ, and_true] at hj ⊢
    exact ⟨Fin.succ_ne_zero j, fun h ↦ hj (Fin.succ_injective _ h)⟩
  · simp only [mem_coe, mem_erase, mem_univ, and_true] at hj
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨m, rfl⟩
    · exact (hj.1 rfl).elim
    · refine ⟨m, ?_, rfl⟩
      simp only [mem_coe, mem_erase, mem_univ, and_true]
      exact fun h ↦ hj.2 (congrArg Fin.succ h)

private lemma sum_prod_erase_cons {n : ℕ} (z : ℕ) (t : Fin n → ℕ) :
    ∑ i : Fin (n + 1), ∏ j ∈ univ.erase i, Fin.cons z t j =
      (∏ i, t i) + z * ∑ i, ∏ j ∈ univ.erase i, t j := by
  rw [Fin.sum_univ_succ, prod_erase_cons_zero]
  congr 1; simp_rw [prod_erase_cons_succ, ← mul_sum]

private def rotateLastEquiv (n : ℕ) : Fin (n + 1) ≃ Fin (n + 1) where
  toFun := Fin.cases (Fin.last n) Fin.castSucc
  invFun := Fin.lastCases 0 Fin.succ
  left_inv i := by refine Fin.cases ?_ (fun k ↦ ?_) i <;> simp
  right_inv i := by refine Fin.lastCases ?_ (fun k ↦ ?_) i <;> simp

private lemma snoc_comp_rotateLastEquiv {n : ℕ} (y : Fin n → ℕ) (z : ℕ) :
    Fin.snoc y z ∘ rotateLastEquiv n = Fin.cons z y := by
  ext i; refine Fin.cases ?_ (fun k ↦ ?_) i <;> simp [rotateLastEquiv]

private lemma prod_snoc {n : ℕ} (y : Fin n → ℕ) (z : ℕ) :
    ∏ i : Fin (n + 1), Fin.snoc y z i = (∏ i, y i) * z := by
  rw [← prod_comp_equiv (Fin.snoc y z) (rotateLastEquiv n)]
  change ∏ i, (Fin.snoc y z ∘ rotateLastEquiv n) i = _
  rw [snoc_comp_rotateLastEquiv, prod_cons, mul_comm]

private lemma sum_prod_erase_snoc {n : ℕ} (y : Fin n → ℕ) (z : ℕ) :
    ∑ i : Fin (n + 1), ∏ j ∈ univ.erase i, Fin.snoc y z j =
      (∑ i, ∏ j ∈ univ.erase i, y j) * z + ∏ i, y i := by
  rw [← sum_prod_erase_comp_equiv (Fin.snoc y z) (rotateLastEquiv n)]
  change ∑ i, ∏ j ∈ univ.erase i, (Fin.snoc y z ∘ rotateLastEquiv n) j = _
  rw [snoc_comp_rotateLastEquiv, sum_prod_erase_cons]; ring

/-- **Sylvester extension step**: appending $1 + \prod_i y_i$ to any Sylvester–Znám solution yields
a Sylvester–Znám solution of length $n + 1$. -/
theorem IsSylvesterEgyptian.snoc_prod_add_one {n : ℕ} {y : Fin n → ℕ}
    (h : IsSylvesterEgyptian y) :
    IsSylvesterEgyptian (Fin.snoc y ((∏ i, y i) + 1)) := by
  rw [isSylvesterEgyptian_iff_prod_eq, prod_snoc, sum_prod_erase_snoc, h.eq]
  ring


/-- Unrestricted existence: for every $n \in \mathbb{N}$, there exists a Sylvester–Znám solution
of length $n$ (generated iteratively by the Sylvester sequence $2, 3, 7, 43, \dots$). -/
theorem exists_isSylvesterEgyptian (n : ℕ) :
    ∃ y : Fin n → ℕ, IsSylvesterEgyptian y := by
  induction n with
  | zero => exact ⟨Fin.elim0, isSylvesterEgyptian_fin_zero _⟩
  | succ n ih =>
    rcases ih with ⟨y, hy⟩
    exact ⟨Fin.snoc y ((∏ i, y i) + 1), hy.snoc_prod_add_one⟩

end Occupation.Egyptian
