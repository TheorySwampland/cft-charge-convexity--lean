module

public import Occupation.Interval.Balance
public import Occupation.Uniform.Split

@[expose] public section

/-!
# Charge differences with a common admissible completion

Each triple records its common part first, then the excesses of the first
and second endpoint. Only the two completed counts must be admissible.
No integer grading on a larger group or monoid is used.
-/

namespace Occupation.Interval

open Finset

abbrev Slot (I : Type*) := I ⊕ I ⊕ I

variable {I A : Type*} [AddCommGroup A]

def left : (Slot I → ℕ) →+ (I → ℕ) where
  toFun u := fun i => u (.inl i) + u (.inr (.inl i))
  map_zero' := by ext; simp
  map_add' u v := by ext; simp [add_add_add_comm]

def right : (Slot I → ℕ) →+ (I → ℕ) where
  toFun u := fun i => u (.inl i) + u (.inr (.inr i))
  map_zero' := by ext; simp
  map_add' u v := by ext; simp [add_add_add_comm]

def pack (x y : I → ℕ) : Slot I → ℕ :=
  Sum.elim (fun i => min (x i) (y i))
    (Sum.elim (fun i => x i - y i) (fun i => y i - x i))

theorem left_pack (x y : I → ℕ) : left (pack x y) = x := by
  funext i
  change min (x i) (y i) + (x i - y i) = x i
  omega

theorem right_pack (x y : I → ℕ) : right (pack x y) = y := by
  funext i
  change min (x i) (y i) + (y i - x i) = y i
  omega

variable (χ : (I → ℕ) →+ A)

def doubled : (Slot I → ℕ) →+ A × A := (χ.comp left).prod (χ.comp right)

abbrev Triple := Kernel (doubled χ)

def first : Triple χ →+ Kernel χ where
  toFun u := ⟨left u.val, congrArg Prod.fst (show doubled χ u.val = 0 from u.property)⟩
  map_zero' := Subtype.ext (map_zero left)
  map_add' _ _ := Subtype.ext (map_add left _ _)

def second : Triple χ →+ Kernel χ where
  toFun u := ⟨right u.val, congrArg Prod.snd (show doubled χ u.val = 0 from u.property)⟩
  map_zero' := Subtype.ext (map_zero right)
  map_add' _ _ := Subtype.ext (map_add right _ _)

def encode (x y : Kernel χ) : Triple χ :=
  ⟨pack x.val y.val, by
    change (χ (left _), χ (right _)) = (0, 0)
    rw [left_pack, right_pack]
    exact Prod.ext x.property y.property⟩

@[simp] theorem first_encode (x y : Kernel χ) : first χ (encode χ x y) = x :=
  Subtype.ext (left_pack x.val y.val)

@[simp] theorem second_encode (x y : Kernel χ) : second χ (encode χ x y) = y :=
  Subtype.ext (right_pack x.val y.val)

def mix (u v : Triple χ) := first χ u + second χ v

variable (Q : Kernel χ →+ ℤ)

def delta : Triple χ →+ ℤ := Q.comp (first χ) - Q.comp (second χ)

theorem delta_encode (x y : Kernel χ) : delta χ Q (encode χ x y) = Q x - Q y := by
  simp [delta]

theorem delta_pos (hp : ∃ x, 0 < Q x) : ∃ p, 0 < delta χ Q p := by
  obtain ⟨x, hx⟩ := hp
  exact ⟨encode χ x 0, by simpa [delta_encode] using hx⟩

variable {χ} {x y : Kernel χ} {u v : Triple χ}

theorem mix_charge (h : u+v = encode χ x y) :
    Q (mix χ u v) = Q y + delta χ Q u := by
  have hy := congrArg (second χ) h
  rw [map_add, second_encode] at hy
  rw [mix, ← hy, map_add, map_add]
  change _ = _ + (Q (first χ u) - Q (second χ u))
  omega

theorem mix_sum (h : u+v = encode χ x y) :
    mix χ u v + mix χ v u = x+y := by
  have hx := congrArg (first χ) h
  have hy := congrArg (second χ) h
  rw [map_add, first_encode] at hx
  rw [map_add, second_encode] at hy
  unfold mix
  rw [add_add_add_comm, add_comm (second χ v), hx, hy]

theorem splits_original {k : ℕ} (h : SplitsAt (delta χ Q) k) : SplitsAt Q k := by
  refine ⟨h.1, fun x hd hp => ?_⟩
  have he : delta χ Q (encode χ x 0) = Q x := by rw [delta_encode, map_zero, sub_zero]
  obtain ⟨a, b, hab, ha⟩ := h.2 (encode χ x 0) (he.symm ▸ hd) (by rwa [he])
  exact ⟨mix χ a b, mix χ b a, by rw [mix_sum hab, add_zero],
    by rw [mix_charge Q hab, map_zero, zero_add, ha]⟩

variable [Fintype I]

theorem mix_energy (σ : I → Statistic) (e : I → ℕ → ℝ) (he : ∀ i, Monotone (e i))
    (h : u+v = encode χ x y) :
    labelEnergy σ χ e (mix χ u v) + labelEnergy σ χ e (mix χ v u) ≤
      labelEnergy σ χ e x + labelEnergy σ χ e y := by
  unfold labelEnergy groundEnergy
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hp : u.val (.inr (.inl i)) + v.val (.inr (.inl i)) = x.val i - y.val i :=
    congrArg (fun p : Triple χ => p.val (.inr (.inl i))) h
  have hn : u.val (.inr (.inr i)) + v.val (.inr (.inr i)) = y.val i - x.val i :=
    congrArg (fun p : Triple χ => p.val (.inr (.inr i))) h
  have hr : u.val (.inl i) + v.val (.inl i) = min (x.val i) (y.val i) :=
    congrArg (fun p : Triple χ => p.val (.inl i)) h
  have ht := exchange (ground_convex (σ i) (he i)) hp hn hr
  rw [add_comm (u.val (.inl i) + u.val (.inr (.inr i)))] at ht
  exact ht

end Occupation.Interval
