
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Order.Preorder.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith



namespace LanglandsGroups.HigherRankBT
namespace Weyl
open Multiplicative

variable {n : ℕ}

/-- The action on cocharacters is pullback along the inverse permutation. -/
def permute (n : ℕ) : Equiv.Perm (Fin n) →* MulAut (Multiplicative (Fin n → ℤ)) where
  toFun w :=
    { toFun := fun a => ofAdd (a.toAdd ∘ w.symm)
      invFun := fun a => ofAdd (a.toAdd ∘ w)
      left_inv := by intro a; simp [Function.comp_def]
      right_inv := by intro a; simp [Function.comp_def]
      map_mul' := by intros; rfl }
  map_one' := rfl
  map_mul' _ _ := rfl

abbrev Extended (n : ℕ) := Multiplicative (Fin n → ℤ) ⋊[permute n] Equiv.Perm (Fin n)
abbrev Apartment (n : ℕ) := Fin n → ℝ

def elem (a : Fin n → ℤ) (w : Equiv.Perm (Fin n)) : Extended n := ⟨ofAdd a, w⟩

def weight (g : Extended n) := g.left.toAdd
def back (g : Extended n) := g.right.symm

lemma weight_mul (g h : Extended n) (i : Fin n) :
    weight (g * h) i = weight g i + weight h (back g i) := rfl

lemma back_mul (g h : Extended n) (i : Fin n) :
    back (g * h) i = back h (back g i) := rfl

lemma back_inv (g : Extended n) (i : Fin n) : back g⁻¹ i = g.right i := rfl

lemma weight_inv (g : Extended n) (i : Fin n) :
    weight g⁻¹ i = -weight g (g.right i) := rfl

/-- Total valuation, whose kernel is the coroot semidirect product. -/
def degree (n : ℕ) : Extended n →* Multiplicative ℤ where
  toFun g := ofAdd (∑ i, weight g i)
  map_one' := by change ofAdd (∑ _ : Fin n, (0 : ℤ)) = 1; simp
  map_mul' g h := by
    change ofAdd (∑ i, weight (g * h) i) = ofAdd (∑ i, weight g i) * ofAdd (∑ i, weight h i)
    simp_rw [weight_mul, Finset.sum_add_distrib, Equiv.sum_comp (back g)]
    rfl

def affine (n : ℕ) : Subgroup (Extended n) := (degree n).ker

theorem mem_affine (g : Extended n) : g ∈ affine n ↔ ∑ i, weight g i = 0 := Iff.rfl

/-- Zero-based coordinates, so the leading entry is at index 0. -/
def shift (n : ℕ) : Extended (n+1) :=
  elem (fun i => if i = 0 then 1 else 0) (finRotate (n+1))

theorem degree_shift (n : ℕ) : degree (n+1) (shift n) = ofAdd 1 := by
  change ofAdd (∑ i : Fin (n+1), if i = 0 then (1 : ℤ) else 0) = _
  simp

def omegaGroup (n : ℕ) := Subgroup.zpowers (shift n)

theorem degree_pow (n : ℕ) (z : ℤ) : degree (n+1) (shift n ^ z) = ofAdd z := by
  rw [map_zpow, degree_shift, ← ofAdd_zsmul, zsmul_eq_mul, mul_one, Int.cast_id]

/-- The canonical splitting of total valuation. -/
def omegaEquiv (n : ℕ) : omegaGroup n ≃* Multiplicative ℤ where
  toFun g := degree (n+1) g
  invFun a := ⟨shift n ^ a.toAdd, ⟨_, rfl⟩⟩
  left_inv := by
    rintro ⟨g, z, rfl⟩
    apply Subtype.ext
    change shift n ^ (degree (n+1) (shift n ^ z)).toAdd = _
    rw [degree_pow]; rfl
  right_inv a := degree_pow _ _
  map_mul' _ _ := map_mul _ _ _

theorem factor (g : Extended (n+1)) :
    ∃! p : omegaGroup n × affine (n+1), g = p.1.val * p.2.val := by
  let w := (omegaEquiv n).symm (degree (n+1) g)
  have hw : degree (n+1) w.val = degree (n+1) g := (omegaEquiv n).apply_symm_apply _
  have hu : w.val⁻¹ * g ∈ affine (n+1) := by
    change degree (n+1) _ = 1
    rw [map_mul, map_inv, hw, inv_mul_cancel]
  refine ⟨(w, ⟨_, hu⟩), (mul_inv_cancel_left _ _).symm, ?_⟩
  rintro ⟨a,b⟩ h
  change g = a.val * b.val at h
  have hb : degree (n+1) b.val = 1 := b.property
  have ha : a = w := by
    apply (omegaEquiv n).injective
    change degree (n+1) a.val = degree (n+1) w.val
    rw [hw, h, map_mul, hb, mul_one]
  subst a
  exact Prod.ext rfl (Subtype.ext ((inv_mul_eq_iff_eq_mul.mpr h).symm))

noncomputable section
def act (g : Extended n) (x : Apartment n) : Apartment n :=
  fun i => x (back g i) + weight g i

theorem act_one (x : Apartment n) : act 1 x = x := by
  funext i
  change x i + ((0 : ℤ) : ℝ) = _
  simp

theorem act_mul (g h : Extended n) (x : Apartment n) :
    act (g * h) x = act g (act h x) := by
  funext i
  simp only [act, back_mul, weight_mul, Int.cast_add]
  linarith

abbrev action (n : ℕ) : MulAction (Extended n) (Apartment n) where
  smul := act
  one_smul := act_one
  mul_smul := act_mul

def alcove (n : ℕ) : Set (Apartment n) :=
  {x | ∀ i j, i < j → 0 < x i - x j ∧ x i - x j < 1}

theorem alcove_nonempty (n : ℕ) : (alcove n).Nonempty := by
  refine ⟨fun i => -(i.val : ℝ) / (n + 1), ?_⟩
  intro i j h
  have hij : (i.val : ℝ) < j.val := by exact_mod_cast h
  have hj : (j.val : ℝ) < n := by exact_mod_cast j.isLt
  have hi : (0 : ℝ) ≤ i.val := by exact_mod_cast Nat.zero_le _
  have hn : (0 : ℝ) < n + 1 := by linarith
  rw [← sub_div]
  exact ⟨div_pos (by linarith) hn, (div_lt_one hn).mpr (by linarith)⟩

/-- The change in strip number for an ordered pair. -/
def offset (g : Extended n) (i j : Fin n) : ℤ :=
  weight g i - weight g j + (if j < i then 1 else 0) -
    (if back g j < back g i then 1 else 0)

theorem offset_mul (g h : Extended n) (i j : Fin n) :
    offset (g * h) i j = offset g i j + offset h (back g i) (back g j) := by
  simp only [offset, weight_mul, back_mul]
  omega

theorem offset_inv (g : Extended n) (i j : Fin n) :
    offset g⁻¹ (back g i) (back g j) = -offset g i j := by
  have h := offset_mul g g⁻¹ i j
  rw [mul_inv_cancel] at h
  have hz : offset (1 : Extended n) i j = 0 := by
    change (0 : ℤ) - 0 + (if j < i then 1 else 0) - (if j < i then 1 else 0) = 0
    omega
  omega

theorem strip {x : Apartment n} (hx : x ∈ alcove n) (g : Extended n)
    {i j : Fin n} (h : i < j) :
    (offset g i j : ℝ) < act g x i - act g x j ∧
    act g x i - act g x j < (offset g i j : ℝ) + 1 := by
  simp only [offset, ite_eq_right h.not_gt, add_zero, act]
  rcases lt_or_gt_of_ne ((back g).injective.ne h.ne) with ht | ht
  · rw [ite_eq_right ht.not_gt]
    push_cast
    constructor <;> linarith [hx _ _ ht]
  · rw [ite_eq_left ht]
    push_cast
    constructor <;> linarith [hx _ _ ht]

end
end Weyl
end LanglandsGroups.HigherRankBT
