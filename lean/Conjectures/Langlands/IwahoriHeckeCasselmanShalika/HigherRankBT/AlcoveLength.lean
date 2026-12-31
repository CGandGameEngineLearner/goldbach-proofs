
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.HigherRankBT.AffineWeyl
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Set.Card
import Mathlib.Data.Matrix.Mul



namespace LanglandsGroups.HigherRankBT
namespace Weyl
open Finset
variable {n : ℕ}

/-- Candidate wall labels. We retain just i < j in the separation predicate. -/
abbrev Wall (n : ℕ) := Σ _ : Fin n × Fin n, ℤ

noncomputable def root (a : Wall n) (x : Apartment n) : ℝ :=
  x a.1.1 - x a.1.2 - a.2

def hyperplane (a : Wall n) := {x | root a x = 0}

def separates (g : Extended n) (a : Wall n) : Prop :=
  a.1.1 < a.1.2 ∧ ∀ x ∈ alcove n, ∀ y ∈ alcove n,
    (root a x < 0 ∧ 0 < root a (act g y)) ∨ (0 < root a x ∧ root a (act g y) < 0)

def levels (d : ℤ) := Ioc (min 0 d) (max 0 d)

def walls (g : Extended n) : Finset (Wall n) :=
  (univ.filter fun p : Fin n × Fin n => p.1 < p.2).sigma
    (fun p => levels (offset g p.1 p.2))

private theorem sides {s t : ℝ} {d k : ℤ} (hs : 0 < s ∧ s < 1)
    (ht : (d : ℝ) < t ∧ t < (d : ℝ) + 1) :
    k ∈ levels d ↔
    (s - k < 0 ∧ 0 < t - k) ∨ (0 < s - k ∧ t - k < 0) := by
  have aux (x : ℝ) (z : ℤ) (h : (z : ℝ) < x ∧ x < (z : ℝ) + 1) :
      (x - k < 0 ↔ z < k) ∧ (0 < x - k ↔ k ≤ z) := by
    rcases lt_or_ge z k with H | H
    · have he : (z : ℝ) + 1 ≤ k := by exact_mod_cast (show z + 1 ≤ k by omega)
      simp only [H, not_le.mpr H, iff_true, iff_false]
      constructor <;> linarith
    · have he : (k : ℝ) ≤ z := by exact_mod_cast H
      simp only [H, not_lt.mpr H, iff_false, iff_true]
      constructor <;> linarith
  have ha := aux s 0 (by simpa using hs)
  have hb := aux t d ht
  rw [levels, mem_Ioc, ha.1, ha.2, hb.1, hb.2]
  omega

theorem mem_walls (g : Extended n) (a : Wall n) : a ∈ walls g ↔ separates g a := by
  rcases a with ⟨⟨i,j⟩,k⟩
  simp only [walls, mem_sigma, mem_filter, mem_univ, true_and, separates, root]
  constructor
  · rintro ⟨h,hk⟩
    exact ⟨h, fun x hx y hy => (sides (hx i j h) (strip hy g h)).mp hk⟩
  · rintro ⟨h,ha⟩
    obtain ⟨x,hx⟩ := alcove_nonempty n
    exact ⟨h,(sides (hx i j h) (strip hx g h)).mpr (ha x hx x hx)⟩

def length (g : Extended n) := (walls g).card

theorem length_eq (g : Extended n) :
    length g = ∑ i, ∑ j, if i < j then (offset g i j).natAbs else 0 := by
  have hc (d : ℤ) : (levels d).card = d.natAbs := by
    rw [levels, Int.card_Ioc]; omega
  simp only [length, walls, card_sigma, hc, sum_filter, ← univ_product_univ, sum_product]

theorem iwahori_matsumoto (a : Fin n → ℤ) (w : Equiv.Perm (Fin n)) :
    length (elem a w) =
      (∑ i, ∑ j with i < j ∧ w.symm i < w.symm j, (a i - a j).natAbs) +
      (∑ i, ∑ j with i < j ∧ w.symm j < w.symm i, (a i - a j - 1).natAbs) := by
  simp only [length_eq, sum_filter, ← sum_add_distrib, offset,
    show weight (elem a w) = a from rfl, show back (elem a w) = w.symm from rfl]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : i < j
  · rcases lt_or_gt_of_ne (w.symm.injective.ne h.ne) with k | k <;>
      simp [h, h.not_gt, k, k.not_gt]
  · simp [h]

theorem dominant (a : Fin n → ℤ) (ha : Antitone a) :
    (length (elem a 1) : ℤ) = ∑ i, ∑ j with i < j, (a i - a j) := by
  rw [length_eq]
  simp only [Nat.cast_sum, sum_filter, apply_ite (Nat.cast : ℕ → ℤ), Nat.cast_zero]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have h : offset (elem a 1) i j = a i - a j := add_sub_cancel_right _ _
  rw [h]
  split
  · exact Int.natAbs_of_nonneg (sub_nonneg.mpr (ha (by omega)))
  · rfl

lemma offset_swap (g : Extended n) (i j : Fin n) : offset g j i = -offset g i j := by
  by_cases h : i = j
  · subst j; simp [offset]
  have k := (back g).injective.ne h
  unfold offset
  split_ifs <;> omega

lemma twice_length (g : Extended n) :
    length g + length g = ∑ i, ∑ j, (offset g i j).natAbs := by
  rw [length_eq, sum_comm (f := fun i j => if i < j then (offset g i j).natAbs else 0)]
  conv_lhs => rhs; rw [sum_comm]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [offset_swap g i j, Int.natAbs_neg]
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.not_gt]
  · subst j; simp [offset]
  · simp [h, h.not_gt]

theorem length_inv (g : Extended n) : length g⁻¹ = length g := by
  have h := twice_length g⁻¹
  rw [← Equiv.sum_comp (back g)] at h
  simp_rw [← Equiv.sum_comp (back g) (fun j => (offset g⁻¹ (back g _) j).natAbs),
    offset_inv, Int.natAbs_neg] at h
  have := twice_length g
  omega

theorem length_zero (g : Extended n) : length g = 0 ↔ ∀ i j, offset g i j = 0 := by
  have h : length g = 0 ↔ (∑ i, ∑ j, (offset g i j).natAbs) = 0 := by
    rw [← twice_length]; omega
  simpa only [sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _), mem_univ,
    forall_true_left, Int.natAbs_eq_zero] using h

def lengthKernel (n : ℕ) : Subgroup (Extended n) where
  carrier := {g | length g = 0}
  mul_mem' := by
    intro g h hg hh
    exact (length_zero _).mpr fun i j => by
      rw [offset_mul, (length_zero g).mp hg, (length_zero h).mp hh, add_zero]
  one_mem' := (length_zero _).mpr fun i j => by
    change (0 : ℤ) - 0 + (if j < i then 1 else 0) - (if j < i then 1 else 0) = 0
    omega
  inv_mem' := by intro g hg; change length g⁻¹ = 0; rwa [length_inv]

theorem stabilizer (g : Extended n) : length g = 0 ↔ act g '' alcove n = alcove n := by
  have aux (a : Extended n) (ha : length a = 0) {x : Apartment n} (hx : x ∈ alcove n) :
      act a x ∈ alcove n := by
    intro i j hij
    simpa [(length_zero a).mp ha] using strip hx a hij
  constructor
  · intro h
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact aux _ h hy
    · exact fun hx => ⟨_,aux g⁻¹ (by rwa [length_inv]) hx, by rw [← act_mul, mul_inv_cancel, act_one]⟩
  · intro h
    obtain ⟨x,hx⟩ := alcove_nonempty n
    have hy : act g x ∈ alcove n := h ▸ Set.mem_image_of_mem _ hx
    have hz (i j : Fin n) (hij : i < j) : offset g i j = 0 := by
      have lo : (-1 : ℝ) < offset g i j := by linarith [hy i j hij, strip hx g hij]
      have hi : (offset g i j : ℝ) < 1 := by linarith [hy i j hij, strip hx g hij]
      norm_cast at lo hi
      omega
    apply (length_zero _).mpr
    intro i j
    rcases lt_trichotomy i j with k | k | k
    · exact hz _ _ k
    · subst i; simp [offset]
    · rw [offset_swap, hz _ _ k, neg_zero]

theorem shift_zero (n : ℕ) : length (shift n) = 0 := by
  have hz : (finRotate (n+1)).symm 0 = Fin.last n :=
    (Equiv.symm_apply_eq _).mpr finRotate_last.symm
  apply (length_zero _).mpr
  intro i j
  have h (a : Fin (n+1)) : ((finRotate (n+1)).symm a).val =
      if a = 0 then n else a.val - 1 := by
    by_cases ha : a = 0
    · simp only [ha, hz, Fin.val_last, ite_true]
    · rw [ite_eq_right ha, coe_finRotate_symm_of_ne_zero ha]
  simp only [offset, show weight (shift n) = fun i => if i = 0 then 1 else 0 from rfl,
    show back (shift n) = (finRotate (n+1)).symm from rfl, Fin.lt_def, h, Fin.ext_iff, Fin.val_zero]
  split_ifs <;> omega

lemma affine_rigid {g : Extended n} (h : g ∈ affine n) (hl : length g = 0) : g = 1 := by
  rw [mem_affine] at h
  rw [length_zero] at hl
  have hw (i : Fin n) : weight g i = 0 := by
    have bound (j : Fin n) : weight g i - weight g j ≤ 1 ∧ -1 ≤ weight g i - weight g j := by
      have H := hl i j
      unfold offset at H
      split_ifs at H <;> omega
    rcases lt_trichotomy (weight g i) 0 with k | k | k
    · have ht := sum_neg' (f := weight g) (s := univ)
        (fun j _ => by have := bound j; omega) ⟨i,mem_univ _,k⟩
      omega
    · exact k
    · have ht := sum_pos' (f := weight g) (s := univ)
        (fun j _ => by have := bound j; omega) ⟨i,mem_univ _,k⟩
      omega
  have hm : StrictMono (back g) := by
    intro i j hij
    have he := (back g).injective.ne hij.ne
    have H := hl i j
    simp only [offset, hw, ite_eq_right hij.not_gt] at H
    split at H <;> omega
  apply SemidirectProduct.ext
  · exact congrArg Multiplicative.ofAdd (funext hw)
  · apply Equiv.ext
    intro i
    have hi : g.right.symm i = i := congrFun hm.eq_id i
    exact ((Equiv.symm_apply_eq _).mp hi).symm

theorem length_zero_iff_mem (g : Extended (n+1)) : length g = 0 ↔ g ∈ omegaGroup n := by
  have incl : omegaGroup n ≤ lengthKernel (n+1) :=
    Subgroup.zpowers_le.mpr (shift_zero n)
  refine ⟨fun h => ?_, fun h => incl h⟩
  obtain ⟨⟨w,u⟩,he,_⟩ := factor g
  change g = w.val * u.val at he
  have hu : u.val ∈ lengthKernel (n+1) := by
    rw [← inv_mul_eq_iff_eq_mul.mpr he]
    exact (lengthKernel _).mul_mem ((lengthKernel _).inv_mem (incl w.property)) h
  rw [he, affine_rigid u.property hu, mul_one]
  exact w.property

/-- A wall in the positive-root indexing has a unique label. -/
theorem hyperplane_inj {a b : Wall n} (ha : a.1.1 < a.1.2) (hb : b.1.1 < b.1.2)
    (he : hyperplane a = hyperplane b) : a = b := by
  rcases a with ⟨⟨i,j⟩,k⟩
  rcases b with ⟨⟨p,q⟩,l⟩
  change i < j at ha
  change p < q at hb
  have aux (x : Apartment n) (hx : x i - x j = k) : x p - x q = l := by
    have hm : x ∈ hyperplane (⟨(i,j),k⟩ : Wall n) := sub_eq_zero.mpr hx
    rw [he] at hm
    exact sub_eq_zero.mp hm
  let x : Apartment n := Pi.single i (k : ℝ)
  have hx : x i - x j = k := by simp [x,ha.ne']
  have e := aux x hx
  have ep : p = i ∨ p = j := by
    by_contra! h
    have t := aux (fun r => x r + if r = p then 1 else 0) (by simp [h.1.symm,h.2.symm,hx])
    simp only [ite_true,ite_eq_right hb.ne',add_zero] at t
    linarith
  have eq : q = i ∨ q = j := by
    by_contra! h
    have t := aux (fun r => x r + if r = q then 1 else 0) (by simp [h.1.symm,h.2.symm,hx])
    simp only [ite_true,ite_eq_right hb.ne,add_zero] at t
    linarith
  have hpi : p = i := by omega
  have hqj : q = j := by omega
  subst p q
  have hkl : k = l := by exact_mod_cast hx.symm.trans e
  subst l
  rfl

theorem count_hyperplanes (g : Extended n) :
    (hyperplane '' {a | separates g a}).ncard = length g := by
  have h : {a | separates g a} = ↑(walls g) := Set.ext fun a => (mem_walls g a).symm
  rw [h, Set.ncard_image_iff (walls g).finite_toSet |>.mpr ?_, Set.ncard_coe_finset]
  · rfl
  · exact fun a ha b hb => hyperplane_inj ((mem_walls _ _).mp ha).1 ((mem_walls _ _).mp hb).1

def twoRho (n : ℕ) : Fin n → ℤ :=
  ∑ i : Fin n, ∑ j with i < j, (Pi.single i 1 - Pi.single j 1)

theorem dominant_pairing (a : Fin n → ℤ) (ha : Antitone a) :
    (length (elem a 1) : ℤ) = dotProduct a (twoRho n) := by
  simp only [dominant a ha, twoRho, dotProduct_sum, dotProduct_sub, dotProduct_single_one]

end Weyl
end LanglandsGroups.HigherRankBT
