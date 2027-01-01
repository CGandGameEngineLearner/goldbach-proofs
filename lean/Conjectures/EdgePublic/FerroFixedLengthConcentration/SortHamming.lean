import Conjectures.EdgePublic.FerroFixedLengthConcentration.SortBase

noncomputable section
namespace FTOD.FLC
open Finset Equiv FixedClock
open scoped Classical

variable {l D : ℕ}

def missBit (x y : X l) : ℝ := if x = y then 0 else 1

def hdPerm (p q : Perm (X l)) : ℝ := ∑ x, missBit (p x) (q x)

lemma bit_nonneg (x y : X l) : 0 ≤ missBit x y := by
  unfold missBit
  split <;> norm_num

lemma bit_max (x y : X l) : missBit x y ≤ 1 := by
  unfold missBit
  split <;> norm_num

lemma hd_nonneg (p q : Perm (X l)) : 0 ≤ hdPerm p q :=
  sum_nonneg fun _ _ => bit_nonneg _ _

lemma hd_eq (p : Perm (X l)) : hdPerm p p = 0 := by simp [hdPerm,missBit]

lemma hd_mul (p q r s : Perm (X l)) : hdPerm (p*r) (q*s) ≤ hdPerm p q + hdPerm r s := by
  unfold hdPerm
  conv_rhs => lhs; rw [← Equiv.sum_comp r]
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  simp only [Perm.mul_apply]
  by_cases he : r x = s x
  · rw [he,show missBit (s x) (s x) = 0 by simp [missBit],add_zero]
  rw [show missBit (r x) (s x) = 1 by simp [missBit,he]]
  exact (bit_max _ _).trans (le_add_of_nonneg_left (bit_nonneg _ _))

lemma hd_product {I : Type} (p q : I → Perm (X l)) (u : List I) :
    hdPerm (u.map p).prod (u.map q).prod ≤ (u.map fun i => hdPerm (p i) (q i)).sum := by
  induction u with
  | nil => simp [hd_eq]
  | cons i u ih =>
    simp only [List.map_cons,List.prod_cons,List.sum_cons]
    exact (hd_mul _ _ _ _).trans (add_le_add le_rfl ih)

lemma hd_joined (p q : T D → Perm (X l)) :
    hdPerm (Clock.joined p) (Clock.joined q) ≤ ∑ i, hdPerm (p i) (q i) := by
  refine (hd_product p q (List.finRange _)).trans_eq ?_
  rw [← List.sum_toFinset _ (List.nodup_finRange _)]
  simp

lemma hd_bound {p q : Perm (X l)} (S : Finset (X l))
    (h : ∀ x, x ∉ S → p x = q x) : hdPerm p q ≤ S.card := by
  have he : ∑ x, (if x ∈ S then (1:ℝ) else 0) = S.card := by simp
  rw [← he]
  refine sum_le_sum fun x _ => ?_
  unfold missBit
  by_cases hx : x ∈ S
  · rw [ite_eq_left hx]
    split <;> norm_num
  simp [hx,h x hx]

lemma hd_swap (p q : Perm (X l)) (x y : X l) :
    hdPerm (p * swap x y * q) (p*q) ≤ 2 := by
  rw [swap_right_push]
  refine (hd_bound ({q⁻¹ x,q⁻¹ y}) ?_).trans ?_
  · intro z hz
    rw [mem_insert,mem_singleton,not_or] at hz
    rw [Perm.mul_apply,swap_apply_of_ne_of_ne hz.1 hz.2]
  · have hh := card_insert_le (q⁻¹ x) {q⁻¹ y}
    rw [card_singleton] at hh
    exact_mod_cast hh

lemma steps_agree {k : ℕ} {p q : Perm (X l)} {x : X l}
    (h : ∀ j < k, p ((p^j) x) = q ((p^j) x)) :
    ∀ j ≤ k, (p^j) x = (q^j) x := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro hj
    rw [pow_succ',pow_succ',Perm.mul_apply,Perm.mul_apply,h j hj,ih (by omega)]

lemma long_agree {k : ℕ} {p q : Perm (X l)} {x : X l}
    (h : ∀ j ≤ k, (p^j) x = (q^j) x) :
    long k p x = long k q x := by
  have he : Alive p x k ↔ Alive q x k :=
    ⟨fun hx j hj hk => by rw [← h j hk];exact hx j hj hk,
      fun hx j hj hk => by rw [h j hk];exact hx j hj hk⟩
  simp only [long,he]

lemma long_gap (k : ℕ) (p q : Perm (X l)) (x : X l) :
    |long k p x - long k q x| ≤ ∑ i ∈ range k, missBit (p ((p^i) x)) (q ((p^i) x)) := by
  by_cases h : ∀ j < k, p ((p^j) x) = q ((p^j) x)
  · rw [long_agree (steps_agree h),sub_self,abs_zero]
    exact sum_nonneg fun _ _ => bit_nonneg _ _
  push Not at h
  obtain ⟨j,hj,h⟩ := h
  refine le_trans ?_ (single_le_sum (f:=fun i => missBit (p ((p^i) x)) (q ((p^i) x)))
    (fun _ _ => bit_nonneg _ _) (mem_range.mpr hj))
  rw [missBit,ite_eq_right h,long,long]
  split_ifs <;> norm_num

theorem score_hd (k : ℕ) (a : X l → ℝ) (ha : ∀ x, |a x| ≤ 1)
    (p q : Perm (X l)) : |score k a p - score k a q| ≤ k * hdPerm p q := by
  rw [score,score,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g:=fun x => ∑ i ∈ range k, missBit (p ((p^i) x)) (q ((p^i) x)))
    (fun x _ => ?_)).trans_eq ?_
  · rw [← mul_sub,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (ha x)).trans (long_gap k p q x)
  rw [sum_comm]
  have he (i : ℕ) : ∑ x, missBit (p ((p^i) x)) (q ((p^i) x)) = hdPerm p q :=
    Equiv.sum_comp (p^i) (fun x => missBit (p x) (q x))
  simp only [he,sum_const,card_range,nsmul_eq_mul]

end FTOD.FLC
