import Conjectures.TriangleLogSaving.Eg05.Matrix

open Finset
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace EG05.Fourier

variable {L X Y R : ℕ} [NeZero L] {ι κ : Type*}

lemma poly_multiplicity (S : Finset ι) (a : ι → ℤ) (w : ι → ℂ) {m : ℝ}
    (hb : ∀ i ∈ S, ∀ j ∈ S, (a i-a j).natAbs < L)
    (hm : ∀ i ∈ S, ((S.filter fun j => a i = a j).card:ℝ) ≤ m) :
    (𝔼 t : ZMod L, ‖poly S a w t‖ ^ 2) ≤ m * ∑ i ∈ S, ‖w i‖ ^ 2 := by
  let F (i j : ι) := if a i = a j then (1:ℝ) else 0
  have he : ((𝔼 t : ZMod L, ‖poly S a w t‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ S, ∑ j ∈ S, conj (w i) * w j * F i j := by
    rw [Fintype.expect_eq_sum_div_card,Complex.ofReal_div,Complex.ofReal_sum,
      Complex.ofReal_natCast,← Fintype.expect_eq_sum_div_card]
    simp_rw [poly_sq]
    rw [expect_sum_comm]
    apply sum_congr rfl
    intro i hi
    rw [expect_sum_comm]
    apply sum_congr rfl
    intro j hj
    rw [← mul_expect,avg_wave_short (hb j hj i hi)]
    simp only [F,sub_eq_zero,show a j = a i ↔ a i = a j from eq_comm,apply_ite Complex.ofReal,Complex.ofReal_zero,
      Complex.ofReal_one]
  have hs (i j) : F i j = F j i := by simp [F,eq_comm]
  have hf (i j) : 0 ≤ F i j := by unfold F; split <;> norm_num
  have hr (i) (hi : i ∈ S) : ∑ j ∈ S, F i j ≤ m := by
    unfold F
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact hm _ hi
  have hp : 0 ≤ 𝔼 t : ZMod L, ‖poly S a w t‖ ^ 2 :=
    expect_nonneg fun _ _ => sq_nonneg _
  rw [← Real.norm_of_nonneg hp, ← Complex.norm_real, he]
  refine (norm_sum_le _ _).trans (le_trans ?_ (schur S F (fun i => ‖w i‖) m hs hf hr))
  refine sum_le_sum fun i hi => (norm_sum_le _ _).trans_eq ?_
  exact sum_congr rfl fun j _ => by simp [Real.norm_of_nonneg (hf i j)]

structure Cloud (ι : Type*) where
  pts : Finset ι
  base : ι → ℕ × ℕ
  shift : ι → ℤ
  weight : ℤ → ι → ℂ

namespace Cloud

variable (A : Cloud ι) (B : Cloud κ)

def energy (H : Finset ℤ) := ∑ h ∈ H, ∑ i ∈ A.pts, ‖A.weight h i‖^2

def compressed (h : ℤ) (t : ZMod L) (x : ℕ × ℕ) :=
  collect A.pts A.base (fun i => A.weight h i * wave t (A.shift i)) x

def collision (i : ι) := A.pts.filter fun j => A.base j = A.base i ∧ A.shift i = A.shift j

structure Support (A : Cloud ι) (L X : ℕ) (m : ℝ) : Prop where
  mem : ∀ i ∈ A.pts, A.base i ∈ grid X
  short : ∀ i ∈ A.pts, ∀ j ∈ A.pts, (A.shift i-A.shift j).natAbs < L
  fibers : ∀ i ∈ A.pts, ((A.collision i).card:ℝ) ≤ m

variable {A B} {m n : ℝ}

lemma Support.compressed_sq (ha : Support A L X m) (h : ℤ) :
    ∑ t : ZMod L, ∑ x ∈ grid X, ‖A.compressed h t x‖^2 ≤
      L * (m*∑ i ∈ A.pts, ‖A.weight h i‖^2) := by
  have hp (x : ℕ × ℕ) :
      ∑ t : ZMod L, ‖A.compressed h t x‖^2 ≤
        L * (m*∑ i ∈ A.pts.filter (fun i => A.base i = x), ‖A.weight h i‖^2) := by
    have ht := poly_multiplicity (L:=L) (A.pts.filter (fun i => A.base i = x))
      A.shift (A.weight h) (m:=m)
      (fun i hi j hj => ha.short i (mem_filter.mp hi).1 j (mem_filter.mp hj).1)
    rw [Fintype.expect_eq_sum_div_card,ZMod.card] at ht
    rw [mul_comm (L:ℝ), ← div_le_iff₀ (by exact_mod_cast NeZero.pos L : (0:ℝ) < L)]
    apply ht
    intro i hi
    rw [filter_filter,← (mem_filter.mp hi).2]
    exact ha.fibers i (mem_filter.mp hi).1
  rw [sum_comm]
  refine (sum_le_sum fun x _ => hp x).trans_eq ?_
  rw [← mul_sum,← mul_sum,sum_fiberwise_of_maps_to ha.mem]

lemma Support.total_sq (ha : Support A L X m) (H : Finset ℤ) (T : Finset (ZMod L)) :
    ∑ p ∈ T ×ˢ H, ∑ x ∈ grid X, ‖A.compressed p.2 p.1 x‖^2 ≤ L * (m*A.energy H) := by
  rw [sum_product,sum_comm]
  unfold energy
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun h _ => ?_
  exact le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ T)
    (fun _ _ _ => by positivity)) (ha.compressed_sq h)

variable (A B)

def incidence (α β : ℤ) (i : ι) (j : κ) (h : ℤ) :=
  A.shift i + B.shift j - α*(A.base i).1*(B.base j).1 + β*(A.base i).2*(B.base j).2 - h

def pair (α β : ℤ) (h : ℤ) (t : ZMod L) :=
  ∑ i ∈ A.pts, ∑ j ∈ B.pts, A.weight h i * B.weight h j * wave t (incidence A B α β i j h)

variable {A B}

lemma pair_tensor (ha : Support A L X m) (hb : Support B L Y n)
    (α β : ℤ) (h : ℤ) (t : ZMod L) :
    tensor X Y ((↑(-α):ZMod L)*t) ((β:ZMod L)*t) (A.compressed h t) (B.compressed h t)
      * wave t (-h) = pair A B α β h t := by
  let F (x y : ℕ × ℕ) := wave ((↑(-α):ZMod L)*t) ((x.1:ℤ)*y.1) *
    wave ((β:ZMod L)*t) ((x.2:ℤ)*y.2)
  have he : tensor X Y ((↑(-α):ZMod L)*t) ((β:ZMod L)*t)
      (A.compressed h t) (B.compressed h t) =
      ∑ x ∈ grid X, A.compressed h t x * ∑ y ∈ grid Y, B.compressed h t y * F x y := by
    simp only [tensor,F,mul_sum,mul_assoc]
  rw [he]
  unfold compressed
  rw [collect_sum ha.mem _ (fun x => ∑ y ∈ grid Y, _ * F x y),sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [collect_sum hb.mem _ (F (A.base i)),mul_sum,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [show incidence A B α β i j h =
    A.shift i + B.shift j + -α*((A.base i).1*(B.base j).1) +
    β*((A.base i).2*(B.base j).2) + -h by unfold incidence; ring]
  unfold F
  rw [scale_wave,scale_wave,wave_add,wave_add,wave_add,wave_add]
  ring

lemma minor (ha : Support A L X m) (hb : Support B L Y n)
    (α β : ℤ) (H : Finset ℤ) (T : Finset (ZMod L))
    (hm : ∀ t ∈ T, MatrixBound ((↑(-α):ZMod L)*t) X Y R) :
    R * ‖∑ t ∈ T, ∑ h ∈ H, pair A B α β h t‖^2 ≤
      22*((X:ℝ)*Y)^2*((L * (m*A.energy H))*(L * (n*B.energy H))) := by
  let F (p : ZMod L × ℤ) := ∑ x ∈ grid X, ‖A.compressed p.2 p.1 x‖^2
  let G (p : ZMod L × ℤ) := ∑ x ∈ grid Y, ‖B.compressed p.2 p.1 x‖^2
  let v (p : ZMod L × ℤ) := pair A B α β p.2 p.1
  rw [← sum_product']
  have hF (p) : 0 ≤ F p := by unfold F; positivity
  have hG (p) : 0 ≤ G p := by unfold G; positivity
  refine (cs_mixed (T ×ˢ H) (v:=v) (f:=F) (g:=G) (r:=(R:ℝ)) (c:=22*((X:ℝ)*Y)^2)
    (by positivity) (by positivity) (fun _ _ => hF _) (fun _ _ => hG _) ?_).trans ?_
  · intro p hp
    unfold v
    rw [← pair_tensor ha hb,norm_mul,norm_wave,mul_one]
    exact (hm p.1 (mem_product.mp hp).1).tensor_bound _ _ _
  · refine mul_le_mul_of_nonneg_left (mul_le_mul (ha.total_sq H T) (hb.total_sq H T)
      (sum_nonneg (fun _ _ => hG _))
      ((sum_nonneg (fun _ _ => hF _)).trans (ha.total_sq H T))) (by positivity)

end Cloud
end EG05.Fourier
end
