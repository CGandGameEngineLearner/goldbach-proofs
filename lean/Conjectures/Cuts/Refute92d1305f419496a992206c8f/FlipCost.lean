import Conjectures.Cuts.Refute92d1305f419496a992206c8f.Support
import Conjectures.Cuts.Refute92d1305f419496a992206c8f.Weight
import Conjectures.Cuts.Refute92d1305f419496a992206c8f.Reflect
import Conjectures.Cuts.Refute92d1305f419496a992206c8f.Unweight
import Conjectures.Cuts.Refute92d1305f419496a992206c8f.Wide
import Conjectures.Cuts.Refute92d1305f419496a992206c8f.Sieve

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace AsymG

open scoped Topology


open Crown

theorem neg_sum (n : ℕ) (f : ℤ → ℝ) : ∑ d ∈ W n, f (-d) = ∑ d ∈ W n, f d := by
  refine sum_nbij' (fun x => -x) (fun x => -x) ?_ ?_ (fun _ _ => neg_neg _)
    (fun _ _ => neg_neg _) (fun _ _ => rfl)
  all_goals intro i hi; simp only [W, mem_Icc] at *; omega

theorem win {n : ℕ} (g : Room n) : ((W n).card:ℝ) ≤ 3*n := by
  have := g.n0
  exact_mod_cast (show (W n).card ≤ 3*n by rw [W,Int.card_Icc];omega)

private lemma noPair {n D : ℕ} (j : ℤ) (hj : (n:ℤ) < 2*|j|) :
    cross (move n D) (core n) j = 0 := by
  rw [cross_sum]
  refine sum_eq_zero fun p hp => sum_eq_zero fun q hq => ite_eq_right ?_
  have h₁ := mem_Icc.mp (mem_filter.mp hp).1
  have h₂ := mem_Icc.mp (mem_filter.mp hq).1
  unfold lo hiB at h₁ h₂
  rcases le_or_gt (0:ℤ) j with h|h
  · rw [abs_of_nonneg h] at hj;omega
  · rw [abs_of_nonpos h.le] at hj;omega

private lemma two (x y : ℝ) : (x+y)^2 ≤ 2*x^2+2*y^2 := by
  linarith only [sq_nonneg (x-y)]

private lemma paired (x y a b : ℝ) :
    (x-y)^2 ≤ 4*(x-a)^2 + 4*(y-b)^2 + 2*(a-b)^2 := by
  linarith only [two ((x-a)+ -(y-b)) (a-b),two (x-a) (-(y-b))]

private theorem closeModel {n D : ℕ} (h : 1 ≤ log n)
    (u : ∑ d ∈ W n, (cross (move n D) (core n) d -
      corr (J n D) (band n) (shifted n D) pw d / (log n)^2)^2 ≤ vol n 91)
    (v : ∑ d ∈ W n, (corr (J n D) (band n) (shifted n D) pw d -
      model n D d)^2 ≤ vol n 100) (g : Room n) :
    ∑ d ∈ W n, (cross (move n D) (core n) d - model n D d/(log n)^2)^2 ≤ vol n 90 := by
  let r := corr (J n D) (band n) (shifted n D) pw
  have e (x y a : ℝ) : (x-a/(log n)^2)^2 ≤
      2*(x-y/(log n)^2)^2 + 2*(y-a)^2 := by
    have hh : ((y-a)/(log n)^2)^2 ≤ (y-a)^2 := by
      rw [div_pow]
      exact div_le_self (sq_nonneg _) (one_le_pow₀ (one_le_pow₀ h))
    have := two (x-y/(log n)^2) ((y-a)/(log n)^2)
    rw [sub_div] at this hh
    linarith only [this,hh]
  refine le_trans (sum_le_sum (s:=W n) fun d _ =>
    e (cross (move n D) (core n) d) (r d) (model n D d)) ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left u (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left (v.trans (g.vm (by decide : 91 ≤ 100))) (by norm_num : (0:ℝ) ≤ 2)))
  linarith only [g.vstep (by decide : 90 < 91), mul_le_mul_of_nonneg_right g.big (g.vp 91).le,
    g.vp 91]


private lemma bank2 {n k : ℕ} (g : Bank n k) : 2*Y n < n := by
  have hy : (Y n:ℝ) ≤ rack n :=
    (le_self_pow₀ (by exact_mod_cast g.y : 1 ≤ (Y n:ℝ)) g.pos.ne').trans g.pay
  have he : (2:ℝ)*Y n < n := calc
    _ ≤ 2*rack n := by gcongr
    _ < rack n * rack n := mul_lt_mul_of_pos_right (by linarith only [g.lg,g.r]) g.rp
    _ ≤ _ := by rw [← sq];exact g.budget (by decide)
  exact_mod_cast he

private lemma uni {n D : ℕ} (s : Step n D) (i : ℤ) (hi : i ∈ W n)
    (hu : (D:ℤ)-i ∉ W n) : (n:ℤ) < 2*|i| ∧ (n:ℤ) < 2*|(D:ℤ)-i| := by
  have := s.hi
  simp only [W,mem_Icc] at hi hu
  rw [abs_of_nonpos (show i ≤ 0 by omega), abs_of_nonneg (show (0:ℤ) ≤ D-i by omega)]
  omega

private theorem refund {n D : ℕ} (g : Room n) (s : Step n D)
    (h : 1 ≤ log n)
    (he : ∑ d ∈ W n, (cross (move n D) (core n) d - model n D d/(log n)^2)^2 ≤ vol n 90)
    (hm : ∀ d, |model n D d - model n D ((D:ℤ)-d)| ≤ z n 100) :
    ∑ d ∈ W n, (cross (move n D) (core n) d -
      cross (move n D) (core n) ((D:ℤ)-d))^2 ≤ vol n 89 := by
  let c := cross (move n D) (core n)
  let a := fun d => model n D d / (log n)^2
  let e := fun d => (c d - a d)^2
  let r := fun d : ℤ => (D:ℤ)-d
  let I := (W n).filter fun d => r d ∈ W n
  have hI : I ⊆ W n := filter_subset _ _
  have er : ∑ d ∈ I, e (r d) ≤ vol n 90 := by
    rw [← sum_image (f:=e) (g:=r) (by
      intro x _ y _ hxy;dsimp [r] at hxy;omega)]
    apply le_trans _ he
    exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr (fun _ hi => (mem_filter.mp hi).2))
      (fun _ _ _ => sq_nonneg _)
  have el : ∑ d ∈ I, e d ≤ vol n 90 :=
    (sum_le_sum_of_subset_of_nonneg hI (fun _ _ _ => sq_nonneg _)).trans he
  have em : ∑ _d ∈ I, (z n 100)^2 ≤ 3*vol n 90 := by
    rw [sum_const,nsmul_eq_mul]
    refine le_trans (mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr (card_le_card hI)).trans (win g)) (sq_nonneg _)) ?_
    rw [mul_assoc, sq, ← mul_assoc (n:ℝ), ← g.z0, g.three]
    exact mul_le_mul_of_nonneg_left (g.vm (by decide)) (by norm_num)
  have eq : ∑ d ∈ I, (c d - c (r d))^2 = ∑ d ∈ W n, (c d - c (r d))^2 := by
    refine sum_subset hI ?_
    intro i hi hx
    have hh := uni s i hi (fun h => hx (mem_filter.mpr ⟨hi,h⟩))
    dsimp only [c,r]
    rw [noPair i hh.1,noPair _ hh.2];norm_num
  rw [← eq]
  calc
    _ ≤ ∑ d ∈ I, (4*e d + 4*e (r d) + 2*z n 100^2) := by
      refine sum_le_sum fun d _ => le_trans (paired _ _ (a d) (a (r d))) (add_le_add le_rfl ?_)
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
      rw [← sq_abs]
      apply pow_le_pow_left₀ (abs_nonneg _)
      dsimp only [a,r]
      rw [← sub_div, abs_div, abs_of_nonneg (sq_nonneg (log n))]
      exact (div_le_self (abs_nonneg _) (one_le_pow₀ h)).trans (hm d)
    _ ≤ _ := by
      rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum]
      linarith only [el,er,em,g.vstep (by decide : 89 < 90),g.vp 90,
        mul_le_mul_of_nonneg_right g.big (g.vp 90).le]


theorem mirrorCost : ∀ᶠ n : ℕ in atTop, ∀ D : ℕ, Step n D →
    ∑ d ∈ W n, (drift n D d + drift n D (-d))^2 ≤ vol n 88 := by
  filter_upwards [room,bank,wide,sieve] with n g b h hs
  intro D s
  have hd := s.hi
  have hdn : D ≤ n := by omega
  obtain ⟨k,gb⟩ := b
  have u := unweight g hd (hs.2.2 D s.pos hdn).1 hs.1
  have v := weight g gb.price.2 h (bank2 gb) hdn
  have er := refund g s gb.l (closeModel gb.l u v g) (reflect g gb hd)
  let f := fun d : ℤ => cross (move n D) (core n) d - cross (move n D) (core n) (D-d)
  calc
    _ ≤ ∑ d ∈ W n, (2*(f d)^2 + 2*(f (-d))^2) := by
      refine sum_le_sum fun d _ => ?_
      have e : drift n D d + drift n D (-d) = -(f d + f (-d)) := by
        dsimp only [drift,f];rw [neg_neg];ring
      rw [e,neg_sq]
      exact two _ _
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,← mul_sum,neg_sum n (fun d => (f d)^2)]
      change ∑ d ∈ W n, (f d)^2 ≤ vol n 89 at er
      linarith only [er,g.vstep (by decide : 88 < 89),g.vp 89,
        mul_le_mul_of_nonneg_right g.big (g.vp 89).le]

end AsymG
