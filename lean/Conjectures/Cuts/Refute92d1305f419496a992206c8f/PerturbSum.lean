import Conjectures.Cuts.Refute92d1305f419496a992206c8f.Energy

open Finset
open scoped Classical
noncomputable section
namespace AsymG.PerturbAux

def bit (X : Finset ℕ) (x : ℕ) : ℝ := if x ∈ X then 1 else 0

private lemma expanded {X Y T : Finset ℕ} (hx : X ⊆ T) (hy : Y ⊆ T) (d : ℤ) :
    cross X Y d = ∑ t ∈ (T ×ˢ T).filter (fun p => (p.2:ℤ)-p.1=d), bit X t.1 * bit Y t.2 := by
  rw [cross_sum, sum_filter, sum_product]
  have fx : T.filter (fun x => x ∈ X) = X := filter_mem_eq_inter.trans (inter_eq_right.mpr hx)
  have fy : T.filter (fun y => y ∈ Y) = Y := filter_mem_eq_inter.trans (inter_eq_right.mpr hy)
  conv_lhs =>
    rw [← fx, ← fy, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_filter]
  by_cases h : x ∈ X
  · simp only [bit, h, ite_true, one_mul]
    refine sum_congr rfl fun y _ => ?_
    split_ifs <;> rfl
  simp [bit, h]

private lemma localBound (a b x y c d u v r s : ℝ)
    (hx : |x-a| ≤ u) (hy : |y-b| ≤ v)
    (hr : |x-a-c| ≤ 4*r) (hs : |y-b-d| ≤ 4*s)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |x*y - a*b - (c*b+a*d)| ≤ u*v + 4*(r*b) + 4*(a*s) := by
  rw [show x*y - a*b - (c*b+a*d) =
    (x-a)*(y-b) + (x-a-c)*b + a*(y-b-d) by ring]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  · rw [abs_mul, abs_of_nonneg hb, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hr hb
  · rw [abs_mul, abs_of_nonneg ha, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hs ha

theorem bound {Y B P M V R T : Finset ℕ} (d : ℤ)
    (hy : Y ⊆ T) (hb : B ⊆ T) (hp : P ⊆ T) (hm : M ⊆ T) (hv : V ⊆ T) (hr : R ⊆ T)
    (h : ∀ x, |bit Y x - bit B x| ≤ bit V x ∧
      |bit Y x - bit B x - (bit P x - bit M x)| ≤ 4*bit R x) :
    |cross Y Y d - cross B B d - ((cross P B d - cross M B d) +
      (cross P B (-d) - cross M B (-d)))| ≤
      cross V V d + 4*cross R B d + 4*cross R B (-d) := by
  rw [cross_neg P, cross_neg M, cross_neg R, expanded hy hy, expanded hb hb,
    expanded hp hb, expanded hm hb, expanded hb hp, expanded hb hm,
    expanded hv hv, expanded hr hb, expanded hb hr]
  simp only [← sum_sub_distrib, ← sum_add_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => ?_)
  rw [← sub_mul, ← mul_sub]
  exact localBound _ _ _ _ _ _ _ _ _ _ (h _).1 (h _).1 (h _).2 (h _).2
    (by unfold bit; split <;> norm_num) (by unfold bit; split <;> norm_num)

end AsymG.PerturbAux
