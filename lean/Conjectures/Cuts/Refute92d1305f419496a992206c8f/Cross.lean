import Conjectures.Cuts.Refute92d1305f419496a992206c8f.Base

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace AsymG

open scoped Topology


theorem cross_sum (X Y : Finset ℕ) (d : ℤ) :
    cross X Y d = ∑ x ∈ X, ∑ y ∈ Y, if (y:ℤ)-x=d then (1:ℝ) else 0 := by
  unfold cross
  have e := sum_product (s := X) (t := Y) (fun p => if (p.2:ℤ)-p.1=d then (1:ℝ) else 0)
  simpa only [← sum_filter, sum_const, nsmul_eq_mul, mul_one] using e

theorem cross_nn (X Y : Finset ℕ) (d : ℤ) : 0 ≤ cross X Y d := Nat.cast_nonneg _

theorem le_left (X Y : Finset ℕ) (d : ℤ) : cross X Y d ≤ X.card := by
  unfold cross
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn Prod.fst
    (fun p hp => (mem_product.mp (mem_filter.mp hp).1).1) ?_
  rintro ⟨x,y⟩ hx ⟨x',y'⟩ hy he
  have ha := (mem_filter.mp hx).2
  have hb := (mem_filter.mp hy).2
  change x=x' at he
  change (y:ℤ)-x=d at ha
  change (y':ℤ)-x'=d at hb
  exact Prod.ext he (show y=y' by omega)

theorem le_total (X Y : Finset ℕ) (I : Finset ℤ) : ∑ d ∈ I, cross X Y d ≤ (X.card:ℝ)*Y.card := by
  simp_rw [cross_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ _x ∈ X, ∑ _y ∈ Y, (1:ℝ) := by
      apply sum_le_sum
      intro x _
      rw [sum_comm]
      refine sum_le_sum fun y _ => ?_
      simp only [sum_ite_eq]
      split <;> norm_num
    _ = _ := by simp

theorem cross_neg (X Y : Finset ℕ) (d : ℤ) : cross X Y (-d) = cross Y X d := by
  rw [cross_sum,cross_sum,sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  simp only [show (y:ℤ)-x= -d ↔ (x:ℤ)-y=d by omega]

theorem cross_mono {X Y P Q : Finset ℕ} (h : X ⊆ P) (g : Y ⊆ Q) (d : ℤ) :
    cross X Y d ≤ cross P Q d := by
  unfold cross
  exact_mod_cast (show ((X ×ˢ Y).filter fun p => (p.2:ℤ)-(p.1:ℤ)=d).card ≤
    ((P ×ˢ Q).filter fun p => (p.2:ℤ)-(p.1:ℤ)=d).card from
    card_le_card (filter_subset_filter _ (product_subset_product h g)))

end AsymG
