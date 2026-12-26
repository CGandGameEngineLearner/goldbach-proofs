import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup026
import Conjectures.Goldbach.Ogp06SquareLiouville.Shift.Cover

-- Capital
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Sift

variable {N p q n m j : ℕ} {W : ℕ → ℝ} {f : ℕ → ℂ} {P S : Finset ℕ}
  {x y z σ E B c : ℝ}

open Sound

lemma pop_nn (h : PosMul W) (P : Finset ℕ) : 0 ≤ pop P W :=
  sum_nonneg fun n _ => div_nonneg (h.nn n) (by positivity)

lemma pop_mono (h : PosMul W) (hs : S ⊆ P) : pop S W ≤ pop P W :=
  sum_le_sum_of_subset_of_nonneg hs (fun n _ _ => div_nonneg (h.nn n) (by positivity))

lemma cash_log (h : PosMul W) (P : Finset ℕ) (N : ℕ) (σ : ℝ) :
    Real.log (cash N σ W P) = ∑ p ∈ P, Real.log (1 + tail N σ W p) := by
  exact Real.log_prod (fun p _ => (add_pos_of_pos_of_nonneg zero_lt_one (tail_nn h N σ p)).ne')

lemma log_inc (hy : 0 ≤ y) : y - y^2 ≤ Real.log (1+y) := by
  have hp : 0 < 1 + y := by positivity
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos hp)
  rw [le_sub_comm,inv_eq_one_div,div_le_iff₀ hp]
  nlinarith [pow_nonneg hy 3]

lemma exp_pop (h : PosMul W) (hh : ∀ p ∈ P, W p ≤ 4) (hn : 0 < N) :
    Real.exp (pop P W - 16*squares P) ≤ localProd N W P := by
  rw [← cash_one h,← Real.le_log_iff_exp_le (zero_lt_one.trans_le (cash_lb h _ _ _)),
    cash_log h,pop,squares,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun p hp => ?_
  have hu := h.nn p
  have ht : W p / p ≤ tail N 1 W p := by
    refine le_trans ?_ (single_le_sum (f:=fun j => tilt 1 W (p^(j+1))) (fun j _ =>
      tilt_nn h _ _) (mem_range.mpr hn))
    simp [tilt]
  refine le_trans ?_ ((log_inc (div_nonneg hu (Nat.cast_nonneg p))).trans
    (Real.log_le_log (by positivity) (add_le_add_right ht _)))
  apply sub_le_sub_left
  rw [div_pow,mul_one_div]
  exact div_le_div_of_nonneg_right ((pow_le_pow_left₀ hu (hh p hp) 2).trans_eq (by norm_num))
    (by positivity)

def gentle (W : ℕ → ℝ) : Prop :=
  ∀ p : ℕ, p.Prime → (∀ j : ℕ, W (p^(j+1)) = 0) ∨ (geom W 4 p ∧ 24 ≤ (p:ℝ))

lemma gentle.val (h : gentle W) (hp : p.Prime) : W p ≤ 4 := by
  rcases h p hp with h|h
  · simpa using (h 0).trans_le (by norm_num : (0:ℝ) ≤ 4)
  · simpa using h.1 1

lemma gentle.cost (h : gentle W) (hp : p.Prime) (N : ℕ) :
    tail N 1 W p ≤ W p / p + 288/(p:ℝ)^2 ∨ N = 0 := by
  rcases N with _|k
  · exact Or.inr rfl
  left
  rw [tail,sum_range_succ',add_comm,zero_add,pow_one,tilt,Real.rpow_one]
  apply add_le_add_right
  rcases h p hp with h|h
  · simpa [tilt,h] using (by positivity : (0:ℝ) ≤ 288/(p:ℝ)^2)
  have hu := h.1.sum (by norm_num) hp (by linarith [h.2]) (σ:=1) (by simp) 2 k
  exact hu.trans_eq (by ring)
end Sift

end DM
end
