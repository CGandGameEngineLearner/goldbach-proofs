import Conjectures.EdgePublic.FerroPressureDifferentiability.MeasurePair

noncomputable section
namespace FTOD.Press
open Matrix NormedSpace Finset Equiv
open scoped Classical Matrix.Norms.L2Operator

namespace Basis

variable {l : ℕ} {J : Type} [Fintype J]

lemma pair_sum_cast (x y : Pair) :
    ∑ r, (proj r x y : ℂ) = if x=y then 1 else 0 := by
  rw [← Complex.ofReal_sum,proj_id]
  split <;> simp

lemma pair_flip_cast (x y : Pair) :
    ∑ r, (proj r x y : ℂ) * sgn r = if y=x.swap then 1 else 0 := by
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_sum,proj_flip]
  split <;> simp

lemma pulse_affine (α : ℝ) (b : Option Bool) (z : ℂ) (x y c : ℝ) :
    pulse α b z x y c = pulse α b z x y 0 +
      (c:ℂ)*(if b.isSome then (α:ℂ)^2*z else 0) := by
  cases b <;> simp [pulse, mul_comm]

lemma pulse_flip (α : ℝ) (b : Option Bool) (z : ℂ) (x y c : ℝ) :
    pulse α b z x y c = pulse α b z y x c := by
  cases b <;> simp [pulse, mul_comm]

lemma weighted (α m : ℝ) (b : Option Bool) (z : ℂ) (x y r : Pair) :
    (proj r x y : ℂ) * pulse α b z (spinValue r.1-m) (spinValue r.2-m) (sgn r) =
      (proj r x y : ℂ) * pulse α b z (spinValue x.1-m) (spinValue x.2-m) 0 +
      ((proj r x y : ℂ) * sgn r) * (if b.isSome then (α:ℂ)^2*z else 0) := by
  by_cases h : proj r x y = 0
  · simp [h]
  have he : amp r x ≠ 0 := fun hx => h (by simp [proj,hx])
  rw [mul_assoc,← mul_add,← pulse_affine]
  rcases amp_ne he with e|e
  · rw [e]
  · rw [e]; exact congrArg (_ * ·) (pulse_flip _ _ _ _ _ _)

def pairOf (u : Bool → Bool) : Pair := (u false,u true)

theorem gate_expand (α m : ℝ) (b : Option Bool) (z : ℂ) (u v : Bool → Bool) :
    gate α m b z u v =
      ∑ r : Pair, (proj r (pairOf u) (pairOf v) : ℂ) *
        pulse α b z (spinValue r.1-m) (spinValue r.2-m) (sgn r) := by
  have eq (p q : Bool → Bool) : pairOf p = pairOf q ↔ p = q := by
    constructor
    · intro h
      funext x
      cases x
      · exact congrArg Prod.fst h
      · exact congrArg Prod.snd h
    · exact congrArg pairOf
  have ev : (pairOf u).swap = pairOf (fun i => u (!i)) := rfl
  simp only [weighted,sum_add_distrib,← sum_mul,pair_sum_cast,pair_flip_cast,ev,eq,ite_mul,
    one_mul,zero_mul,gate]
  rfl

def test (α m : ℝ) (b : Option Bool) (z : ℂ) (r : Pair) :=
  pulse α b z (spinValue r.1-m) (spinValue r.2-m) (sgn r)

theorem gate_product (e : Pairs l J) (α m : ℝ) (ι : J → Option Bool) (z : ℂ)
    (x y : Col l) :
    (∏ j, gate α m (ι j) z (fun i => x (e (j,i))) (fun i => y (e (j,i)))) =
      ∑ r : J → Pair, (W e r x y:ℂ) * ∏ j, test α m (ι j) z (r j) := by
  simp only [gate_expand]
  refine (Fintype.prod_sum (fun j r => (proj r (bits e x j) (bits e y j):ℂ) *
    test α m (ι j) z r)).trans ?_
  simp only [prod_mul_distrib,W,Complex.ofReal_prod]

theorem edge_compat (e : Pairs l J) (m : ℝ) (r : J → Pair) (x y : Col l)
    (h : W e r x y ≠ 0) :
    edgeSum e m ((encode e).symm r) = edgeSum e m x := by
  funext j
  have hh : amp (r j) (bits e x j) ≠ 0 := by
    intro he
    exact h (prod_eq_zero (mem_univ j) (by simp [proj,he]))
  have he : bits e ((encode e).symm r) j = r j := congrFun ((encode e).apply_symm_apply r) j
  change spinValue (bits e ((encode e).symm r) j).1 - m +
      (spinValue (bits e ((encode e).symm r) j).2 - m) =
    spinValue (bits e x j).1 - m + (spinValue (bits e x j).2 - m)
  rw [he]
  rcases amp_ne hh with he|he
  · rw [he]
  · rw [he]; exact add_comm _ _

end Basis

end FTOD.Press
end
