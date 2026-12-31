
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.EndoscopyLGroup.SpinReduction
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

noncomputable section
namespace LanglandsGroups.EndoscopyLGroup

namespace Spin
open Matrix ClassicalGroups

theorem middle_det (g : SO₄) (h : Fixed g 0) (l : Fixed g 3) :
    mat g 1 1 * mat g 2 2 - mat g 1 2 * mat g 2 1 = 1 := by
  have e : (mat g).det = 1 := congrArg Units.val (show GeneralLinearGroup.det g.val = 1 from g.property.2)
  rw [det_succ_column_zero, Fin.sum_univ_four, h 0,h 1,h 2,h 3] at e
  simp only [Matrix.one_apply, ↓reduceIte, Fin.isValue, pow_zero, Fin.val_zero,
    mul_one, one_mul] at e
  have a : (mat g).submatrix (Fin.succAbove (0 : Fin 4)) Fin.succ =
      (mat g).submatrix Fin.succ Fin.succ := by simp
  rw [a,det_fin_three] at e
  simpa [Matrix.submatrix_apply,l 1,l 2,l 3] using e

theorem middle (g : SO₄) (h : Fixed g 0) (l : Fixed g 3) :
    mat g 1 1 * mat g 2 2 = 1 ∧ mat g 1 2 = 0 ∧ mat g 2 1 = 0 := by
  have e := preserve g 1 2
  have a := null g 1
  have b := null g 2
  simp [row_first g l,orth] at a b e
  have det := middle_det g h l
  have t : mat g 1 1 * mat g 2 2 = 1 := by linear_combination (det - e)/2
  obtain ⟨hn,hm⟩ := mul_ne_zero_iff.mp (show mat g 1 1 * mat g 2 2 ≠ 0 by rw [t];exact one_ne_zero)
  exact ⟨t,b.resolve_right hm,a.resolve_left hn⟩

def tor (z : ℂ) (hz : z ≠ 0) : S := ⟨!![z,0;0,z⁻¹],by simp [det_fin_two,hz]⟩

theorem finish (g : SO₄) (h : Fixed g 0) (l : Fixed g 3) : g ∈ cover.range := by
  obtain ⟨p,u,v⟩ := middle g h l
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (mat g 1 1) (show 0 < 2 by decide)
  have hn : a ≠ 0 := by
    intro e
    rw [← ha,e,zero_pow (by decide),zero_mul] at p
    exact zero_ne_one p
  have b : mat g 2 2 = a⁻¹*a⁻¹ := by
    rw [← ha] at p
    rw [← sq, inv_pow,inv_eq_of_mul_eq_one_right p]
  let X := (tor a hn,tor a⁻¹ (inv_ne_zero hn))
  refine ⟨X,Subtype.ext (GeneralLinearGroup.ext ?_)⟩
  intro i j
  change (prod X).val i j = mat g i j
  rw [entry]
  have a1 : mat g 0 1 = 0 := row_first g l 1
  have a2 : mat g 0 2 = 0 := row_first g l 2
  have b1 : mat g 3 1 = 0 := row_last g h 1
  have b2 : mat g 3 2 = 0 := row_last g h 2
  fin_cases i <;> fin_cases j <;>
    simp [row,col,X,tor,hn,a1,a2,b1,b2,h 0,h 1,h 2,h 3,l 0,l 1,l 2,l 3,
      u,v,b,← ha,pow_two]

theorem onto : Function.Surjective cover := by
  intro g
  obtain ⟨x,h⟩ := firstStep g
  obtain ⟨y,e,f⟩ := secondStep _ h
  exact lift_back _ x (lift_back _ y (finish _ e f))

/-- By cover_ker the denominator is precisely the diagonal μ₂. -/
def spinIso : (S × S) ⧸ cover.ker ≃* SO₄ :=
  QuotientGroup.quotientKerEquivOfSurjective cover onto

end Spin

end LanglandsGroups.EndoscopyLGroup
