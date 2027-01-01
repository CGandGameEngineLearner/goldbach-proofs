import Conjectures.EdgePublic.FerroTwoRootClustering.Base

noncomputable section
namespace FTOD.Root.Ward
open Finset Equiv Matrix NormedSpace Press Axis
open scoped Classical

open scoped Matrix.Norms.L2Operator

variable {A : Type} [Fintype A] [DecidableEq A]

def plus (i : A) := spinX i + spinJ i

def minus (i : A) := spinX i - spinJ i

def raise (A : Type) [Fintype A] [DecidableEq A] : SpinOp A :=
  blockX univ + blockJ univ

lemma raise_sum : raise A = ∑ x : A, plus x := by
  rw [raise,blockX,blockJ,← sum_add_distrib]
  rfl

lemma plus_T (i : A) : (plus i)ᵀ = minus i := by
  rw [plus,minus, transpose_add, spinX_transpose,spinJ_transpose,sub_eq_add_neg]

lemma minus_T (i : A) : (minus i)ᵀ = plus i := by
  rw [← plus_T,transpose_transpose]

lemma plus_nn (i : A) (u v : A → Bool) : 0 ≤ plus i u v := by
  simp only [plus,Matrix.add_apply,spinX,spinJ,spinValue]
  split_ifs <;> norm_num

lemma minus_nn (i : A) (u v : A → Bool) : 0 ≤ minus i u v := by
  rw [← plus_T, transpose_apply]
  exact plus_nn _ _ _

lemma commute_X (i j : A) : Commute (spinX i) (spinX j) := by
  change spinX i * spinX j = spinX j * spinX i
  ext u v
  rw [spinX_mul,spinX_mul]
  simp only [spinX,spinFlip_comm i j]

lemma commute_J (i j : A) : Commute (spinJ i) (spinJ j) := by
  by_cases h : i = j
  · subst i; exact Commute.refl _
  change spinJ i * spinJ j = spinJ j * spinJ i
  ext u v
  rw [spinJ_mul,spinJ_mul]
  simp only [spinJ,spinFlip_comm i j,spinFlip_other h,spinFlip_other (Ne.symm h)]
  split <;> ring

lemma raise_minus (i : A) :
    raise A * minus i - minus i * raise A = (2:ℝ) • spinZ i := by
  have hx := totalX_comm_J ({i} : Finset A)
  have hy := totalJ_comm_X ({i} : Finset A)
  rw [show blockJ {i} = spinJ i by simp [blockJ],
    show blockZ {i} = spinZ i by simp [blockZ]] at hx
  rw [show blockX {i} = spinX i by simp [blockX],
    show blockZ {i} = spinZ i by simp [blockZ]] at hy
  have hx' : Commute (blockX univ) (spinX i) :=
    Commute.sum_left _ _ _ (fun j _ => commute_X j i)
  have hy' : Commute (blockJ univ) (spinJ i) :=
    Commute.sum_left _ _ _ (fun j _ => commute_J j i)
  rw [raise,minus,add_mul,mul_add,mul_sub,mul_sub,sub_mul,sub_mul,hx'.eq,hy'.eq]
  rw [show (2:ℝ) = 1+1 by norm_num, add_smul,one_smul]
  rw [show spinZ i + spinZ i = -(blockX univ * spinJ i - spinJ i * blockX univ) +
      (blockJ univ * spinX i - spinX i * blockJ univ) by rw [hx,hy,neg_neg]]
  abel

lemma raise_field :
    spinM A * raise A = raise A * spinM A + raise A := by
  have h₁ := totalX_comm_Z (univ : Finset A)
  have h₂ := totalJ_comm_Z (univ : Finset A)
  rw [blockZ_univ] at h₁ h₂
  rw [raise,mul_add,add_mul, show spinM A * blockX univ =
    blockX univ * spinM A + blockJ univ from by
      rw [add_comm (blockX univ * spinM A),← sub_eq_iff_eq_add,← neg_sub,h₁,neg_neg],
    show spinM A * blockJ univ = blockJ univ * spinM A + blockX univ from by
      rw [add_comm (blockJ univ * spinM A),← sub_eq_iff_eq_add,← neg_sub,h₂,neg_neg]]
  abel

lemma raise_tilt (l : ℕ) (β t : ℝ) :
    tilted l β t * raise (X l) = Real.exp t • (raise (X l) * tilted l β t) := by
  have hc : Commute (spinH l β) (raise (X l)) := by
    unfold spinH
    exact (Commute.sum_left univ _ _ (fun i _ =>
      (commute_totalX (tau l i)).add_right (commute_totalJ (tau l i)))).smul_left _
  let D := spinH l β + t • spinM (X l)
  have hs : SemiconjBy (raise (X l)) (D + t • (1 : SpinOp (X l))) D := by
    unfold SemiconjBy D
    rw [mul_add,mul_add,add_mul,Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,
      mul_one,raise_field,smul_add,hc.eq,add_assoc]
  let _ : NormedAlgebra ℚ (SpinOp (X l)) := .restrictScalars ℚ ℝ _
  have h := hs.exp_right.eq
  rw [shifted_exp,Matrix.mul_smul] at h
  exact h.symm

end FTOD.Root.Ward
