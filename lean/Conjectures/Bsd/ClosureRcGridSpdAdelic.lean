import Mathlib
import Conjectures.Bsd.ClosureExportRcSqVfMega

open Conjectures.Bsd.RcSqVfMega.Grid
open Finset Matrix

namespace GridBounds

variable {n m : Type} [Fintype n] [Fintype m]

lemma vnn (x : n → ℝ) : 0 ≤ vnorm x := Real.sqrt_nonneg _

lemma vdot (x : n → ℝ) : dotProduct x x = ∑ i, (x i)^2 := by
  simp only [dotProduct,sq]

lemma vsq (x : n → ℝ) : (vnorm x)^2 = dotProduct x x := by
  apply Real.sq_sqrt
  rw [vdot]
  exact sum_nonneg fun i _ => sq_nonneg _

lemma ventry (x : n → ℝ) (i : n) : |x i| ≤ vnorm x := by
  apply le_of_sq_le_sq _ (vnn x)
  rw [sq_abs,vsq,vdot]
  exact single_le_sum (fun j _ => sq_nonneg (x j)) (mem_univ i)

lemma cs (x y : n → ℝ) : |dotProduct x y| ≤ vnorm x * vnorm y := by
  apply le_of_sq_le_sq _ (mul_nonneg (vnn x) (vnn y))
  rw [sq_abs,mul_pow,vsq,vsq,vdot,vdot]
  exact sum_mul_sq_le_sq_mul_sq univ x y

lemma vtri (x y : n → ℝ) : vnorm (x+y) ≤ vnorm x + vnorm y := by
  apply le_of_sq_le_sq _ (add_nonneg (vnn x) (vnn y))
  rw [vsq,add_dotProduct,dotProduct_add,dotProduct_add,dotProduct_comm y x]
  nlinarith only [vsq x, vsq y, (le_abs_self _).trans (cs x y)]

lemma rows (A : Matrix m n ℝ) (i : m) : vnorm (A i) ≤ frobNorm A := by
  apply Real.sqrt_le_sqrt
  rw [vdot]
  exact single_le_sum (f := fun k => ∑ j, (A k j)^2)
    (fun k _ => sum_nonneg fun j _ => sq_nonneg _) (mem_univ i)

lemma operator (A : Matrix m n ℝ) (x : n → ℝ) :
    vnorm (A.mulVec x) ≤ frobNorm A * vnorm x := by
  have ha : 0 ≤ frobSq A := sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (vnn x))
  rw [vsq,vdot,mul_pow,Real.sq_sqrt ha,frobSq,Finset.sum_mul]
  apply sum_le_sum
  intro i _
  have he := pow_le_pow_left₀ (abs_nonneg _) (cs (A i) x) 2
  rw [sq_abs,mul_pow,vsq,vdot] at he
  exact he

lemma scalar_pos (x : ℝ) (hx : 0 ≤ x) :
    x^2 ≤ Real.exp x + Real.exp (-x) - 2 ∧
    Real.exp x + Real.exp (-x) - 2 ≤ Real.exp x * x^2 := by
  constructor
  · have h := Real.self_le_sinh_iff.mpr (show 0 ≤ x / 2 by positivity)
    have e : Real.cosh x = 1 + 2 * Real.sinh (x/2)^2 := by
      have eq := Real.cosh_two_mul (x/2)
      rw [show 2*(x/2) = x by ring] at eq
      linarith only [eq,Real.cosh_sq_sub_sinh_sq (x/2)]
    rw [Real.cosh_eq] at e
    linarith only [e,pow_le_pow_left₀ (by positivity) h 2]
  · have h : (1 - Real.exp (-x))^2 ≤ x^2 := by
      have hv : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      exact pow_le_pow_left₀ (by linarith) (by linarith only [Real.add_one_le_exp (-x)]) _
    have eq : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
    calc
      _ = Real.exp x * (1-Real.exp (-x))^2 := by
        linear_combination (2 - Real.exp (-x)) * eq
      _ ≤ _ := mul_le_mul_of_nonneg_left h (Real.exp_pos _).le

lemma scalar (x d : ℝ) (hd : |x| ≤ d) :
    x^2 ≤ Real.exp x + Real.exp (-x) - 2 ∧
    Real.exp x + Real.exp (-x) - 2 ≤ Real.exp d * x^2 := by
  have h := scalar_pos |x| (abs_nonneg _)
  rw [sq_abs] at h
  have e : Real.exp |x| + Real.exp (-|x|) = Real.exp x + Real.exp (-x) := by
    rcases le_total 0 x with a|a
    · rw [abs_of_nonneg a]
    · rw [abs_of_nonpos a,neg_neg,add_comm]
  rw [e] at h
  exact ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hd) (sq_nonneg _))⟩

variable [DecidableEq n]

lemma diagProd (a b : n → ℝ) :
    diagExp (-a) * diagExp b = diagExp (b-a) := by
  unfold diagExp
  rw [diagonal_mul_diagonal]
  congr 1
  funext i
  rw [Pi.neg_apply,Pi.sub_apply,sub_eq_add_neg,Real.exp_add,mul_comm]

lemma flatProd (g : Matrix.GeneralLinearGroup n ℝ) (a b : n → ℝ) :
    (flatMat g a)⁻¹ * flatMat g b = g.inv * diagExp (b-a) * g.val := by
  have he : g.inv.transpose * g.val.transpose = 1 := by
    rw [← Matrix.transpose_mul, g.val_inv, Matrix.transpose_one]
  have calcProd : ∀ y : n → ℝ,
      (g.inv * diagExp (-a) * g.inv.transpose) * flatMat g y =
        g.inv * diagExp (y-a) * g.val := by
    intro y
    unfold flatMat
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ g.inv.transpose,
      he,Matrix.mul_one,Matrix.mul_assoc g.inv,diagProd]
  have eq : diagExp (a-a) = 1 := by
    simp [diagExp]
  have h := calcProd a
  rw [eq,Matrix.mul_one,g.inv_val] at h
  rw [Matrix.inv_eq_left_inv h]
  exact calcProd b

lemma flatTrace (g : Matrix.GeneralLinearGroup n ℝ) (a b : n → ℝ) :
    ((flatMat g a)⁻¹ * flatMat g b).trace = ∑ i, Real.exp (b i - a i) := by
  rw [flatProd,Matrix.trace_mul_cycle,g.val_inv,Matrix.one_mul,diagExp,Matrix.trace_diagonal]
  rfl

lemma defect (M : SpdMetricModel n) (g : Matrix.GeneralLinearGroup n ℝ) (a b : n → ℝ) :
    spdDefect (M.flat g a) (M.flat g b) =
      ∑ i : n, (Real.exp (b i-a i) + Real.exp (-(b i-a i)) - 2) := by
  unfold spdDefect
  rw [M.flat_val,M.flat_val,sub_mul,mul_sub,mul_sub]
  simp only [Matrix.trace_sub, flatTrace, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← neg_sub (a i) (b i),sub_self,sub_self,Real.exp_zero]
  ring

lemma dist_flat (M : SpdMetricModel n) (g : Matrix.GeneralLinearGroup n ℝ) (a b : n → ℝ) :
    M.dist (M.flat g a) (M.flat g b) = vnorm (b-a) := by
  rw [SpdMetricModel.dist,M.dsq_flat,vnorm,vdot]
  rfl

lemma chord_dist (M : SpdMetricModel n) (g : Matrix.GeneralLinearGroup n ℝ) (a b : n → ℝ)
    (s t : ℝ) :
    M.dist (M.chord (M.flat g a) (M.flat g b) s) (M.chord (M.flat g a) (M.flat g b) t) =
      |t-s| * M.dist (M.flat g a) (M.flat g b) := by
  simp only [M.chord_flat,SpdMetricModel.dist,M.dsq_flat]
  rw [← Real.sqrt_sq_eq_abs (t-s),← Real.sqrt_mul (sq_nonneg _),Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring


end GridBounds
open GridBounds

theorem Conjectures.Bsd.ClosureRcGridSpdAdelic : (
Conjectures.Bsd.RcSqVfMega.Targets.GridSpdAdelicTheory
) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro n _ x y
    exact ⟨vnn x,vsq x,(le_abs_self _).trans (cs x y),cs x y,vtri x y⟩
  · intro m n _ _ A x
    exact ⟨operator A x,rows A,fun i j => (ventry (A i) j).trans (rows A i)⟩
  · intro n _ _ M g a b s t
    have h (i : n) := scalar (b i-a i) (vnorm (b-a)) (ventry (b-a) i)
    refine ⟨dist_flat M g a b,chord_dist M g a b s t,defect M g a b,?_,?_⟩
    · rw [M.dsq_flat,defect]
      exact Finset.sum_le_sum fun i _ => (h i).1
    · rw [defect,M.dsq_flat,dist_flat,Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => (h i).2
  · intro K _ _ H I _ _ x
    obtain ⟨a,b,hb,ha,hb',he,h₁,h₂⟩ := H.exists_num_den x
    constructor
    · rw [H.adelicCost_eq]
      exact add_nonneg (by positivity) H.rdLog_nonneg
    · apply H.clear_rowPrice_le _ b _ hb hb' _ h₂
      · rw [smul_smul,he]
        exact (H.rowHt_smul a (1 : Matrix I I K)).trans (by rw [H.rowHt_one,add_zero]; exact h₁)
      · rw [smul_smul,he]
        exact H.integral_scalar ha
