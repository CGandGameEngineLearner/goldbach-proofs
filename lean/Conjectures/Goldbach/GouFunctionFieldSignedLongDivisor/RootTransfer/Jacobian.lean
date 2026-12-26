import Conjectures.Goldbach.GouFunctionFieldSignedLongDivisor.RootTransfer.RootMatrix
import Conjectures.Goldbach.GouFunctionFieldSignedLongDivisor.RootTransfer.PowerCoeffs
import Conjectures.Goldbach.GouFunctionFieldSignedLongDivisor.RootTransfer.TraceLimit

/-!
# Differentiating the coefficient map along root directions

We take the coefficient of the linear term on a polynomial line. Moving
one root gives a column of the cofactor basis, even before restricting to
the squarefree locus. No analytic differentiability is needed.
-/

noncomputable section
open scoped Classical BigOperators
open Finset Matrix Polynomial TgfqtShortProof

namespace RootTransfer

variable {σ K : Type} [Field K] {n p : ℕ} [Fact p.Prime]

def lineMap (v : σ → K) : MvPolynomial σ K →+* K[X] :=
  MvPolynomial.eval₂Hom C (fun a => C (v a) * X)

theorem line_eval (P : MvPolynomial σ K) (v : σ → K) (t : K) :
    (lineMap v P).eval t = MvPolynomial.eval (fun i => t * v i) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [lineMap,MvPolynomial.eval₂Hom_C]
  | add P Q hP hQ => rw [map_add,eval_add,hP,hQ,map_add]
  | mul_X P i hP =>
    rw [map_mul,eval_mul,hP,map_mul,MvPolynomial.eval_X]
    simp only [lineMap,MvPolynomial.eval₂Hom_X',eval_mul,eval_C,eval_X]
    rw [mul_comm (v i)]

theorem line_deriv [Fintype σ] [DecidableEq σ] (P : MvPolynomial σ K) (v : σ → K) :
    (lineMap v P).derivative.eval 0 = ∑ a, P.coeff (Finsupp.single a 1) * v a := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [lineMap,MvPolynomial.eval₂Hom_C,derivative_C,eval_zero]
    symm
    apply sum_eq_zero
    intro i _
    have hn : (0 : Idx σ) ≠ Finsupp.single i 1 := by
      intro he
      simpa using congrArg Finsupp.degree he
    rw [MvPolynomial.coeff_C,ite_eq_right hn,zero_mul]
  | add P Q hP hQ =>
    rw [map_add,map_add,eval_add,hP,hQ,← sum_add_distrib]
    exact sum_congr rfl fun i _ => (add_mul _ _ _).symm
  | mul_X P i _ =>
    have hx : lineMap v (MvPolynomial.X i) = C (v i) * X := MvPolynomial.eval₂Hom_X' _ _ _
    rw [map_mul,hx,derivative_mul,derivative_mul,derivative_C,derivative_X,
      eval_add,eval_mul,eval_mul (p:=lineMap v P),line_eval,sum_eq_single_of_mem i (mem_univ _)]
    · have he := MvPolynomial.coeff_mul_X 0 i P
      rw [zero_add] at he
      rw [he,← MvPolynomial.constantCoeff_eq,← MvPolynomial.eval_zero]
      simp
    · intro j _ hji
      rw [MvPolynomial.coeff_mul_X']
      simp [Ne.symm hji]

omit [Fact p.Prime] in
theorem line_power [Infinite K] (v : σ → K) [Fintype σ] [DecidableEq σ]
    (P : MvPolynomial σ K) {π : K} (hπ : π ≠ 0) (a b : K)
    (h : ∀ t : K, π * MvPolynomial.eval (fun i => t * v i) P =
      ((a + π*t)^p - a^p) * b) :
    (∑ i, P.coeff (Finsupp.single i 1) * v i) = b * (dPower p).eval a := by
  have he : C π * lineMap v P = ((C a + C π * X)^p - C (a^p)) * C b := by
    apply Polynomial.funext
    intro t
    simp only [eval_mul,eval_sub,eval_add,eval_C,eval_pow,eval_X,line_eval]
    exact h t
  have hd := congrArg (fun f : K[X] => f.derivative.eval 0) he
  simp only [derivative_mul,derivative_C,zero_mul,zero_add,derivative_pow,map_sub,map_add,
    derivative_X,mul_one,sub_zero,mul_zero,add_zero,eval_mul,eval_C,eval_pow,eval_add,eval_X] at hd
  rw [← line_deriv]
  apply mul_left_cancel₀ hπ
  rw [hd,dPower,eval_mul,eval_C,eval_pow,eval_X]
  ring

def raised (v : Fin n → K) (m : ℕ) : Fin n → K := fun i => v i ^ m

theorem raised_mul (v : Fin n → K) (m r : ℕ) :
    raised v (m*r) = raised (raised v m) r := by
  funext i
  exact pow_mul _ _ _

@[simp] theorem raised_one (v : Fin n → K) : raised v 1 = v := by
  funext i
  exact pow_one _

theorem raised_perturb (v : Fin n → K) (j : Fin n) (c : K) (r : ℕ) :
    raised (Function.update v j c) r = Function.update (raised v r) j (c^r) := by
  funext i
  by_cases hi : i = j <;> simp [raised,hi]

theorem slope_mul (v : Fin n → K) {r s : ℕ} (hr : 0 < r) (hs : 0 < s) :
    slope (raised v r) s * slope v r = slope v (r*s) := by
  rw [slope,slope,slope,diagonal_mul_diagonal]
  congr 1
  funext i
  rw [← dPower_chain hr hs,eval_mul,eval_comp,eval_pow,eval_X]
  rfl

@[simp] theorem slope_one (v : Fin n → K) : slope v 1 = 1 := by
  simp [slope,dPower,Matrix.diagonal_one]

def coeffPoint (v : Fin n → K) := vecOf n (rootPoly v)

def represents (p : ℕ) [Fact p.Prime] (z π : K) (v : Fin n → K)
    (H : Fin n → MvPolynomial (Fin n) K) : Prop :=
  ∀ w : Fin n → K, ∀ i, π * MvPolynomial.eval w (H i) =
    phi p z (fun j => coeffPoint v j + π * w j) i - coeffPoint (raised v p) i

theorem jac_basis [Infinite K] {z π : K} (hz : IsPrimitiveRoot z p) (ho : p ≠ 2)
    (hπ : π ≠ 0) {v : Fin n → K} {H : Fin n → MvPolynomial (Fin n) K}
    (hH : represents p z π v H) :
    jac H * rootBasis v = rootBasis (raised v p) * slope v p := by
  ext i j
  rw [Matrix.mul_apply,slope,Matrix.mul_diagonal]
  apply line_power (p:=p) (fun a => rootBasis v a j) (H i) hπ (v j)
  intro t
  rw [hH]
  let W := Function.update v j (v j + π*t)
  have he : (fun a => coeffPoint v a + π * (t * rootBasis v a j)) = coeffPoint W := by
    funext a
    unfold coeffPoint W
    rw [root_perturb_coeff,mul_assoc]
  rw [he,coeffPoint,phi_roots hz ho]
  let c := (v j + π*t)^p - v j^p
  have he' : raised W p = Function.update (raised v p) j (raised v p j + c) := by
    unfold W
    rw [raised_perturb,show raised v p j + c = (v j+π*t)^p by unfold raised c; ring]
  change coeffPoint (raised W p) i - coeffPoint (raised v p) i = _
  rw [he',coeffPoint,root_perturb_coeff,coeffPoint,add_sub_cancel_left]

theorem jac_forward [Infinite K] {z π : K} (hz : IsPrimitiveRoot z p) (ho : p ≠ 2)
    (hπ : π ≠ 0) (v : Fin n → K) {H : ℕ → Fin n → MvPolynomial (Fin n) K}
    (hH : ∀ b, represents p z π (raised v (p^b)) (H b)) (m : ℕ) :
    forward (fun b => jac (H b)) m * rootBasis v =
      rootBasis (raised v (p^m)) * slope v (p^m) := by
  induction m with
  | zero => simp [forward]
  | succ m ih =>
    have hp := (Fact.out : p.Prime).pos
    rw [forward,Matrix.mul_assoc,ih,← Matrix.mul_assoc,jac_basis hz ho hπ (hH m),
      Matrix.mul_assoc,slope_mul v (pow_pos hp m) hp,pow_succ,raised_mul]

end RootTransfer
