import NoRoots135
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v : ℂ → GLPoints m ℂ}

theorem nil_eigen_right (Y X : Square m) (a : ℂ) (h : Y * X = a • Y)
    (hn : IsNilpotent X) : Y * X = 0 := by
  have e (n : ℕ) : Y * X^n = a^n • Y := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,← mul_assoc,ih,smul_mul_assoc,h,smul_smul,pow_succ]
  obtain ⟨n,hx⟩ := hn
  have he := e n
  rw [hx,mul_zero] at he
  by_cases ha : a = 0
  · rw [h,ha,zero_smul]
  rw [(smul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ ha),zero_mul]

theorem torus_unipotent (t : SplitPoints r ℂ) (hu : IsNilpotent ((T.t t).val - 1)) :
    T.t t = 1 := by
  let A := torusCoefficients T
  have e : (∑ a ∈ A.support, A.coeff a) = 1 := by
    ext i j
    rw [Matrix.sum_apply,A.total]
  apply Units.ext
  change (T.t t).val = 1
  apply sub_eq_zero.mp
  rw [← one_mul ((T.t t).val - 1),← e,Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro a ha
  rw [e]
  apply nil_eigen_right _ _ (weightCharacter ℂ a t - 1) _ hu
  rw [mul_sub,mul_one,sub_smul,one_smul]
  congr 1
  ext i j
  rw [A.eigen t i j a ha,Matrix.smul_apply,smul_eq_mul,mul_comm]

#print axioms torus_unipotent
