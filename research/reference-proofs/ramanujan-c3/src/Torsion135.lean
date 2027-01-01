import RadicalConsequence134
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v : ℂ → GLPoints m ℂ}

theorem involution_unipotent (x : Square m) (hu : IsNilpotent (x - 1))
    (h : x ^ 2 = 1) : x = 1 := by
  have e : (x - 1) * (x - 1) = (-2 : ℂ) • (x - 1) := by
    rw [neg_smul,two_smul,sub_mul,mul_sub,← pow_two,h,one_mul,mul_one]
    abel
  have pow (i : ℕ) : (x - 1) ^ (i+1) = (-2 : ℂ) ^ i • (x - 1) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ,ih,smul_mul_assoc,e,smul_smul,pow_succ]
  obtain ⟨k,hk⟩ := hu
  have hz := pow k
  rw [pow_succ,hk,zero_mul] at hz
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz.symm).resolve_left (by norm_num))

theorem reflection_four : reflection ^ 4 = 1 := by
  have sq : reflection * reflection = -1 := by
    apply Subtype.ext
    change reflection.val * reflection.val = -1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [reflection,Matrix.mul_apply,Fin.sum_univ_two]
  rw [show (4 : ℕ) = 2 * 2 from rfl,pow_mul,pow_two reflection,sq,neg_sq,one_pow]

#print axioms involution_unipotent
#print axioms reflection_four
