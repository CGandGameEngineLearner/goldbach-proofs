import WeightDense145
namespace ResearchSupport.Defs.Ramanujan.C3.Specialization
open GroupModel Matrix
noncomputable section
variable {K L : Type} [Field K] [Field L] [Algebra K L] {n r : ℕ}
  {A : Subalgebra K L} (f : A →ₐ[K] K)

variable {ι : Type} (S : Subalgebra L (ι → L))
theorem const_mem (x : L) : (fun _ : ι => x) ∈ S := S.algebraMap_mem x

theorem poly_mem (q : Polynomial L) (g : ι → L) (hg : g ∈ S) :
    (fun i => q.eval (g i)) ∈ S := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact S.add_mem hp hq
  | monomial k c =>
    simp only [Polynomial.eval_monomial]
    exact S.mul_mem (const_mem S c) (S.pow_mem hg k)

theorem mv_mem {σ F : Type} [Field F] (e : F →+* L) (q : MvPolynomial σ F)
    (g : ι → σ → L) (hg : ∀ s, (fun i => g i s) ∈ S) :
    (fun i => MvPolynomial.eval₂ e (g i) q) ∈ S := by
  induction q using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.eval₂_C]; exact const_mem S _
  | add p q hp hq =>
    simp only [MvPolynomial.eval₂_add]
    exact S.add_mem hp hq
  | mul_X p i hp =>
    simp only [MvPolynomial.eval₂_mul,MvPolynomial.eval₂_X]
    exact S.mul_mem hp (hg i)

#print axioms poly_mem
#print axioms mv_mem
