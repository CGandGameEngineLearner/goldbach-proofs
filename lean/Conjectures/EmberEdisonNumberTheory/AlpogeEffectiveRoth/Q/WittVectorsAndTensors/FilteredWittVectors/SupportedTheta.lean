module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.Q.WittVectorsAndTensors.FilteredWittVectors.MulCompatibleAddSubgroups

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section
namespace WittVectorDegrees
namespace XMemSupportedSupportedEqAdjoinXTheory
open MvPolynomial
open scoped Polynomial

section Theta
variable {σ k : Type*} [CommRing k] [Nontrivial k] [DecidableEq σ]

def aevalIdentity_4 (v : σ) : MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X] :=
  aeval fun u => if u = v then Polynomial.X else Polynomial.C (X u)

theorem aevalIdentity_390 (v : σ) : aevalIdentity_4 (k := k) v (X v) = Polynomial.X := by simp [aevalIdentity_4]

theorem aevalIdentityEqF (v : σ) (f : MvPolynomial σ k) : (aevalIdentity_4 v f).eval (X v) = f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [aevalIdentity_4, Polynomial.algebraMap_apply]
  | add f g hf hg => rw [map_add, Polynomial.eval_add, hf, hg]
  | mul_X f u hf =>
    rw [map_mul, Polynomial.eval_mul, hf]
    simp only [aevalIdentity_4, aeval_X]
    split_ifs with h <;> simp [h]

theorem aevalIdentityEqPolynomial_3 {v : σ} {s : Set σ} (hvImpl : v ∉ s) {g : MvPolynomial σ k}
    (hg : g ∈ supported k s) : aevalIdentity_4 v g = Polynomial.C g := by
  rw [supported_eq_adjoin_X] at hg
  induction hg using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    have : u ≠ v := fun h => hvImpl (h ▸ hu)
    simp [aevalIdentity_4, this]
  | algebraMap r => simp [aevalIdentity_4, Polynomial.algebraMap_apply]
  | add x y _ _ hx hy => rw [map_add, hx, hy, Polynomial.C_add]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy, Polynomial.C_mul]

def CoeffCondition_15 (S : Subalgebra k (MvPolynomial σ k)) (P : (MvPolynomial σ k)[X]) : Prop :=
  ∀ r, P.coeff r ∈ S

variable {S : Subalgebra k (MvPolynomial σ k)} {P Q : (MvPolynomial σ k)[X]}

theorem CoeffCondition_15.add (hP : CoeffCondition_15 S P) (hQ : CoeffCondition_15 S Q) : CoeffCondition_15 S (P + Q) := fun r => by
  rw [Polynomial.coeff_add]; exact S.add_mem (hP r) (hQ r)

theorem CoeffCondition_15.intermediateFieldGt (hP : CoeffCondition_15 S P) (hQ : CoeffCondition_15 S Q) : CoeffCondition_15 S (P - Q) := fun r => by
  rw [Polynomial.coeff_sub]; exact S.sub_mem (hP r) (hQ r)

theorem CoeffCondition_15.mul (hP : CoeffCondition_15 S P) (hQ : CoeffCondition_15 S Q) : CoeffCondition_15 S (P * Q) := fun r => by
  rw [Polynomial.coeff_mul]; exact S.sum_mem fun x _ => S.mul_mem (hP _) (hQ _)

theorem CoeffCondition_15.C {a : MvPolynomial σ k} (ha : a ∈ S) : CoeffCondition_15 S (Polynomial.C a) := fun r => by
  rw [Polynomial.coeff_C]; split_ifs
  · exact ha
  · exact S.zero_mem

theorem CoeffCondition_15.polynomialMvPolynomial_16 (m : ℕ) : CoeffCondition_15 S (Polynomial.X ^ m) := fun r => by
  rw [Polynomial.coeff_X_pow]; split_ifs
  · exact S.one_mem
  · exact S.zero_mem

theorem CoeffCondition_15.X : CoeffCondition_15 S Polynomial.X := by
  simpa using CoeffCondition_15.polynomialMvPolynomial_16 (S := S) 1

theorem CoeffCondition_15.derivPowerSeries (hP : CoeffCondition_15 S P) : CoeffCondition_15 S (Polynomial.derivative P) := fun r => by
  rw [Polynomial.coeff_derivative]
  exact S.mul_mem (hP _) (S.add_mem (S.natCast_mem r) S.one_mem)

theorem coeffConditionSupported {v : σ} {s : Set σ} {f : MvPolynomial σ k} (hf : f ∈ supported k s) :
    CoeffCondition_15 (supported k (s \ {v})) (aevalIdentity_4 v f) := by
  rw [supported_eq_adjoin_X] at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    by_cases h : u = v
    · simp only [aevalIdentity_4, aeval_X, h, if_true]; exact CoeffCondition_15.X
    · simp only [aevalIdentity_4, aeval_X, h, if_false]
      exact CoeffCondition_15.C (X_mem_supported.mpr ⟨hu, h⟩)
  | algebraMap r =>
    rw [AlgHom.commutes, Polynomial.algebraMap_apply]
    exact CoeffCondition_15.C (Subalgebra.algebraMap_mem _ r)
  | add x y _ _ hx hy => rw [map_add]; exact hx.add hy
  | mul x y _ _ hx hy => rw [map_mul]; exact hx.mul hy

theorem aevalIdentityEqP_4 {v : σ} {s : Set σ} (hvImpl : v ∉ s) (hP : CoeffCondition_15 (supported k s) P) :
    aevalIdentity_4 v (P.eval (X v)) = P := by
  calc aevalIdentity_4 v (P.eval (X v))
      = aevalIdentity_4 v (∑ r ∈ Finset.range (P.natDegree + 1), P.coeff r * X v ^ r) := by
        rw [Polynomial.eval_eq_sum_range]
    _ = ∑ r ∈ Finset.range (P.natDegree + 1), Polynomial.C (P.coeff r) * Polynomial.X ^ r := by
        simp only [map_sum, map_mul, map_pow, aevalIdentityEqPolynomial_3 hvImpl (hP _), aevalIdentity_390]
    _ = P := P.as_sum_range_C_mul_X_pow.symm

theorem pEqZero_4 {v : σ} {s : Set σ} (hvImpl : v ∉ s) (hP : CoeffCondition_15 (supported k s) P)
    (h : P.eval (X v) = 0) : P = 0 := by
  rw [← aevalIdentityEqP_4 hvImpl hP, h, map_zero]

end Theta

section Dc
variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

def supportEqUpdate (δ : Derivation k A A) (P : A[X]) : A[X] :=
  ∑ r ∈ Finset.range (P.natDegree + 1), Polynomial.monomial r (δ (P.coeff r))

theorem coeffIdentity_59 (δ : Derivation k A A) (P : A[X]) (r : ℕ) : (supportEqUpdate δ P).coeff r = δ (P.coeff r) := by
  classical
  simp only [supportEqUpdate, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at h; omega), map_zero]

theorem evalIdentity_126 (δ : Derivation k A A) (P : A[X]) (x : A) :
    δ (P.eval x) = (supportEqUpdate δ P).eval x + (Polynomial.derivative P).eval x * δ x := by
  have hd : Polynomial.derivative P = ∑ r ∈ Finset.range (P.natDegree + 1),
      Polynomial.C (P.coeff r * r) * Polynomial.X ^ (r - 1) := by
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
    simp only [map_sum, Polynomial.derivative_C_mul_X_pow]
  rw [Polynomial.eval_eq_sum_range, hd, supportEqUpdate]
  simp only [map_sum, Polynomial.eval_finsetSum, Polynomial.eval_monomial, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul]
  ring

end Dc

end XMemSupportedSupportedEqAdjoinXTheory
end WittVectorDegrees
