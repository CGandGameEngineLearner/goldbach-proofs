module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.Frobenius
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.WithBotHomogenize

@[expose] public section

open Polynomial
open scoped BigOperators Kronecker
noncomputable section
namespace ArithmeticProofFramework
namespace BinaryForms
namespace KroneckerWordTheory
variable {A : Type} [CommRing A] {μ ι κ : Type}

def finInf (A : Type) [CommRing A] (e e' n : ℕ) : Matrix (Fin n) (Fin e × Fin e') A := fun r q =>
  if (r : ℕ) = q.1 + q.2 then 1 else 0

theorem finInfEqAdd {e e' n : ℕ} (t : Matrix μ (Fin n) A) (m : μ) (i : Fin e) (j : Fin e')
    (h : (i : ℕ) + j < n) : (t * finInf A e e' n) m (i, j) = t m ⟨i + j, h⟩ := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨i + j, h⟩ (fun r _ hr => ?_) (by simp)]
  · simp [finInf]
  · rw [finInf, ite_eq_right fun h' => hr (Fin.ext h'), mul_zero]

theorem finInfEqCoeff {e e' n : ℕ} (t : Matrix (Fin e) ι A) (t' : Matrix (Fin e') κ A) (r : Fin n) (i : ι)
    (j : κ) {f f' : A[X]} (hf : f.degree < e) (hf' : f'.degree < e') (ht : ∀ a, t a i = f.coeff a)
    (ht' : ∀ b, t' b j = f'.coeff b) : (finInf A e e' n * t ⊗ₖ t') r (i, j) = (f * f').coeff r := by
  conv_rhs => rw [← ValInjValAddNatTheory.coeffEqF_2 hf, ← ValInjValAddNatTheory.coeffEqF_2 hf', Finset.sum_mul_sum]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, finsetSum_coeff, Matrix.kroneckerMap_apply, ht, ht']
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [mul_mul_mul_comm, ← C_mul, ← pow_add, coeff_C_mul_X_pow, finInf]
  simp

theorem finInfIdentity_2 {q q' : A[X]} {d d' e e' : ℕ} (hq : q.natDegree + d < e) (hq' : q'.natDegree + d' < e')
    (n : ℕ) : finInf A e e' n * polyMulMatrix q (d + 1) e ⊗ₖ polyMulMatrix q' (d' + 1) e' =
      polyMulMatrix (q * q') (d + d' + 1) n * finInf A (d + 1) (d' + 1) (d + d' + 1) := by
  have deg {q : A[X]} {d e : ℕ} (hq : q.natDegree + d < e) (i : Fin (d + 1)) :
      degree (q * X ^ (i : ℕ)) < (e : WithBot ℕ) :=
    (ValInjValAddNatTheory.degreeLtAdd (q := q) le_rfl (ValInjValAddNatTheory.degreeLtE_3 i)).trans_le (Nat.cast_le.2 (by omega))
  ext r ⟨i, j⟩
  rw [finInfEqCoeff _ _ r i j (deg hq i) (deg hq' j) (fun _ => rfl) fun _ => rfl,
    finInfEqAdd _ _ i j (by omega), polyMulMatrix, mul_mul_mul_comm, pow_add]

theorem finInfEqMatrix (g : Matrix (Fin 2) (Fin 2) A) (d d' : ℕ) :
    finInf A (d + 1) (d' + 1) (d + d' + 1) * symPowMatrix g (d + 1) ⊗ₖ symPowMatrix g (d' + 1) =
      symPowMatrix g (d + d' + 1) * finInf A (d + 1) (d' + 1) (d + d' + 1) := by
  ext r ⟨i, j⟩
  rw [finInfEqCoeff _ _ r i j (ValInjValAddNatTheory.matrixMatrixLtE g i) (ValInjValAddNatTheory.matrixMatrixLtE g j) (fun _ => rfl) fun _ => rfl,
    finInfEqAdd _ _ i j (by omega), symPowMatrix, mul_mul_mul_comm, ← pow_add, ← pow_add,
    show d + 1 - 1 - i + (d' + 1 - 1 - j) = d + d' + 1 - 1 - (i + j) by omega]

theorem finInfEqSel (p : A × A) (d d' : ℕ) :
    monomialRow p (d + d' + 1) * finInf A (d + 1) (d' + 1) (d + d' + 1) =
      selImpl A (fun _ : Unit => ((), ())) * monomialRow p (d + 1) ⊗ₖ monomialRow p (d' + 1) := by
  ext u ⟨i, j⟩
  rw [finInfEqAdd _ _ i j (by omega), Matrix.mul_apply, Fintype.sum_subsingleton _ ((), ()),
    Matrix.kroneckerMap_apply, monomialRow, monomialRow, monomialRow, mul_mul_mul_comm, ← pow_add, ← pow_add,
    show d + 1 - 1 - i + (d' + 1 - 1 - j) = d + d' + 1 - 1 - (i + j) by omega]
  simp [selImpl]

end KroneckerWordTheory
end BinaryForms
end ArithmeticProofFramework
