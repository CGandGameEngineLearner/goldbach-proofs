import Conjectures.Goldbach.Ogp06SquareMobius.Dw.Relax

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Dw.Rows.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

/-! Polynomial operators on sequences, in the forward shift.
The operator Q is dual to ordinary differentiation. -/
noncomputable section
namespace OGP.Dw.Rows
open Polynomial Module Finset
variable {K M : Type} [Field K] [AddCommGroup M] [Module K M]

def lift (K M : Type) [Field K] [AddCommGroup M] [Module K M] :
    End K M →+* End K (ℕ → M) where
  toFun f := {
    toFun := fun x k => f (x k)
    map_add' := by intros; ext; simp
    map_smul' := by intros; ext; simp
  }
  map_zero' := by ext; rfl
  map_one' := by ext; rfl
  map_add' := by intros; ext; rfl
  map_mul' := by intros; ext; rfl

theorem lift_at (f : End K M) (x : ℕ → M) (k : ℕ) :
    lift K M f x k = f (x k) := rfl

def Y (K M : Type) [Field K] [AddCommGroup M] [Module K M] : End K (ℕ → M) where
  toFun x k := x (k+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def Q (K M : Type) [Field K] [AddCommGroup M] [Module K M] : End K (ℕ → M) where
  toFun x k := k • x (k-1)
  map_add' _ _ := by ext; simp [smul_add]
  map_smul' c x := by funext k; exact smul_comm k c (x (k-1))

theorem Q_at (x : ℕ → M) (k : ℕ) : Q K M x k = k • x (k-1) := rfl

theorem Y_pow (n : ℕ) (x : ℕ → M) (k : ℕ) : (Y K M ^ n) x k = x (k+n) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp]
    change (Y K M ^ n) x (k+1) = _
    rw [ih,show k+1+n=k+(n+1) by omega]

theorem lift_commute (f : End K M) : Commute (lift K M f) (Y K M) := by
  rfl

def op {R : Type} [CommRing R] (φ : R →+* End K M) : R[X] →+* End K (ℕ → M) :=
  eval₂RingHom' ((lift K M).comp φ) (Y K M) (fun a => lift_commute (φ a))

variable {R : Type} [CommRing R] (φ : R →+* End K M)
theorem op_C (a : R) : op φ (C a) = lift K M (φ a) := by
  rw [op,eval₂RingHom'_apply,eval₂_C,RingHom.comp_apply]

theorem op_X : op φ X = Y K M := by rw [op,eval₂RingHom'_apply,eval₂_X]

theorem op_term (a : R) (n : ℕ) (x : ℕ → M) (k : ℕ) :
    op φ (C a * X ^ n) x k = φ a (x (k+n)) := by
  rw [map_mul,op_C,map_pow,op_X,mul_apply_eq_comp,lift_at,Y_pow]

theorem op_at (P : R[X]) (x : ℕ → M) (k : ℕ) :
    op φ P x k = ∑ j ∈ range (P.natDegree+1), φ (P.coeff j) (x (k+j)) := by
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow,map_sum]
  simp only [LinearMap.sum_apply,Finset.sum_apply,op_term]

theorem op_at_monic {P : R[X]} (e : P.Monic) (x : ℕ → M) (k : ℕ) :
    op φ P x k = (∑ j ∈ range P.natDegree, φ (P.coeff j) (x (k+j))) + x (k+P.natDegree) := by
  rw [op_at,sum_range_succ,e.coeff_natDegree,map_one,one_apply_eq_self]

theorem commute_Q (P : R[X]) (x : ℕ → M) :
    op φ P (Q K M x) = Q K M (op φ P x) + op φ (derivative P) x := by
  induction P using Polynomial.induction_on' with
  | add P T a b =>
    rw [map_add,LinearMap.add_apply,a,b,LinearMap.add_apply,map_add,map_add,
      map_add,LinearMap.add_apply]
    abel
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,derivative_C_mul_X_pow]
    funext k
    rw [op_term,Pi.add_apply,Q_at,Q_at,op_term,op_term,map_mul,map_natCast,
      mul_apply_eq_comp,natCast_apply_eq_smul,map_nsmul,map_nsmul]
    cases k with
    | zero =>
      simp only [zero_smul,zero_add]
    | succ k =>
      cases n with
      | zero => simp
      | succ n =>
        rw [show k+1+(n+1)-1=k+1-1+(n+1) by omega,
          show k+1+(n+1-1)=k+1-1+(n+1) by omega,add_smul]

theorem syzygy {P A B : R[X]} {r : R} (e : A*P+B*derivative P=C r)
    {U V : ℕ → M} (b : op φ P V = op φ (derivative P) U) :
    op φ P (op φ A U + op φ B V) = lift K M (φ r) U ∧
    op φ (derivative P) (op φ A U + op φ B V) = lift K M (φ r) V := by
  have h := congrArg (op φ) e
  rw [map_add,map_mul,map_mul,op_C] at h
  have comm (L T : R[X]) (x : ℕ → M) :
      op φ L (op φ T x) = op φ T (op φ L x) := by
    rw [← mul_apply_eq_comp,← mul_apply_eq_comp,← map_mul,← map_mul,mul_comm L]
  constructor
  · rw [map_add,comm P,comm P,b,← h,LinearMap.add_apply,mul_apply_eq_comp,mul_apply_eq_comp]
  rw [map_add,comm (derivative P),comm (derivative P),← b,← h,
    LinearMap.add_apply,mul_apply_eq_comp,mul_apply_eq_comp]

theorem bezout_solve {P A B : R[X]} {r : R} (e : A*P+B*derivative P=C r)
    (J : End K M) (j : J * φ r = 1) (j' : φ r * J = 1)
    {U V : ℕ → M} (b : op φ P V = op φ (derivative P) U) :
    let Z := lift K M J (op φ A U + op φ B V)
    op φ P Z = U ∧ op φ (derivative P) Z = V := by
  let X₀ := op φ A U + op φ B V
  obtain ⟨a,c⟩ := syzygy φ e b
  have comm (T : R[X]) : Commute (op φ T) (lift K M (φ r)) := by
    rw [← op_C,Commute,SemiconjBy,← map_mul,← map_mul,mul_comm]
  have cancel : Function.Injective (lift K M (φ r)) := by
    have l : lift K M J * lift K M (φ r) = 1 := by rw [← map_mul,j,map_one]
    exact Function.LeftInverse.injective (g:=lift K M J)
      (fun x => by rw [← mul_apply_eq_comp,l,one_apply_eq_self])
  have solve (T : R[X]) (x : ℕ → M) (w : op φ T X₀ = lift K M (φ r) x) :
      op φ T (lift K M J X₀) = x := by
    apply cancel
    rw [← mul_apply_eq_comp,← (comm T).eq,mul_apply_eq_comp,← mul_apply_eq_comp (lift K M (φ r)),
      ← map_mul,j',map_one,one_apply_eq_self,w]
  exact ⟨solve P U a,solve _ V c⟩

end OGP.Dw.Rows
