import Lib.General.Algebra.FittingIdealOfModule
import New.Congruences.FirstOrder.RitterWeissMinus
import New.Congruences.BrumerStark.CharacterGroupRing
import Mathlib.RingTheory.TensorProduct.MonoidAlgebra
import Mathlib.RingTheory.TensorProduct.Quotient

/-!
# Extension of scalars to the minus group ring

The group ring quotient by 1+c commutes with coefficient change. Extending
an integral group-ring module to this ring gives the ordinary tensor product
of the coefficient ring with its integral minus quotient. This also applies
when division by two is unavailable.
-/

noncomputable section

namespace New.OddPart.RitterWeiss.Tate

open scoped MonoidAlgebra TensorProduct
open New.BrumerStark

variable {D : Type} [CommGroup D] (O : Type) [CommRing O] (c : D)

private abbrev normIdeal (K : Type) [CommRing K] (d : D) : Ideal K[D] :=
  Ideal.span {MonoidAlgebra.single d (1 : K) + 1}

/-- The integral group-ring scalars on the native minus coefficient ring. -/
abbrev minusScalarAlgebra : Algebra ℤ[D] (minusGroupRing O D c) :=
  ((Ideal.Quotient.mk (normIdeal O c)).comp (MonoidAlgebra.mapAlgHom D (Algebra.ofId ℤ O)).toRingHom).toAlgebra

local instance : Algebra ℤ[D] (minusGroupRing O D c) := minusScalarAlgebra O c

private abbrev integralMinus := minusGroupRing ℤ D c

private theorem normIdeal_map :
    normIdeal O c = ((normIdeal ℤ c).map
      (Algebra.TensorProduct.includeRight (R := ℤ) (A := O))).map
        (MonoidAlgebra.scalarTensorEquiv ℤ O (M := D) : _ →+* _) := by
  simp [normIdeal, Ideal.map_span, Algebra.TensorProduct.includeRight_apply,
    MonoidAlgebra.scalarTensorEquiv_tmul]

/-- Base change of the integral minus group ring to O, written with the
integral factor on the left so that its group-ring action is visible. -/
def minusCoefficientEquiv : integralMinus c ⊗[ℤ] O ≃+* minusGroupRing O D c :=
  (Algebra.TensorProduct.comm ℤ (integralMinus c) O).toRingEquiv.trans <|
    (Algebra.TensorProduct.tensorQuotientEquiv (R := ℤ) O ℤ[D] O (normIdeal ℤ c)).toRingEquiv.trans
      (Ideal.quotientEquiv _ _ (MonoidAlgebra.scalarTensorEquiv ℤ O).toRingEquiv (normIdeal_map O c))

theorem minusCoefficientEquiv_tmul (r : ℤ[D]) (o : O) :
    minusCoefficientEquiv O c (Ideal.Quotient.mk (normIdeal ℤ c) r ⊗ₜ[ℤ] o) =
      Ideal.Quotient.mk (normIdeal O c) (o • MonoidAlgebra.mapAlgHom D (Algebra.ofId ℤ O) r) := by
  change Ideal.Quotient.mk _ (MonoidAlgebra.scalarTensorEquiv ℤ O (o ⊗ₜ[ℤ] r)) = _
  rw [MonoidAlgebra.scalarTensorEquiv_tmul]

private def minusCoefficientLinear : (integralMinus c ⊗[ℤ] O) ≃ₗ[ℤ[D]] minusGroupRing O D c :=
  { (minusCoefficientEquiv O c).toAddEquiv with
    map_smul' := fun r x ↦ by
      change minusCoefficientEquiv O c (r • x) = r • minusCoefficientEquiv O c x
      induction x using TensorProduct.inductionOn with
      | add x y hx hy => simp only [smul_add, map_add, hx, hy]
      | tmul a o =>
        obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective a
        change minusCoefficientEquiv O c (Ideal.Quotient.mk _ (r * t) ⊗ₜ[ℤ] o) =
          Ideal.Quotient.mk _ (MonoidAlgebra.mapAlgHom D (Algebra.ofId ℤ O) r) *
            minusCoefficientEquiv O c (Ideal.Quotient.mk _ t ⊗ₜ[ℤ] o)
        rw [minusCoefficientEquiv_tmul, minusCoefficientEquiv_tmul, ← map_mul, map_mul, mul_smul_comm] }

variable (N : Type) [AddCommGroup N] [Module ℤ[D] N]

private theorem normImage_eq : ((normIdeal ℤ c • (⊤ : Submodule ℤ[D] N)).restrictScalars ℤ) = normImage c N := by
  ext x
  rw [Submodule.restrictScalars_mem, normIdeal, Submodule.ideal_span_singleton_smul]
  change (∃ y, y ∈ (⊤ : Submodule ℤ[D] N) ∧ (MonoidAlgebra.single c (1 : ℤ) + 1) • y = x) ↔
    ∃ y, y + MonoidAlgebra.single c (1 : ℤ) • y = x
  simp [add_smul, add_comm]

private def integralMinusModuleEquiv : (integralMinus c ⊗[ℤ[D]] N) ≃ₗ[ℤ] (N ⧸ normImage c N) :=
  ((TensorProduct.quotTensorEquivQuotSMul N (normIdeal ℤ c)).restrictScalars ℤ).trans <|
    (Submodule.Quotient.restrictScalarsEquiv ℤ _).symm.trans
      (Submodule.quotEquivOfEq _ _ (normImage_eq c N))

/-- The quotient in the native cone agrees with extension of scalars to the
minus group ring, including at the prime two. -/
def minusModuleCoefficientEquiv :
    (minusGroupRing O D c ⊗[ℤ[D]] N) ≃ₗ[ℤ] (O ⊗[ℤ] (N ⧸ normImage c N)) :=
  (((minusCoefficientLinear O c).symm.rTensor N).restrictScalars ℤ).trans <|
    ((TensorProduct.AlgebraTensorModule.rightComm ℤ[D] ℤ ℤ[D] (integralMinus c) O N).restrictScalars ℤ).trans <|
      (TensorProduct.comm ℤ _ O).trans ((integralMinusModuleEquiv c N).lTensor O)

/-- On a pure group-ring coefficient and an integral vector the equivalence
takes the coefficient to O and applies the integral group-ring element to
the vector. -/
theorem minusModuleCoefficientEquiv_tmul (o : O) (r : ℤ[D]) (n : N) :
    minusModuleCoefficientEquiv O c N
      (Ideal.Quotient.mk (normIdeal O c) (o • MonoidAlgebra.mapAlgHom D (Algebra.ofId ℤ O) r) ⊗ₜ[ℤ[D]] n) =
      o ⊗ₜ[ℤ] (Submodule.Quotient.mk (r • n) : N ⧸ normImage c N) := by
  have hr : (minusCoefficientLinear O c).symm (Ideal.Quotient.mk (normIdeal O c)
      (o • MonoidAlgebra.mapAlgHom D (Algebra.ofId ℤ O) r)) =
      Ideal.Quotient.mk (normIdeal ℤ c) r ⊗ₜ[ℤ] o := by
    apply (minusCoefficientLinear O c).injective
    rw [LinearEquiv.apply_symm_apply]
    exact (minusCoefficientEquiv_tmul O c r o).symm
  simp only [minusModuleCoefficientEquiv, LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply,
    LinearEquiv.rTensor_tmul, hr]
  change o ⊗ₜ[ℤ] (integralMinusModuleEquiv c N (Ideal.Quotient.mk (normIdeal ℤ c) r ⊗ₜ[ℤ[D]] n)) = _
  congr 1

theorem minusModuleCoefficientEquiv_one_tmul (n : N) :
    minusModuleCoefficientEquiv O c N (1 ⊗ₜ[ℤ[D]] n) = 1 ⊗ₜ[ℤ] Submodule.Quotient.mk n := by
  simpa using minusModuleCoefficientEquiv_tmul O c N 1 1 n

private theorem minusModuleCoefficientEquiv_symm_tmul (o : O) (n : N) :
    (minusModuleCoefficientEquiv O c N).symm (o ⊗ₜ[ℤ] Submodule.Quotient.mk n) =
      algebraMap O (minusGroupRing O D c) o ⊗ₜ[ℤ[D]] n := by
  apply (minusModuleCoefficientEquiv O c N).injective
  rw [LinearEquiv.apply_symm_apply]
  have he := minusModuleCoefficientEquiv_tmul O c N o 1 n
  change _ = minusModuleCoefficientEquiv O c N
    (Ideal.Quotient.mk (normIdeal O c) (algebraMap O O[D] o) ⊗ₜ[ℤ[D]] n)
  simpa [Algebra.smul_def, MonoidAlgebra.coe_algebraMap] using he.symm

/-- The same identification over the coefficient ring, for use with lengths
and linear character evaluations. -/
def minusModuleCoefficientLinear :
    (minusGroupRing O D c ⊗[ℤ[D]] N) ≃ₗ[O] (O ⊗[ℤ] (N ⧸ normImage c N)) := by
  let e := (minusModuleCoefficientEquiv O c N).symm
  refine LinearEquiv.symm ({ e.toAddEquiv with map_smul' := fun s x ↦ ?_ } :
    (O ⊗[ℤ] (N ⧸ normImage c N)) ≃ₗ[O] (minusGroupRing O D c ⊗[ℤ[D]] N))
  change e (s • x) = s • e x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  | tmul o q =>
    obtain ⟨n, rfl⟩ := (normImage c N).mkQ_surjective q
    simp only [TensorProduct.smul_tmul', smul_eq_mul, e, Submodule.mkQ_apply,
      minusModuleCoefficientEquiv_symm_tmul, map_mul, Algebra.smul_def]

/-- Fitting membership in the native coefficient ring kills the pure tensors
of the integral minus quotient required by the idèlic annihilation caller. -/
theorem minus_tmul_eq_zero_of_mem_fitt [Module.Finite (minusGroupRing O D c) (minusGroupRing O D c ⊗[ℤ[D]] N)]
    (θ : ℤ[D]) (hθ : algebraMap ℤ[D] (minusGroupRing O D c) θ ∈
      New.Selmer.fitt (minusGroupRing O D c) (minusGroupRing O D c ⊗[ℤ[D]] N)) (n : N) :
    (1 : O) ⊗ₜ[ℤ] (Submodule.Quotient.mk (θ • n) : N ⧸ normImage c N) = 0 := by
  rw [← minusModuleCoefficientEquiv_one_tmul]
  apply (map_eq_zero_iff _ (minusModuleCoefficientEquiv O c N).injective).2
  have hz := New.Selmer.smul_eq_zero_of_mem_fitt hθ ((1 : minusGroupRing O D c) ⊗ₜ[ℤ[D]] n)
  rw [← TensorProduct.smul_tmul, Algebra.smul_def θ, mul_one]
  simpa only [TensorProduct.smul_tmul', smul_eq_mul, mul_one] using hz

end New.OddPart.RitterWeiss.Tate
