import New.Congruences.FirstOrder.RitterWeissUpperCohomology
import New.Congruences.FirstOrder.RitterWeissLayerGroup
import New.Congruences.FirstOrder.RitterWeissMinusCoefficients
import New.Congruences.FirstOrder.RitterWeissLowerKernel
import Lib.General.Algebra.NakayamaTateProjective
import Lib.General.Algebra.ProjectiveFreeOfGenericRank
import Mathlib.GroupTheory.Sylow
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.TensorProduct.MonoidAlgebra
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Constructing the Ritter–Weiss upper basis from Sylow cohomology and Herbrand generic rank

This file unites:
* `RitterWeissUpperCohomology.lean` (`h1_h2_ker_localGlobalSquare_v`),
* `NakayamaTateProjective.lean` (`New.Selmer.projective_of_sylow_h1_h2`, arbitrary non-cyclic Sylows
  including `ℓ = 2`),
* `ProjectiveFreeOfGenericRank.lean` (`New.nonempty_basis_of_rankAtStalk_eq`),
* `RitterWeissLowerKernel.lean` (`lowerKernelBasis`, `fitt_nabla_baseChange_of_upperBasis`), and
* `RitterWeissLayerFitting.lean` (`localizedAnnihilation_of_layer_upperDet`),

constructing the actual upper-kernel basis
`V : Module.Basis {j : J // j ≠ j₀} A (A ⊗[ℤ[G]] ker (sq(q)).v)` over `O[G]` and over the dyadic
minus group ring `A = minusGroupRing ℤ_[2] G c` directly from:
1. integral `H¹ = H² = 0` at a Sylow `p`-subgroup `P : Sylow p G` (transferred to `O[G] ⊗[ℤ[G]] K`
   via flatness of `O` over `ℤ` on the bar cochain complex),
2. `Module.Free ℤ (ker d)` and `Module.Finite ℤ (ker d)` (Dirichlet `S`-unit theorem + torsion-free
   smoothing),
3. a `ℚ[G]`-linear equivalence `(ℚ[G] ⊗[ℤ[G]] ker d) ≃ₗ[ℚ[G]] (ℚ[G] ⊗[ℤ[G]] Nabla)` (Herbrand's
   `S`-unit theorem), via Maschke flatness of residue fields at minimal primes of `O[G]`.
-/

noncomputable section

namespace New.OddPart.RitterWeiss.Tate

open CategoryTheory LinearMap
open scoped MonoidAlgebra TensorProduct

/-! ### Canonical `ℤ[D]`-algebra structure on `O[D]` and scalar identification `O[D] ⊗[ℤ[D]] M ≃ₗ[O] O ⊗[ℤ] M` -/

section MonoidAlgebraBaseChange

/-- The canonical `ℤ[D]`-algebra structure on `O[D]` for a commutative group `D` and commutative
ring `O`. -/
abbrev intMonoidAlgebraAlgebra (O D : Type*) [CommRing O] [CommGroup D] :
    Algebra ℤ[D] O[D] :=
  (MonoidAlgebra.mapAlgHom D (Algebra.ofId ℤ O)).toRingHom.toAlgebra

lemma intMonoidAlgebraAlgebra_single (O D : Type*) [CommRing O] [CommGroup D] (g : D) (n : ℤ) :
    @algebraMap ℤ[D] O[D] _ _ (intMonoidAlgebraAlgebra O D) (MonoidAlgebra.single g n) =
      MonoidAlgebra.single g (n : O) := by
  change MonoidAlgebra.mapAlgHom D (Algebra.ofId ℤ O) (MonoidAlgebra.single g n) = _
  apply MonoidAlgebra.ext
  ext h
  rw [MonoidAlgebra.coeff_mapAlgHom]
  by_cases hgh : h = g
  · subst hgh; simp
  · simp [Finsupp.single_eq_of_ne hgh]

lemma intMonoidAlgebraAlgebra_isScalarTower (O D : Type*) [CommRing O] [CommGroup D] :
    letI : Algebra ℤ[D] O[D] := intMonoidAlgebraAlgebra O D
    IsScalarTower ℤ ℤ[D] O[D] :=
  letI : Algebra ℤ[D] O[D] := intMonoidAlgebraAlgebra O D
  IsScalarTower.of_algebraMap_eq fun n ↦ by
    change algebraMap ℤ O[D] n = MonoidAlgebra.mapAlgHom D (Algebra.ofId ℤ O) (algebraMap ℤ ℤ[D] n)
    rw [IsScalarTower.algebraMap_apply ℤ O O[D], New.Selmer.algebraMap_monoidAlgebra_eq_single,
      New.Selmer.algebraMap_monoidAlgebra_eq_single]
    exact (intMonoidAlgebraAlgebra_single O D 1 n).symm

/-- Multiplication by `[g]` as a `ℤ`-linear endomorphism of any `ℤ[D]`-module `M`. -/
def singleIntLinearMap {D M : Type*} [Group D] [AddCommGroup M] [Module ℤ[D] M] (g : D) :
    M →ₗ[ℤ] M where
  toFun m := MonoidAlgebra.single g (1 : ℤ) • m
  map_add' m₁ m₂ := smul_add _ _ _
  map_smul' n m := by
    simp only [RingHom.id_apply]
    rw [← algebraMap_smul ℤ[D] n m, ← algebraMap_smul ℤ[D] n (MonoidAlgebra.single g (1 : ℤ) • m),
      ← mul_smul, ← mul_smul]
    congr 1
    rw [New.Selmer.algebraMap_monoidAlgebra_eq_single, MonoidAlgebra.single_mul_single,
      MonoidAlgebra.single_mul_single, mul_one, one_mul, mul_one, one_mul]

/-- Canonical `O`-linear equivalence `O[D] ⊗[ℤ[D]] M ≃ₗ[O] O ⊗[ℤ] M`. -/
def monoidAlgebraBaseChangeEquiv (O D M : Type*) [CommRing O] [CommGroup D]
    [AddCommGroup M] [Module ℤ[D] M] :
    letI : Algebra ℤ[D] O[D] := intMonoidAlgebraAlgebra O D
    letI : IsScalarTower ℤ ℤ[D] O[D] := intMonoidAlgebraAlgebra_isScalarTower O D
    (O[D] ⊗[ℤ[D]] M) ≃ₗ[O] (O ⊗[ℤ] M) := by
  let _ : Algebra ℤ[D] O[D] := intMonoidAlgebraAlgebra O D
  let _ : IsScalarTower ℤ ℤ[D] O[D] := intMonoidAlgebraAlgebra_isScalarTower O D
  let actHom : D →* Module.End ℤ (O ⊗[ℤ] M) :=
    { toFun := fun g ↦ LinearMap.lTensor O (singleIntLinearMap g)
      map_one' := by
        apply TensorProduct.ext'
        intro c m
        simp only [LinearMap.lTensor_tmul, singleIntLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
        have h1 : MonoidAlgebra.single (1 : D) (1 : ℤ) = 1 := rfl
        rw [h1, one_smul]
        rfl
      map_mul' := fun g₁ g₂ ↦ by
        apply TensorProduct.ext'
        intro c m
        change (LinearMap.lTensor O (singleIntLinearMap (g₁ * g₂))) (c ⊗ₜ[ℤ] m) =
          (LinearMap.lTensor O (singleIntLinearMap g₁))
            ((LinearMap.lTensor O (singleIntLinearMap g₂)) (c ⊗ₜ[ℤ] m))
        simp only [LinearMap.lTensor_tmul, singleIntLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
        congr 1
        exact (New.Selmer.single_one_smul_single_one g₁ g₂ m).symm }
  let modHom : ℤ[D] →+* Module.End ℤ (O ⊗[ℤ] M) :=
    MonoidAlgebra.liftNCRingHom (algebraMap ℤ (Module.End ℤ (O ⊗[ℤ] M))) actHom fun n g ↦ by
      apply TensorProduct.ext'
      intro c m
      change n • ((LinearMap.lTensor O (singleIntLinearMap g)) (c ⊗ₜ[ℤ] m)) =
        (LinearMap.lTensor O (singleIntLinearMap g)) (n • (c ⊗ₜ[ℤ] m))
      rw [map_zsmul]
  let _ : Module ℤ[D] (O ⊗[ℤ] M) := Module.compHom (O ⊗[ℤ] M) modHom
  have hsmul_single (g : D) (n : ℤ) (c : O) (m : M) :
      MonoidAlgebra.single g n • (c ⊗ₜ[ℤ] m) = (n • c) ⊗ₜ[ℤ] (MonoidAlgebra.single g (1 : ℤ) • m) := by
    have hlift : modHom (MonoidAlgebra.single g n) =
        algebraMap ℤ (Module.End ℤ (O ⊗[ℤ] M)) n * actHom g :=
      MonoidAlgebra.liftNC_single _ _ _ _
    change modHom (MonoidAlgebra.single g n) (c ⊗ₜ[ℤ] m) = _
    rw [hlift]
    change n • ((LinearMap.lTensor O (singleIntLinearMap g)) (c ⊗ₜ[ℤ] m)) = _
    rw [LinearMap.lTensor_tmul, TensorProduct.smul_tmul']
    rfl
  let toBilin : O[D] →ₗ[ℤ[D]] M →ₗ[ℤ[D]] (O ⊗[ℤ] M) :=
    { toFun := fun r ↦
        { toFun := fun m ↦ Finsupp.sum r.coeff fun g c ↦ c ⊗ₜ[ℤ] (MonoidAlgebra.single g (1 : ℤ) • m)
          map_add' := fun m₁ m₂ ↦ by simp only [smul_add, TensorProduct.tmul_add, Finsupp.sum_add]
          map_smul' := fun s m ↦ by
            simp only [RingHom.id_apply]
            induction s using MonoidAlgebra.induction_linear with
            | zero => simp
            | add a b ha hb =>
              rw [add_smul, add_smul, ← ha, ← hb]
              simp only [smul_add, TensorProduct.tmul_add, Finsupp.sum_add]
            | single h n =>
              induction r using MonoidAlgebra.induction_linear with
              | zero => simp
              | add r₁ r₂ hr₁ hr₂ =>
                have hadd (y : M) :
                    Finsupp.sum (r₁ + r₂).coeff (fun g c ↦ c ⊗ₜ[ℤ] (MonoidAlgebra.single g (1 : ℤ) • y)) =
                    Finsupp.sum r₁.coeff (fun g c ↦ c ⊗ₜ[ℤ] (MonoidAlgebra.single g (1 : ℤ) • y)) +
                    Finsupp.sum r₂.coeff (fun g c ↦ c ⊗ₜ[ℤ] (MonoidAlgebra.single g (1 : ℤ) • y)) :=
                  Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [TensorProduct.add_tmul])
                rw [hadd, hadd, smul_add, hr₁, hr₂]
              | single g c =>
                rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp),
                  Finsupp.sum_single_index (by simp), hsmul_single]
                have h1 : MonoidAlgebra.single h n • m = n • (MonoidAlgebra.single h (1 : ℤ) • m) := by
                  rw [← smul_assoc, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
                rw [h1, smul_comm, ← TensorProduct.smul_tmul,
                  New.Selmer.single_one_smul_single_one, New.Selmer.single_one_smul_single_one,
                  mul_comm h g] }
      map_add' := fun r₁ r₂ ↦ LinearMap.ext fun m ↦ by
        change Finsupp.sum (r₁ + r₂).coeff (fun g c ↦ c ⊗ₜ[ℤ] (MonoidAlgebra.single g (1 : ℤ) • m)) =
          Finsupp.sum r₁.coeff (fun g c ↦ c ⊗ₜ[ℤ] (MonoidAlgebra.single g (1 : ℤ) • m)) +
          Finsupp.sum r₂.coeff (fun g c ↦ c ⊗ₜ[ℤ] (MonoidAlgebra.single g (1 : ℤ) • m))
        exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [TensorProduct.add_tmul])
      map_smul' := fun s r ↦ LinearMap.ext fun m ↦ by
        simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply]
        induction s using MonoidAlgebra.induction_linear with
        | zero => simp
        | add a b ha hb =>
          rw [add_smul, add_smul]
          have hadd (u v : O[D]) :
              Finsupp.sum (u + v).coeff (fun g c ↦ c ⊗ₜ[ℤ] (MonoidAlgebra.single g (1 : ℤ) • m)) =
              Finsupp.sum u.coeff (fun g c ↦ c ⊗ₜ[ℤ] (MonoidAlgebra.single g (1 : ℤ) • m)) +
              Finsupp.sum v.coeff (fun g c ↦ c ⊗ₜ[ℤ] (MonoidAlgebra.single g (1 : ℤ) • m)) :=
            Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [TensorProduct.add_tmul])
          rw [hadd, ha, hb]
        | single h n =>
          induction r using MonoidAlgebra.induction_linear with
          | zero => simp
          | add r₁ r₂ hr₁ hr₂ =>
            rw [smul_add]
            have hadd (u v : O[D]) :
                Finsupp.sum (u + v).coeff (fun g c ↦ c ⊗ₜ[ℤ] (MonoidAlgebra.single g (1 : ℤ) • m)) =
                Finsupp.sum u.coeff (fun g c ↦ c ⊗ₜ[ℤ] (MonoidAlgebra.single g (1 : ℤ) • m)) +
                Finsupp.sum v.coeff (fun g c ↦ c ⊗ₜ[ℤ] (MonoidAlgebra.single g (1 : ℤ) • m)) :=
              Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [TensorProduct.add_tmul])
            rw [hadd, hadd, smul_add, hr₁, hr₂]
          | single g c =>
            have hmul : MonoidAlgebra.single h n • MonoidAlgebra.single g c =
                MonoidAlgebra.single (h * g) (n • c) := by
              rw [Algebra.smul_def, intMonoidAlgebraAlgebra_single, MonoidAlgebra.single_mul_single,
                zsmul_eq_mul]
            rw [hmul, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single,
              Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
              hsmul_single, New.Selmer.single_one_smul_single_one] }
  let toF_int : (O[D] ⊗[ℤ[D]] M) →ₗ[ℤ] (O ⊗[ℤ] M) := (TensorProduct.lift toBilin).restrictScalars ℤ
  let invF_int : (O ⊗[ℤ] M) →ₗ[ℤ] (O[D] ⊗[ℤ[D]] M) :=
    TensorProduct.lift
      { toFun := fun c ↦
          { toFun := fun m ↦ algebraMap O O[D] c ⊗ₜ[ℤ[D]] m
            map_add' := fun m₁ m₂ ↦ TensorProduct.tmul_add _ _ _
            map_smul' := fun n m ↦ by
              simp only [RingHom.id_apply, ← TensorProduct.tmul_smul] }
        map_add' := fun c₁ c₂ ↦ LinearMap.ext fun m ↦ by simp [map_add, TensorProduct.add_tmul]
        map_smul' := fun n c ↦ LinearMap.ext fun m ↦ by
          simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
            map_zsmul, TensorProduct.smul_tmul'] }
  have hto_tmul (r : O[D]) (m : M) :
      toF_int (r ⊗ₜ[ℤ[D]] m) = Finsupp.sum r.coeff fun g c ↦ c ⊗ₜ[ℤ] (MonoidAlgebra.single g (1 : ℤ) • m) := by
    simp [toF_int, toBilin]
  have hinv_tmul (c : O) (m : M) :
      invF_int (c ⊗ₜ[ℤ] m) = algebraMap O O[D] c ⊗ₜ[ℤ[D]] m :=
    TensorProduct.lift.tmul _ _
  exact
    { toFun := toF_int
      invFun := invF_int
      left_inv := fun x ↦ by
        induction x using TensorProduct.inductionOn with
        | add a b ha hb => simp [map_add, ha, hb]
        | tmul r m =>
          induction r using MonoidAlgebra.induction_linear with
          | zero => simp
          | add r₁ r₂ hr₁ hr₂ => simp [TensorProduct.add_tmul, map_add, hr₁, hr₂]
          | single g c =>
            rw [hto_tmul, MonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp),
              hinv_tmul, ← TensorProduct.smul_tmul, Algebra.smul_def,
              New.Selmer.algebraMap_monoidAlgebra_eq_single, intMonoidAlgebraAlgebra_single,
              MonoidAlgebra.single_mul_single, mul_one, Int.cast_one, one_mul]
      right_inv := fun y ↦ by
        induction y using TensorProduct.inductionOn with
        | add a b ha hb => simp [map_add, ha, hb]
        | tmul c m =>
          rw [hinv_tmul, New.Selmer.algebraMap_monoidAlgebra_eq_single, hto_tmul,
            MonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
          have h1 : MonoidAlgebra.single (1 : D) (1 : ℤ) = 1 := rfl
          rw [h1, one_smul]
      map_add' := toF_int.map_add
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply]
        induction x using TensorProduct.inductionOn with
        | add a b ha hb => simp [smul_add, map_add, ha, hb]
        | tmul r m =>
          induction r using MonoidAlgebra.induction_linear with
          | zero => simp
          | add r₁ r₂ hr₁ hr₂ => simp [TensorProduct.add_tmul, smul_add, map_add, hr₁, hr₂]
          | single g a =>
            change toF_int ((c • MonoidAlgebra.single g a) ⊗ₜ[ℤ[D]] m) =
              c • toF_int (MonoidAlgebra.single g a ⊗ₜ[ℤ[D]] m)
            rw [MonoidAlgebra.smul_single, smul_eq_mul, hto_tmul, hto_tmul,
              MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single,
              Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
              TensorProduct.smul_tmul', smul_eq_mul] }

lemma monoidAlgebraBaseChangeEquiv_symm_tmul (O D M : Type*) [CommRing O] [CommGroup D]
    [AddCommGroup M] [Module ℤ[D] M] (c : O) (m : M) :
    letI : Algebra ℤ[D] O[D] := intMonoidAlgebraAlgebra O D
    letI : IsScalarTower ℤ ℤ[D] O[D] := intMonoidAlgebraAlgebra_isScalarTower O D
    (monoidAlgebraBaseChangeEquiv O D M).symm (c ⊗ₜ[ℤ] m) =
      (algebraMap O O[D] c) ⊗ₜ[ℤ[D]] m := by
  let _ : Algebra ℤ[D] O[D] := intMonoidAlgebraAlgebra O D
  let _ : IsScalarTower ℤ ℤ[D] O[D] := intMonoidAlgebraAlgebra_isScalarTower O D
  dsimp only [monoidAlgebraBaseChangeEquiv, LinearEquiv.symm_mk, LinearEquiv.coe_mk]
  exact TensorProduct.lift.tmul c m

lemma monoidAlgebraBaseChangeEquiv_tmul_single (O D M : Type*) [CommRing O] [CommGroup D]
    [AddCommGroup M] [Module ℤ[D] M] (g : D) (c : O) (m : M) :
    letI : Algebra ℤ[D] O[D] := intMonoidAlgebraAlgebra O D
    letI : IsScalarTower ℤ ℤ[D] O[D] := intMonoidAlgebraAlgebra_isScalarTower O D
    monoidAlgebraBaseChangeEquiv O D M (MonoidAlgebra.single g c ⊗ₜ[ℤ[D]] m) =
      c ⊗ₜ[ℤ] (MonoidAlgebra.single g (1 : ℤ) • m) := by
  let _ : Algebra ℤ[D] O[D] := intMonoidAlgebraAlgebra O D
  let _ : IsScalarTower ℤ ℤ[D] O[D] := intMonoidAlgebraAlgebra_isScalarTower O D
  simp [monoidAlgebraBaseChangeEquiv, Finsupp.sum_single_index]

lemma monoidAlgebraBaseChangeEquiv_single_smul (O D M : Type*) [CommRing O] [CommGroup D]
    [AddCommGroup M] [Module ℤ[D] M] (g : D) (x : letI := intMonoidAlgebraAlgebra O D; O[D] ⊗[ℤ[D]] M) :
    letI : Algebra ℤ[D] O[D] := intMonoidAlgebraAlgebra O D
    letI : IsScalarTower ℤ ℤ[D] O[D] := intMonoidAlgebraAlgebra_isScalarTower O D
    monoidAlgebraBaseChangeEquiv O D M (MonoidAlgebra.single g (1 : O) • x) =
      (LinearMap.lTensor O (singleIntLinearMap g))
        (monoidAlgebraBaseChangeEquiv O D M x) := by
  let _ : Algebra ℤ[D] O[D] := intMonoidAlgebraAlgebra O D
  let _ : IsScalarTower ℤ ℤ[D] O[D] := intMonoidAlgebraAlgebra_isScalarTower O D
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp [smul_add, map_add, hx, hy]
  | tmul r m =>
    induction r using MonoidAlgebra.induction_linear with
    | zero => simp
    | add r₁ r₂ hr₁ hr₂ => simp [TensorProduct.add_tmul, smul_add, map_add, hr₁, hr₂]
    | single h c =>
      rw [TensorProduct.smul_tmul', smul_eq_mul, MonoidAlgebra.single_mul_single, one_mul,
        monoidAlgebraBaseChangeEquiv_tmul_single, monoidAlgebraBaseChangeEquiv_tmul_single,
        LinearMap.lTensor_tmul]
      congr 1
      exact (New.Selmer.single_one_smul_single_one g h m).symm

end MonoidAlgebraBaseChange

/-! ### Flat base-change transfer of `H¹ = 0` and `H² = 0` (`ℤ → O`) via the bar complex -/

section FlatCohomologyBaseChange

variable {R P M : Type*} [CommRing R] [Group P] [AddCommGroup M] [Module (MonoidAlgebra R P) M]

/-- Degree-0 bar differential `d⁰ : M → (P → M)`, `(d⁰ m) g = [g] • m - m`. -/
def barDiff0 (R P M : Type*) [CommRing R] [Group P] [AddCommGroup M] [Module (MonoidAlgebra R P) M]
    [Module R M] [IsScalarTower R (MonoidAlgebra R P) M] :
    M →ₗ[R] (P → M) where
  toFun m g := MonoidAlgebra.single g (1 : R) • m - m
  map_add' m₁ m₂ := funext fun g ↦ by simp [smul_add]; abel
  map_smul' r m := funext fun g ↦ by
    simp only [RingHom.id_apply, Pi.smul_apply, smul_sub]
    congr 1
    rw [← algebraMap_smul (MonoidAlgebra R P) r m,
      ← algebraMap_smul (MonoidAlgebra R P) r (MonoidAlgebra.single g (1 : R) • m),
      ← mul_smul, ← mul_smul]
    congr 1
    rw [New.Selmer.algebraMap_monoidAlgebra_eq_single, MonoidAlgebra.single_mul_single,
      MonoidAlgebra.single_mul_single, mul_one, one_mul, mul_one, one_mul]

/-- Degree-1 bar differential `d¹ : (P → M) → (P × P → M)`, `(d¹ z)(g, h) = [g] • z h - z(g*h) + z g`. -/
def barDiff1 (R P M : Type*) [CommRing R] [Group P] [AddCommGroup M] [Module (MonoidAlgebra R P) M]
    [Module R M] [IsScalarTower R (MonoidAlgebra R P) M] :
    (P → M) →ₗ[R] (P × P → M) where
  toFun z p := MonoidAlgebra.single p.1 (1 : R) • z p.2 - z (p.1 * p.2) + z p.1
  map_add' z₁ z₂ := funext fun ⟨g, h⟩ ↦ by simp [smul_add]; abel
  map_smul' r z := funext fun ⟨g, h⟩ ↦ by
    simp only [RingHom.id_apply, Pi.smul_apply, smul_add, smul_sub]
    congr 2
    rw [← algebraMap_smul (MonoidAlgebra R P) r (z h),
      ← algebraMap_smul (MonoidAlgebra R P) r (MonoidAlgebra.single g (1 : R) • z h),
      ← mul_smul, ← mul_smul]
    congr 1
    rw [New.Selmer.algebraMap_monoidAlgebra_eq_single, MonoidAlgebra.single_mul_single,
      MonoidAlgebra.single_mul_single, mul_one, one_mul, mul_one, one_mul]

/-- Degree-2 bar differential `d² : (P × P → M) → (P × P × P → M)`. -/
def barDiff2 (R P M : Type*) [CommRing R] [Group P] [AddCommGroup M] [Module (MonoidAlgebra R P) M]
    [Module R M] [IsScalarTower R (MonoidAlgebra R P) M] :
    (P × P → M) →ₗ[R] (P × P × P → M) where
  toFun F p :=
    MonoidAlgebra.single p.1 (1 : R) • F (p.2.1, p.2.2) - F (p.1 * p.2.1, p.2.2) +
      F (p.1, p.2.1 * p.2.2) - F (p.1, p.2.1)
  map_add' F₁ F₂ := funext fun ⟨g, h, k⟩ ↦ by simp [smul_add]; abel
  map_smul' r F := funext fun ⟨g, h, k⟩ ↦ by
    simp only [RingHom.id_apply, Pi.smul_apply, smul_add, smul_sub]
    congr 3
    rw [← algebraMap_smul (MonoidAlgebra R P) r (F (h, k)),
      ← algebraMap_smul (MonoidAlgebra R P) r (MonoidAlgebra.single g (1 : R) • F (h, k)),
      ← mul_smul, ← mul_smul]
    congr 1
    rw [New.Selmer.algebraMap_monoidAlgebra_eq_single, MonoidAlgebra.single_mul_single,
      MonoidAlgebra.single_mul_single, mul_one, one_mul, mul_one, one_mul]

lemma h1Vanishes_iff_exact_barDiff01 [Module R M] [IsScalarTower R (MonoidAlgebra R P) M] :
    New.Selmer.H1Vanishes R P M ↔ Function.Exact (barDiff0 R P M) (barDiff1 R P M) := by
  constructor
  · intro h1 z
    constructor
    · intro hz
      obtain ⟨m, hm⟩ := h1 z fun g h ↦ by
        have hgh := congrFun hz (g, h)
        change MonoidAlgebra.single g (1 : R) • z h - z (g * h) + z g = 0 at hgh
        calc z (g * h) = (z g + MonoidAlgebra.single g (1 : R) • z h) -
              (MonoidAlgebra.single g (1 : R) • z h - z (g * h) + z g) := by abel
          _ = z g + MonoidAlgebra.single g (1 : R) • z h := by rw [hgh, sub_zero]
      exact ⟨m, funext fun g ↦ (hm g).symm⟩
    · rintro ⟨m, rfl⟩
      funext ⟨g, h⟩
      change MonoidAlgebra.single g (1 : R) • (MonoidAlgebra.single h (1 : R) • m - m) -
        (MonoidAlgebra.single (g * h) (1 : R) • m - m) +
        (MonoidAlgebra.single g (1 : R) • m - m) = 0
      rw [smul_sub, New.Selmer.single_one_smul_single_one]
      abel
  · intro hex z hz
    have hker : barDiff1 R P M z = 0 := funext fun ⟨g, h⟩ ↦ by
      change MonoidAlgebra.single g (1 : R) • z h - z (g * h) + z g = 0
      rw [hz g h]
      abel
    obtain ⟨m, hm⟩ := (hex z).1 hker
    exact ⟨m, fun g ↦ (congrFun hm g).symm⟩

lemma h2Vanishes_iff_exact_barDiff12 [Module R M] [IsScalarTower R (MonoidAlgebra R P) M] :
    New.Selmer.H2Vanishes R P M ↔ Function.Exact (barDiff1 R P M) (barDiff2 R P M) := by
  constructor
  · intro h2 F
    constructor
    · intro hF
      obtain ⟨c, hc⟩ := h2 F fun g h k ↦ congrFun hF (g, h, k)
      exact ⟨c, funext fun ⟨g, h⟩ ↦ (hc g h).symm⟩
    · rintro ⟨c, rfl⟩
      funext ⟨g, h, k⟩
      change MonoidAlgebra.single g (1 : R) •
          (MonoidAlgebra.single h (1 : R) • c k - c (h * k) + c h) -
        (MonoidAlgebra.single (g * h) (1 : R) • c k - c (g * h * k) + c (g * h)) +
        (MonoidAlgebra.single g (1 : R) • c (h * k) - c (g * (h * k)) + c g) -
        (MonoidAlgebra.single g (1 : R) • c h - c (g * h) + c g) = 0
      rw [smul_add, smul_sub, New.Selmer.single_one_smul_single_one, mul_assoc]
      abel
  · intro hex F hF
    have hker : barDiff2 R P M F = 0 := funext fun ⟨g, h, k⟩ ↦ hF g h k
    obtain ⟨c, hc⟩ := (hex F).1 hker
    exact ⟨c, fun g h ↦ (congrFun hc (g, h)).symm⟩

/-- Canonical `ℤ`-linear equivalence `O ⊗[ℤ] (ι → M) ≃ₗ[ℤ] (ι → O ⊗[ℤ] M)` for finite `ι`. -/
def tensorPiEquiv (O M ι : Type*) [CommRing O] [AddCommGroup M] [Fintype ι] :
    (O ⊗[ℤ] (ι → M)) ≃ₗ[ℤ] (ι → O ⊗[ℤ] M) := by
  classical
  let toF (x : O ⊗[ℤ] (ι → M)) (i : ι) : O ⊗[ℤ] M :=
    (LinearMap.lTensor O (LinearMap.proj (R := ℤ) (φ := fun _ : ι ↦ M) i)) x
  let invF (g : ι → O ⊗[ℤ] M) : O ⊗[ℤ] (ι → M) :=
    ∑ i : ι, (LinearMap.lTensor O (LinearMap.single ℤ (fun _ : ι ↦ M) i)) (g i)
  exact
    { toFun := toF
      invFun := invF
      left_inv := fun x ↦ by
        induction x using TensorProduct.inductionOn with
        | add a b ha hb =>
          have hto (i : ι) : toF (a + b) i = toF a i + toF b i := map_add _ _ _
          simp only [invF, hto, map_add, Finset.sum_add_distrib] at ha hb ⊢
          rw [ha, hb]
        | tmul c f =>
          dsimp only [invF, toF]
          simp only [LinearMap.lTensor_tmul, LinearMap.proj_apply]
          rw [← TensorProduct.tmul_sum]
          congr 1
          funext i
          simp only [Finset.sum_apply, LinearMap.single_apply]
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [Pi.single_eq_of_ne (Ne.symm hji)]
          · intro hmem; exact absurd (Finset.mem_univ i) hmem
      right_inv := fun g ↦ funext fun j ↦ by
        dsimp only [invF, toF]
        rw [map_sum, Finset.sum_eq_single j]
        · induction g j using TensorProduct.inductionOn with
          | add a b ha hb => simp [map_add, ha, hb]
          | tmul c m => simp [LinearMap.lTensor_tmul]
        · intro i _ hij
          induction g i using TensorProduct.inductionOn with
          | add a b ha hb => simp [map_add, ha, hb]
          | tmul c m => simp [LinearMap.lTensor_tmul, Pi.single_eq_of_ne (Ne.symm hij)]
        · intro hmem; exact absurd (Finset.mem_univ j) hmem
      map_add' := fun x y ↦ funext fun i ↦ map_add _ x y
      map_smul' := fun n x ↦ funext fun i ↦ map_zsmul _ n x }

lemma tensorPiEquiv_tmul (O M ι : Type*) [CommRing O] [AddCommGroup M] [Fintype ι]
    (c : O) (f : ι → M) (i : ι) :
    tensorPiEquiv O M ι (c ⊗ₜ[ℤ] f) i = c ⊗ₜ[ℤ] f i := rfl

/-- **Flat base-change transfer of `H¹ = 0` (`ℤ → O`):**
if `O` is flat over `ℤ` (for instance `O = ℤ_[ℓ]` for any prime `ℓ`), `D` is a finite abelian
group, `P ≤ D`, and `H¹(P, M) = 0` over `ℤ`, then `H¹(P, O[D] ⊗[ℤ[D]] M) = 0` over `O`. -/
theorem h1Vanishes_monoidAlgebra_baseChange {O D M : Type*} [CommRing O] [Module.Flat ℤ O]
    [CommGroup D] [Fintype D] (P : Subgroup D) [Fintype P]
    [AddCommGroup M] [Module ℤ[D] M]
    (h1 : @New.Selmer.H1Vanishes ℤ P _ _ M _ (restrictSubgroupModule P M)) :
    letI : Algebra ℤ[D] O[D] := intMonoidAlgebraAlgebra O D
    @New.Selmer.H1Vanishes O P _ _ (O[D] ⊗[ℤ[D]] M) _
      (Module.compHom (O[D] ⊗[ℤ[D]] M) (MonoidAlgebra.mapDomainRingHom O P.subtype)) := by
  let _ : Algebra ℤ[D] O[D] := intMonoidAlgebraAlgebra O D
  let _ : IsScalarTower ℤ ℤ[D] O[D] := intMonoidAlgebraAlgebra_isScalarTower O D
  let _ : Module ℤ[P] M := restrictSubgroupModule P M
  let _ : Module O[P] (O[D] ⊗[ℤ[D]] M) :=
    Module.compHom (O[D] ⊗[ℤ[D]] M) (MonoidAlgebra.mapDomainRingHom O P.subtype)
  have _ : IsScalarTower O O[P] (O[D] ⊗[ℤ[D]] M) :=
    ⟨fun c r x ↦ by
      change (MonoidAlgebra.mapDomainRingHom O P.subtype (c • r)) • x =
        c • ((MonoidAlgebra.mapDomainRingHom O P.subtype r) • x)
      rw [Algebra.smul_def, map_mul, mul_smul]
      have hmap : MonoidAlgebra.mapDomainRingHom O P.subtype (algebraMap O O[P] c) =
          algebraMap O O[D] c := by
        rw [New.Selmer.algebraMap_monoidAlgebra_eq_single, New.Selmer.algebraMap_monoidAlgebra_eq_single]
        simp [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]
      rw [hmap, algebraMap_smul]⟩
  rw [h1Vanishes_iff_exact_barDiff01] at h1 ⊢
  have hex_tensor : Function.Exact ((barDiff0 ℤ P M).lTensor O) ((barDiff1 ℤ P M).lTensor O) :=
    Module.Flat.lTensor_exact O h1
  let eM : (O[D] ⊗[ℤ[D]] M) ≃ₗ[ℤ] (O ⊗[ℤ] M) := (monoidAlgebraBaseChangeEquiv O D M).restrictScalars ℤ
  let e1 : (O ⊗[ℤ] (P → M)) ≃ₗ[ℤ] (P → O[D] ⊗[ℤ[D]] M) :=
    (tensorPiEquiv O M P).trans (LinearEquiv.piCongrRight fun _ ↦ eM.symm)
  let e2 : (O ⊗[ℤ] (P × P → M)) ≃ₗ[ℤ] (P × P → O[D] ⊗[ℤ[D]] M) :=
    (tensorPiEquiv O M (P × P)).trans (LinearEquiv.piCongrRight fun _ ↦ eM.symm)
  have hsingle_eM (g : P) (x : O[D] ⊗[ℤ[D]] M) :
      eM (@HSMul.hSMul O[P] (O[D] ⊗[ℤ[D]] M) (O[D] ⊗[ℤ[D]] M)
        (@instHSMul _ _ (Module.compHom (O[D] ⊗[ℤ[D]] M) (MonoidAlgebra.mapDomainRingHom O P.subtype)).toSMul)
        (MonoidAlgebra.single g (1 : O)) x) =
      (LinearMap.lTensor O (singleIntLinearMap (g : D))) (eM x) := by
    have hsm : @HSMul.hSMul O[P] (O[D] ⊗[ℤ[D]] M) (O[D] ⊗[ℤ[D]] M)
        (@instHSMul _ _ (Module.compHom (O[D] ⊗[ℤ[D]] M) (MonoidAlgebra.mapDomainRingHom O P.subtype)).toSMul)
        (MonoidAlgebra.single g (1 : O)) x = MonoidAlgebra.single (g : D) (1 : O) • x := by
      change (MonoidAlgebra.mapDomainRingHom O P.subtype (MonoidAlgebra.single g (1 : O))) • x = _
      simp [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]
    rw [hsm]
    exact monoidAlgebraBaseChangeEquiv_single_smul O D M (g : D) x
  have hsq0 (t : O ⊗[ℤ] M) :
      e1 (((barDiff0 ℤ P M).lTensor O) t) = barDiff0 O P (O[D] ⊗[ℤ[D]] M) (eM.symm t) := by
    induction t using TensorProduct.inductionOn with
    | add a b ha hb => simp [map_add, ha, hb]
    | tmul c m =>
      funext g
      apply eM.injective
      simp only [LinearMap.lTensor_tmul, e1, LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply,
        tensorPiEquiv_tmul, barDiff0, LinearMap.coe_mk, AddHom.coe_mk]
      rw [LinearEquiv.apply_symm_apply, map_sub, hsingle_eM, LinearEquiv.apply_symm_apply,
        LinearMap.lTensor_tmul, restrictSubgroup_single_smul, TensorProduct.tmul_sub]
      rfl
  have hsq1 (t : O ⊗[ℤ] (P → M)) :
      e2 (((barDiff1 ℤ P M).lTensor O) t) = barDiff1 O P (O[D] ⊗[ℤ[D]] M) (e1 t) := by
    induction t using TensorProduct.inductionOn with
    | add a b ha hb => simp [map_add, ha, hb]
    | tmul c z =>
      funext ⟨g, h⟩
      apply eM.injective
      simp only [LinearMap.lTensor_tmul, e1, e2, LinearEquiv.trans_apply,
        LinearEquiv.piCongrRight_apply, tensorPiEquiv_tmul, barDiff1, LinearMap.coe_mk,
        AddHom.coe_mk]
      rw [LinearEquiv.apply_symm_apply, map_add, map_sub, hsingle_eM, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, LinearMap.lTensor_tmul,
        restrictSubgroup_single_smul, TensorProduct.tmul_add, TensorProduct.tmul_sub]
      rfl
  intro z
  constructor
  · intro hz
    have h0 : ((barDiff1 ℤ P M).lTensor O) (e1.symm z) = 0 := by
      apply e2.injective
      rw [map_zero, hsq1, LinearEquiv.apply_symm_apply, hz]
    obtain ⟨t, ht⟩ := (hex_tensor (e1.symm z)).1 h0
    refine ⟨eM.symm t, ?_⟩
    rw [← hsq0 t, ht, LinearEquiv.apply_symm_apply]
  · rintro ⟨x, rfl⟩
    have hx : x = eM.symm (eM x) := (eM.symm_apply_apply x).symm
    rw [hx, ← hsq0, ← hsq1, (hex_tensor _).2 ⟨eM x, rfl⟩, map_zero]

/-- **Flat base-change transfer of `H² = 0` (`ℤ → O`):**
if `O` is flat over `ℤ`, `D` is a finite abelian group, `P ≤ D`, and `H²(P, M) = 0` over `ℤ`,
then `H²(P, O[D] ⊗[ℤ[D]] M) = 0` over `O`. -/
theorem h2Vanishes_monoidAlgebra_baseChange {O D M : Type*} [CommRing O] [Module.Flat ℤ O]
    [CommGroup D] [Fintype D] (P : Subgroup D) [Fintype P]
    [AddCommGroup M] [Module ℤ[D] M]
    (h2 : @New.Selmer.H2Vanishes ℤ P _ _ M _ (restrictSubgroupModule P M)) :
    letI : Algebra ℤ[D] O[D] := intMonoidAlgebraAlgebra O D
    @New.Selmer.H2Vanishes O P _ _ (O[D] ⊗[ℤ[D]] M) _
      (Module.compHom (O[D] ⊗[ℤ[D]] M) (MonoidAlgebra.mapDomainRingHom O P.subtype)) := by
  let _ : Algebra ℤ[D] O[D] := intMonoidAlgebraAlgebra O D
  let _ : IsScalarTower ℤ ℤ[D] O[D] := intMonoidAlgebraAlgebra_isScalarTower O D
  let _ : Module ℤ[P] M := restrictSubgroupModule P M
  let _ : Module O[P] (O[D] ⊗[ℤ[D]] M) :=
    Module.compHom (O[D] ⊗[ℤ[D]] M) (MonoidAlgebra.mapDomainRingHom O P.subtype)
  have _ : IsScalarTower O O[P] (O[D] ⊗[ℤ[D]] M) :=
    ⟨fun c r x ↦ by
      change (MonoidAlgebra.mapDomainRingHom O P.subtype (c • r)) • x =
        c • ((MonoidAlgebra.mapDomainRingHom O P.subtype r) • x)
      rw [Algebra.smul_def, map_mul, mul_smul]
      have hmap : MonoidAlgebra.mapDomainRingHom O P.subtype (algebraMap O O[P] c) =
          algebraMap O O[D] c := by
        rw [New.Selmer.algebraMap_monoidAlgebra_eq_single, New.Selmer.algebraMap_monoidAlgebra_eq_single]
        simp [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]
      rw [hmap, algebraMap_smul]⟩
  rw [h2Vanishes_iff_exact_barDiff12] at h2 ⊢
  have hex_tensor : Function.Exact ((barDiff1 ℤ P M).lTensor O) ((barDiff2 ℤ P M).lTensor O) :=
    Module.Flat.lTensor_exact O h2
  let eM : (O[D] ⊗[ℤ[D]] M) ≃ₗ[ℤ] (O ⊗[ℤ] M) := (monoidAlgebraBaseChangeEquiv O D M).restrictScalars ℤ
  let e1 : (O ⊗[ℤ] (P → M)) ≃ₗ[ℤ] (P → O[D] ⊗[ℤ[D]] M) :=
    (tensorPiEquiv O M P).trans (LinearEquiv.piCongrRight fun _ ↦ eM.symm)
  let e2 : (O ⊗[ℤ] (P × P → M)) ≃ₗ[ℤ] (P × P → O[D] ⊗[ℤ[D]] M) :=
    (tensorPiEquiv O M (P × P)).trans (LinearEquiv.piCongrRight fun _ ↦ eM.symm)
  let e3 : (O ⊗[ℤ] (P × P × P → M)) ≃ₗ[ℤ] (P × P × P → O[D] ⊗[ℤ[D]] M) :=
    (tensorPiEquiv O M (P × P × P)).trans (LinearEquiv.piCongrRight fun _ ↦ eM.symm)
  have hsingle_eM (g : P) (x : O[D] ⊗[ℤ[D]] M) :
      eM (@HSMul.hSMul O[P] (O[D] ⊗[ℤ[D]] M) (O[D] ⊗[ℤ[D]] M)
        (@instHSMul _ _ (Module.compHom (O[D] ⊗[ℤ[D]] M) (MonoidAlgebra.mapDomainRingHom O P.subtype)).toSMul)
        (MonoidAlgebra.single g (1 : O)) x) =
      (LinearMap.lTensor O (singleIntLinearMap (g : D))) (eM x) := by
    have hsm : @HSMul.hSMul O[P] (O[D] ⊗[ℤ[D]] M) (O[D] ⊗[ℤ[D]] M)
        (@instHSMul _ _ (Module.compHom (O[D] ⊗[ℤ[D]] M) (MonoidAlgebra.mapDomainRingHom O P.subtype)).toSMul)
        (MonoidAlgebra.single g (1 : O)) x = MonoidAlgebra.single (g : D) (1 : O) • x := by
      change (MonoidAlgebra.mapDomainRingHom O P.subtype (MonoidAlgebra.single g (1 : O))) • x = _
      simp [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]
    rw [hsm]
    exact monoidAlgebraBaseChangeEquiv_single_smul O D M (g : D) x
  have hsq1 (t : O ⊗[ℤ] (P → M)) :
      e2 (((barDiff1 ℤ P M).lTensor O) t) = barDiff1 O P (O[D] ⊗[ℤ[D]] M) (e1 t) := by
    induction t using TensorProduct.inductionOn with
    | add a b ha hb => simp [map_add, ha, hb]
    | tmul c z =>
      funext ⟨g, h⟩
      apply eM.injective
      simp only [LinearMap.lTensor_tmul, e1, e2, LinearEquiv.trans_apply,
        LinearEquiv.piCongrRight_apply, tensorPiEquiv_tmul, barDiff1, LinearMap.coe_mk,
        AddHom.coe_mk]
      rw [LinearEquiv.apply_symm_apply, map_add, map_sub, hsingle_eM, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, LinearMap.lTensor_tmul,
        restrictSubgroup_single_smul, TensorProduct.tmul_add, TensorProduct.tmul_sub]
      rfl
  have hsq2 (t : O ⊗[ℤ] (P × P → M)) :
      e3 (((barDiff2 ℤ P M).lTensor O) t) = barDiff2 O P (O[D] ⊗[ℤ[D]] M) (e2 t) := by
    induction t using TensorProduct.inductionOn with
    | add a b ha hb => simp [map_add, ha, hb]
    | tmul c F =>
      funext ⟨g, h, k⟩
      apply eM.injective
      simp only [LinearMap.lTensor_tmul, e2, e3, LinearEquiv.trans_apply,
        LinearEquiv.piCongrRight_apply, tensorPiEquiv_tmul, barDiff2, LinearMap.coe_mk,
        AddHom.coe_mk]
      rw [LinearEquiv.apply_symm_apply, map_sub, map_add, map_sub, hsingle_eM,
        LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply, LinearMap.lTensor_tmul, restrictSubgroup_single_smul,
        TensorProduct.tmul_sub, TensorProduct.tmul_add, TensorProduct.tmul_sub]
      rfl
  intro F
  constructor
  · intro hF
    have h0 : ((barDiff2 ℤ P M).lTensor O) (e2.symm F) = 0 := by
      apply e3.injective
      rw [map_zero, hsq2, LinearEquiv.apply_symm_apply, hF]
    obtain ⟨t, ht⟩ := (hex_tensor (e2.symm F)).1 h0
    refine ⟨e1 t, ?_⟩
    rw [← hsq1 t, ht, LinearEquiv.apply_symm_apply]
  · rintro ⟨z, rfl⟩
    have hz : z = e1 (e1.symm z) := (e1.apply_symm_apply z).symm
    rw [hz, ← hsq1, ← hsq2, (hex_tensor _).2 ⟨e1.symm z, rfl⟩, map_zero]

end FlatCohomologyBaseChange

/-! ### Sylow projectivity, Maschke flatness at minimal primes, and upper-basis existence -/

section UpperBasisEngine

/-- **Sylow projectivity of `O[D] ⊗[ℤ[D]] K`** over any char-0 DVR `O` of residue char `p`
(including `O = ℤ_[2]` with non-cyclic `2`-Sylows!) directly from integral `H¹(P, K) = H²(P, K) = 0`. -/
theorem projective_monoidAlgebra_baseChange_of_h1_h2 {O D K : Type*}
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    {p : ℕ} [Fact p.Prime] [CharP (IsLocalRing.ResidueField O) p]
    [CommGroup D] [Fintype D] [DecidableEq D]
    [AddCommGroup K] [Module ℤ[D] K] [Module.Free ℤ K] [Module.Finite ℤ K]
    (P : Sylow p D)
    (h1 : @New.Selmer.H1Vanishes ℤ P.toSubgroup _ _ K _ (restrictSubgroupModule P.toSubgroup K))
    (h2 : @New.Selmer.H2Vanishes ℤ P.toSubgroup _ _ K _ (restrictSubgroupModule P.toSubgroup K)) :
    letI : Algebra ℤ[D] O[D] := intMonoidAlgebraAlgebra O D
    Module.Projective O[D] (O[D] ⊗[ℤ[D]] K) := by
  classical
  let _ : Algebra ℤ[D] O[D] := intMonoidAlgebraAlgebra O D
  let _ : IsScalarTower ℤ ℤ[D] O[D] := intMonoidAlgebraAlgebra_isScalarTower O D
  let e : (O[D] ⊗[ℤ[D]] K) ≃ₗ[O] (O ⊗[ℤ] K) := monoidAlgebraBaseChangeEquiv O D K
  have _ : Module.Free O (O[D] ⊗[ℤ[D]] K) := Module.Free.of_equiv e.symm
  have _ : Module.Finite O (O[D] ⊗[ℤ[D]] K) := Module.Finite.equiv e.symm
  let _ : Fintype P.toSubgroup := Fintype.ofFinite _
  exact New.Selmer.projective_of_sylow_h1_h2 (O := O) (p := p) P
    (h1Vanishes_monoidAlgebra_baseChange P.toSubgroup h1)
    (h2Vanishes_monoidAlgebra_baseChange P.toSubgroup h2)

/-- **Maschke's theorem in characteristic `0`:** over any field `L` of characteristic `0` and any
finite group `D`, every `L[D]`-module is projective (and hence flat!). -/
theorem projective_of_charZero_field {L D M : Type*} [Field L] [CharZero L]
    [Group D] [Fintype D] [DecidableEq D] [AddCommGroup M] [Module L[D] M] :
    Module.Projective L[D] M := by
  let _ : Module L[(⊥ : Subgroup D)] M :=
    Module.compHom M (MonoidAlgebra.mapDomainRingHom L (⊥ : Subgroup D).subtype)
  let _ : Module L M :=
    Module.compHom M (algebraMap L L[D])
  let eBot : L ≃+* L[(⊥ : Subgroup D)] :=
    { toFun := algebraMap L L[(⊥ : Subgroup D)]
      invFun := fun r ↦ r.coeff 1
      left_inv := fun c ↦ by
        rw [New.Selmer.algebraMap_monoidAlgebra_eq_single]
        exact Finsupp.single_eq_same
      right_inv := fun r ↦ MonoidAlgebra.ext <| Finsupp.ext fun g ↦ by
        have hg : g = 1 := Subtype.ext (Subgroup.mem_bot.1 g.property)
        subst hg
        rw [New.Selmer.algebraMap_monoidAlgebra_eq_single]
        exact Finsupp.single_eq_same
      map_mul' := map_mul _
      map_add' := map_add _ }
  have hprojBot : @Module.Projective L[(⊥ : Subgroup D)] _ M _
      (Module.compHom M (MonoidAlgebra.mapDomainRingHom L (⊥ : Subgroup D).subtype)) := by
    let bL : Module.Basis _ L M := Module.Free.chooseBasis L M
    let _ : Module L[(⊥ : Subgroup D)] M :=
      Module.compHom M (MonoidAlgebra.mapDomainRingHom L (⊥ : Subgroup D).subtype)
    let bBot : Module.Basis _ L[(⊥ : Subgroup D)] M :=
      { repr :=
          { toFun := fun m ↦ (bL.repr m).mapRange eBot (map_zero eBot)
            invFun := fun f ↦ bL.repr.symm (f.mapRange eBot.symm (map_zero eBot.symm))
            left_inv := fun m ↦ by
              dsimp only
              have hmap : ((bL.repr m).mapRange eBot (map_zero eBot)).mapRange eBot.symm
                  (map_zero eBot.symm) = bL.repr m := by
                ext i; simp
              rw [hmap, LinearEquiv.symm_apply_apply]
            right_inv := fun f ↦ by
              dsimp only
              rw [LinearEquiv.apply_symm_apply]
              ext i; simp
            map_add' := fun m₁ m₂ ↦ by
              ext i; simp
            map_smul' := fun r m ↦ by
              apply Finsupp.ext
              intro i
              change eBot (bL.repr ((MonoidAlgebra.mapDomainRingHom L (⊥ : Subgroup D).subtype r) • m) i) =
                r * eBot (bL.repr m i)
              have hr : r = eBot (eBot.symm r) := (eBot.apply_symm_apply r).symm
              have hmap : MonoidAlgebra.mapDomainRingHom L (⊥ : Subgroup D).subtype r =
                  algebraMap L L[D] (eBot.symm r) := by
                rw [hr]
                change MonoidAlgebra.mapDomainRingHom L (⊥ : Subgroup D).subtype
                  (algebraMap L L[(⊥ : Subgroup D)] (eBot.symm r)) = _
                rw [New.Selmer.algebraMap_monoidAlgebra_eq_single,
                  New.Selmer.algebraMap_monoidAlgebra_eq_single]
                simp [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]
              rw [hmap]
              change eBot (bL.repr (eBot.symm r • m) i) = r * eBot (bL.repr m i)
              rw [map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, eBot.apply_symm_apply] } }
    exact Module.Projective.of_basis bBot
  have hidx_ne : ((⊥ : Subgroup D).index : L) ≠ 0 := by
    rw [Subgroup.index_bot, Nat.cast_ne_zero]
    exact Nat.card_pos.ne'
  exact New.Selmer.projective_of_subgroup_projective (⊥ : Subgroup D) (isUnit_iff_ne_zero.2 hidx_ne) hprojBot

/-- Every nonzero element of an integral domain `O` is a non-zero-divisor in `O[D]`. -/
lemma algebraMap_mem_nonZeroDivisors_monoidAlgebra {O D : Type*} [CommRing O] [IsDomain O]
    [CommGroup D] {a : O} (ha : a ≠ 0) :
    algebraMap O O[D] a ∈ nonZeroDivisors O[D] := by
  rw [mem_nonZeroDivisors_iff_right]
  intro r hr
  apply MonoidAlgebra.ext
  ext g
  have h1 : a • r = 0 := by
    rw [Algebra.smul_def, mul_comm]
    exact hr
  have h0 : (a • r).coeff g = 0 := by rw [h1]; rfl
  rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul] at h0
  exact (mul_eq_zero.1 h0).resolve_left ha

/-- A group ring `R[D]` of a finite group `D` is a finite `R`-module. -/
lemma finite_monoidAlgebra (R D : Type*) [CommRing R] [Group D] [Fintype D] :
    Module.Finite R R[D] := by
  classical
  let b : Module.Basis D R R[D] :=
    Module.Basis.ofEquivFun
      { toFun := fun r g ↦ r.coeff g
        invFun := fun f ↦ ∑ g : D, MonoidAlgebra.single g (f g)
        left_inv := fun r ↦ MonoidAlgebra.ext <| Finsupp.ext fun g ↦ by
          dsimp only
          rw [MonoidAlgebra.coeff_sum]
          change (Finsupp.applyAddHom g) _ = _
          rw [map_sum, Finset.sum_eq_single g]
          · exact Finsupp.single_eq_same
          · intro u _ hug; exact Finsupp.single_eq_of_ne hug.symm
          · intro hmem; exact absurd (Finset.mem_univ g) hmem
        right_inv := fun f ↦ funext fun g ↦ by
          dsimp only
          rw [MonoidAlgebra.coeff_sum]
          change (Finsupp.applyAddHom g) _ = _
          rw [map_sum, Finset.sum_eq_single g]
          · exact Finsupp.single_eq_same
          · intro u _ hug; exact Finsupp.single_eq_of_ne hug.symm
          · intro hmem; exact absurd (Finset.mem_univ g) hmem
        map_add' := fun u v ↦ funext fun g ↦ by simp [MonoidAlgebra.coeff_add]
        map_smul' := fun c v ↦ funext fun g ↦ by simp [MonoidAlgebra.coeff_smul] }
  exact Module.Finite.of_basis b

/-- Alternating sum of `Module.finrank` along a 4-term exact sequence `0 → A → B → C → D → 0`
of finite-dimensional vector spaces over a field `k`. -/
lemma finrank_add_finrank_eq_of_exact_fourTerm {k A B C D : Type*} [Field k]
    [AddCommGroup A] [Module k A] [FiniteDimensional k A]
    [AddCommGroup B] [Module k B] [FiniteDimensional k B]
    [AddCommGroup C] [Module k C] [FiniteDimensional k C]
    [AddCommGroup D] [Module k D] [FiniteDimensional k D]
    (f : A →ₗ[k] B) (g : B →ₗ[k] C) (h : C →ₗ[k] D)
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hgh : Function.Exact g h)
    (hh : Function.Surjective h) :
    Module.finrank k B + Module.finrank k D = Module.finrank k A + Module.finrank k C := by
  have h1 := LinearMap.finrank_range_add_finrank_ker g
  have h2 := LinearMap.finrank_range_add_finrank_ker h
  have hker_g : LinearMap.ker g = LinearMap.range f := hfg.linearMap_ker_eq
  have hker_h : LinearMap.ker h = LinearMap.range g := hgh.linearMap_ker_eq
  have hrange_f : Module.finrank k (LinearMap.range f) = Module.finrank k A :=
    LinearMap.finrank_range_of_inj hf
  have hrange_h : Module.finrank k (LinearMap.range h) = Module.finrank k D := by
    rw [LinearMap.range_eq_top.2 hh, finrank_top]
  rw [hker_g, hrange_f] at h1
  rw [hker_h, hrange_h] at h2
  omega

/-- Base-change switching equivalence `(κ ⊗[S₁] (S₁ ⊗[R] M)) ≃ₗ[κ] (κ ⊗[S₂] (S₂ ⊗[R] M))` whenever
the two `R`-algebra paths `R → S₁ → κ` and `R → S₂ → κ` agree. -/
def tensorCommRingSwitchEquiv {R S₁ S₂ κ M : Type*} [CommRing R] [CommRing S₁] [CommRing S₂]
    [CommRing κ] [Algebra R S₁] [Algebra R S₂] [Algebra S₁ κ] [Algebra S₂ κ]
    (hcomm : ∀ r : R, algebraMap S₁ κ (algebraMap R S₁ r) = algebraMap S₂ κ (algebraMap R S₂ r))
    [AddCommGroup M] [Module R M] :
    (κ ⊗[S₁] (S₁ ⊗[R] M)) ≃ₗ[κ] (κ ⊗[S₂] (S₂ ⊗[R] M)) := by
  let _ : Algebra R κ := ((algebraMap S₁ κ).comp (algebraMap R S₁)).toAlgebra
  have _ : IsScalarTower R S₁ κ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower R S₂ κ := IsScalarTower.of_algebraMap_eq hcomm
  exact (TensorProduct.AlgebraTensorModule.cancelBaseChange R S₁ κ κ M).trans
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R S₂ κ κ M).symm

/-- **Free basis of `O[D] ⊗[ℤ[D]] K` from Sylow cohomology + exact 4-term sequence + Herbrand
rational isomorphism `ℚ[D] ⊗ ker d ≃ₗ[ℚ[D]] ℚ[D] ⊗ Coker`:**
works for EVERY finite abelian group `D` and EVERY char-0 DVR `O` of residue char `p`
(including `O = ℤ_[2]` with non-cyclic `2`-Sylows!). -/
theorem nonempty_basis_monoidAlgebra_of_exact_fourTerm {O D K B Coker ι : Type*}
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    {p : ℕ} [Fact p.Prime] [CharP (IsLocalRing.ResidueField O) p]
    [CommGroup D] [Fintype D] [DecidableEq D] [Fintype ι]
    [AddCommGroup K] [Module ℤ[D] K]
    [AddCommGroup B] [Module ℤ[D] B]
    [AddCommGroup Coker] [Module ℤ[D] Coker]
    (d : K →ₗ[ℤ[D]] B) (q : B →ₗ[ℤ[D]] Coker)
    (hex : Function.Exact d q) (hq : Function.Surjective q)
    (bB : Module.Basis ι ℤ[D] B)
    [Module.Free ℤ (LinearMap.ker d)] [Module.Finite ℤ (LinearMap.ker d)]
    (P : Sylow p D)
    (h1 : @New.Selmer.H1Vanishes ℤ P.toSubgroup _ _ K _ (restrictSubgroupModule P.toSubgroup K))
    (h2 : @New.Selmer.H2Vanishes ℤ P.toSubgroup _ _ K _ (restrictSubgroupModule P.toSubgroup K))
    (eℚ : letI : Algebra ℤ[D] ℚ[D] := intMonoidAlgebraAlgebra ℚ D
      (ℚ[D] ⊗[ℤ[D]] LinearMap.ker d) ≃ₗ[ℚ[D]] (ℚ[D] ⊗[ℤ[D]] Coker)) :
    letI : Algebra ℤ[D] O[D] := intMonoidAlgebraAlgebra O D
    Nonempty (Module.Basis ι O[D] (O[D] ⊗[ℤ[D]] K)) := by
  classical
  let _ : Algebra ℤ[D] O[D] := intMonoidAlgebraAlgebra O D
  let _ : IsScalarTower ℤ ℤ[D] O[D] := intMonoidAlgebraAlgebra_isScalarTower O D
  let _ : Algebra ℤ[D] ℚ[D] := intMonoidAlgebraAlgebra ℚ D
  let _ : IsScalarTower ℤ ℤ[D] ℚ[D] := intMonoidAlgebraAlgebra_isScalarTower ℚ D
  -- Step 1: `B` is finite free over `ℤ`, hence `range d ≤ B` is finite free over the PID `ℤ`,
  -- so `0 → ker d → K → range d → 0` splits over `ℤ`, giving `Free ℤ K`, `Finite ℤ K`, `Finite ℤ Coker`.
  have hB_free : Module.Free ℤ B := by
    let bZ : Module.Basis (ι × D) ℤ B :=
      (Module.Basis.ofEquivFun (R := ℤ) (M := ι → ℤ[D]) (ι := ι × D)
        { toFun := fun f id ↦ (f id.1).coeff id.2
          invFun := fun g i ↦ ∑ x : D, MonoidAlgebra.single x (g (i, x))
          left_inv := fun f ↦ funext fun i ↦ MonoidAlgebra.ext <| Finsupp.ext fun x ↦ by
            rw [MonoidAlgebra.coeff_sum]
            change (Finsupp.applyAddHom x) _ = _
            rw [map_sum, Finset.sum_eq_single x]
            · exact Finsupp.single_eq_same
            · intro u _ hux; exact Finsupp.single_eq_of_ne hux.symm
            · intro hmem; exact absurd (Finset.mem_univ x) hmem
          right_inv := fun g ↦ funext fun ⟨i, x⟩ ↦ by
            dsimp only
            rw [MonoidAlgebra.coeff_sum]
            change (Finsupp.applyAddHom x) _ = _
            rw [map_sum, Finset.sum_eq_single x]
            · exact Finsupp.single_eq_same
            · intro u _ hux; exact Finsupp.single_eq_of_ne hux.symm
            · intro hmem; exact absurd (Finset.mem_univ x) hmem
          map_add' := fun u v ↦ funext fun ⟨i, x⟩ ↦ by simp [MonoidAlgebra.coeff_add]
          map_smul' := fun c v ↦ funext fun ⟨i, x⟩ ↦ by
            change (c • v i).coeff x = c * (v i).coeff x
            rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul] }).map
        (bB.equivFun.restrictScalars ℤ).symm
    exact Module.Free.of_basis bZ
  have hB_fin : Module.Finite ℤ B := by
    have _ : Module.Finite ℤ ℤ[D] := finite_monoidAlgebra ℤ D
    have _ : Module.Finite ℤ[D] B := Module.Finite.of_basis bB
    exact Module.Finite.trans ℤ[D] B
  have _ : Module.Finite ℤ Coker := Module.Finite.of_surjective (q.restrictScalars ℤ) hq
  have _ : Module.Finite ℤ (LinearMap.range d) :=
    Module.Finite.iff_fg.2 (IsNoetherian.noetherian ((LinearMap.range d).restrictScalars ℤ))
  have _ : Module.Free ℤ (LinearMap.range d) :=
    Module.free_of_finite_type_torsion_free'
  have hK_split : ∃ s : LinearMap.range d →ₗ[ℤ] K,
      Function.RightInverse s ((d.rangeRestrict).restrictScalars ℤ) := by
    have hproj : Module.Projective ℤ (LinearMap.range d) := Module.Projective.of_free
    obtain ⟨s, hs⟩ := Module.projective_lifting_property ((d.rangeRestrict).restrictScalars ℤ)
      LinearMap.id (LinearMap.surjective_rangeRestrict d)
    exact ⟨s, fun y ↦ LinearMap.congr_fun hs y⟩
  obtain ⟨s, hs⟩ := hK_split
  let eK_Z : K ≃ₗ[ℤ] (LinearMap.ker d × LinearMap.range d) :=
    { toFun := fun k ↦
        (⟨k - s (d.rangeRestrict k), by
          rw [LinearMap.mem_ker]
          have h0 : d.rangeRestrict (s (d.rangeRestrict k)) = d.rangeRestrict k := hs _
          have h1 : d (s (d.rangeRestrict k)) = d k := congrArg Subtype.val h0
          rw [map_sub, h1, sub_self]⟩, d.rangeRestrict k)
      invFun := fun p ↦ p.1.val + s p.2
      left_inv := fun k ↦ by simp
      right_inv := fun ⟨a, b⟩ ↦ by
        have h0 : d.rangeRestrict (a.val + s b) = b := by
          apply Subtype.ext
          change d (a.val + s b) = b.val
          rw [map_add, a.property, zero_add]
          exact congrArg Subtype.val (hs b)
        apply Prod.ext
        · apply Subtype.ext
          simp [h0]
        · exact h0
      map_add' := fun k₁ k₂ ↦ Prod.ext (Subtype.ext (by simp [map_add]; abel)) (map_add _ _ _)
      map_smul' := fun c k ↦ Prod.ext (Subtype.ext (by simp [smul_sub]))
        (by simp) }
  have _ : Module.Free ℤ K := Module.Free.of_equiv eK_Z.symm
  have _ : Module.Finite ℤ K := Module.Finite.equiv eK_Z.symm
  -- Step 2: `O[D] ⊗[ℤ[D]] K` is finite projective over `O[D]`, and `MaximalSpectrum O[D]` is finite.
  have _ : Module.Projective O[D] (O[D] ⊗[ℤ[D]] K) :=
    projective_monoidAlgebra_baseChange_of_h1_h2 (O := O) (p := p) P h1 h2
  have _ : Module.Finite O[D] (O[D] ⊗[ℤ[D]] K) := by
    have _ : Module.Finite ℤ[D] K := Module.Finite.of_restrictScalars_finite ℤ ℤ[D] K
    infer_instance
  have _ : Module.Finite O O[D] := finite_monoidAlgebra O D
  have _ : Finite (MaximalSpectrum O[D]) := New.finite_maximalSpectrum_of_finite O O[D]
  -- Step 3: At every minimal prime `𝔭` of `O[D]`, `κ(𝔭)` has char 0 and is flat over `O[D]`,
  -- giving `rankAtStalk (O[D] ⊗[ℤ[D]] K) 𝔭 = Fintype.card ι`.
  have hrank : ∀ 𝔭 : PrimeSpectrum O[D], 𝔭.asIdeal ∈ minimalPrimes O[D] →
      Module.rankAtStalk (O[D] ⊗[ℤ[D]] K) 𝔭 = Fintype.card ι := by
    intro 𝔭 h𝔭
    have : 𝔭.asIdeal.IsPrime := 𝔭.isPrime
    let κ := 𝔭.asIdeal.ResidueField
    -- Every nonzero `a : O` maps to a nonzero (hence invertible) element of `κ`.
    have hO_inj : Function.Injective ((algebraMap O[D] κ).comp (algebraMap O O[D])) := by
      rw [injective_iff_map_eq_zero]
      intro a ha
      by_contra ha0
      have hmem : algebraMap O O[D] a ∈ 𝔭.asIdeal := by
        have hker : RingHom.ker (algebraMap O[D] κ) = 𝔭.asIdeal :=
          Ideal.ker_algebraMap_residueField 𝔭.asIdeal
        rw [← hker, RingHom.mem_ker]
        exact ha
      exact notMem_nonZeroDivisors_of_mem_mem_minimalPrimes hmem h𝔭
        (algebraMap_mem_nonZeroDivisors_monoidAlgebra ha0)
    have _ : CharZero κ := by
      refine ⟨fun m n hmn ↦ ?_⟩
      have hcast : ((algebraMap O[D] κ).comp (algebraMap O O[D])) (m : O) =
          ((algebraMap O[D] κ).comp (algebraMap O O[D])) (n : O) := by
        simpa using hmn
      exact Nat.cast_injective (hO_inj hcast)
    -- `ℚ[D] →+* κ` factoring through `ℤ[D] → O[D] → κ`, making `κ` a `ℚ[D]`-algebra.
    let fℚ : ℚ →+* κ := Rat.castHom κ
    let fℚD : ℚ[D] →+* κ :=
      MonoidAlgebra.liftNCRingHom fℚ
        { toFun := fun g ↦ algebraMap O[D] κ (MonoidAlgebra.single g (1 : O))
          map_one' := by
            change algebraMap O[D] κ (1 : O[D]) = 1
            exact map_one _
          map_mul' := fun g h ↦ by
            rw [← map_mul, MonoidAlgebra.single_mul_single, mul_one] }
        fun _ _ ↦ mul_comm _ _
    let _ : Algebra ℚ[D] κ := fℚD.toAlgebra
    have hcomp_ℤD : fℚD.comp (algebraMap ℤ[D] ℚ[D]) = (algebraMap O[D] κ).comp (algebraMap ℤ[D] O[D]) := by
      apply MonoidAlgebra.ringHom_ext
      · intro n
        change fℚD (algebraMap ℤ[D] ℚ[D] (algebraMap ℤ ℤ[D] n)) =
          algebraMap O[D] κ (algebraMap ℤ[D] O[D] (algebraMap ℤ ℤ[D] n))
        simp [fℚD, fℚ]
      · intro g
        change fℚD (algebraMap ℤ[D] ℚ[D] (MonoidAlgebra.single g 1)) =
          algebraMap O[D] κ (algebraMap ℤ[D] O[D] (MonoidAlgebra.single g 1))
        rw [intMonoidAlgebraAlgebra_single, intMonoidAlgebraAlgebra_single, Int.cast_one, Int.cast_one]
        have hlift : fℚD (MonoidAlgebra.single g 1) =
            fℚ 1 * algebraMap O[D] κ (MonoidAlgebra.single g (1 : O)) :=
          MonoidAlgebra.liftNC_single _ _ _ _
        rw [hlift, map_one, one_mul]
    -- `κ` is a `ℚ[D]`-module, hence `Module.Projective ℚ[D] κ` (Maschke!) and `Module.Flat ℚ[D] κ`.
    have _ : Module.Projective ℚ[D] κ := projective_of_charZero_field
    have _ : Module.Flat ℚ[D] κ := Module.Flat.of_projective
    -- Tensoring the exact 4-term sequence `0 → ker d → K → B → Coker → 0` with `ℚ[D]` over `ℤ[D]`
    -- stays exact because `ℚ[D] ⊗[ℤ[D]] - ≃ ℚ ⊗[ℤ] -` and `ℚ` is flat over `ℤ`!
    have hex_ℚ1 : Function.Exact (((LinearMap.ker d).subtype).baseChange ℚ[D]) (d.baseChange ℚ[D]) := by
      have hex0 : Function.Exact (((LinearMap.ker d).subtype).restrictScalars ℤ) (d.restrictScalars ℤ) :=
        d.exact_subtype_ker_map
      have hexT := Module.Flat.lTensor_exact ℚ hex0
      let eKer := (monoidAlgebraBaseChangeEquiv ℚ D (LinearMap.ker d)).restrictScalars ℤ
      let eK := (monoidAlgebraBaseChangeEquiv ℚ D K).restrictScalars ℤ
      let eB := (monoidAlgebraBaseChangeEquiv ℚ D B).restrictScalars ℤ
      have hsq1 (x : ℚ[D] ⊗[ℤ[D]] LinearMap.ker d) :
          eK ((((LinearMap.ker d).subtype).baseChange ℚ[D]) x) =
            ((((LinearMap.ker d).subtype).restrictScalars ℤ).lTensor ℚ) (eKer x) := by
        induction x using TensorProduct.inductionOn with
        | add a b ha hb => simp [map_add, ha, hb]
        | tmul r m =>
          induction r using MonoidAlgebra.induction_linear with
          | zero => simp
          | add r₁ r₂ hr₁ hr₂ =>
            rw [TensorProduct.add_tmul, map_add, map_add, map_add, map_add, hr₁, hr₂]
          | single g c =>
            simp only [eK, eKer, LinearEquiv.restrictScalars_apply, LinearMap.baseChange_tmul,
              monoidAlgebraBaseChangeEquiv_tmul_single, LinearMap.lTensor_tmul]
            rfl
      have hsq2 (x : ℚ[D] ⊗[ℤ[D]] K) :
          eB ((d.baseChange ℚ[D]) x) = ((d.restrictScalars ℤ).lTensor ℚ) (eK x) := by
        induction x using TensorProduct.inductionOn with
        | add a b ha hb => simp [map_add, ha, hb]
        | tmul r m =>
          induction r using MonoidAlgebra.induction_linear with
          | zero => simp
          | add r₁ r₂ hr₁ hr₂ =>
            rw [TensorProduct.add_tmul, map_add, map_add, map_add, map_add, hr₁, hr₂]
          | single g c =>
            simp only [eB, eK, LinearEquiv.restrictScalars_apply, LinearMap.baseChange_tmul,
              monoidAlgebraBaseChangeEquiv_tmul_single, LinearMap.lTensor_tmul]
            congr 1
            exact (d.map_smul (MonoidAlgebra.single g (1 : ℤ)) m).symm
      intro y
      constructor
      · intro hy
        have h0 : ((d.restrictScalars ℤ).lTensor ℚ) (eK y) = 0 := by
          rw [← hsq2 y, hy, map_zero]
        obtain ⟨t, ht⟩ := (hexT (eK y)).1 h0
        refine ⟨eKer.symm t, eK.injective ?_⟩
        rw [hsq1, LinearEquiv.apply_symm_apply, ht]
      · rintro ⟨x, rfl⟩
        apply eB.injective
        rw [map_zero, hsq2, hsq1, (hexT _).2 ⟨eKer x, rfl⟩]
    have hinj_ℚ : Function.Injective (((LinearMap.ker d).subtype).baseChange ℚ[D]) := by
      have hinj0 : Function.Injective ((((LinearMap.ker d).subtype).restrictScalars ℤ).lTensor ℚ) :=
        Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
      let eKer := (monoidAlgebraBaseChangeEquiv ℚ D (LinearMap.ker d)).restrictScalars ℤ
      let eK := (monoidAlgebraBaseChangeEquiv ℚ D K).restrictScalars ℤ
      have hsq1 (x : ℚ[D] ⊗[ℤ[D]] LinearMap.ker d) :
          eK ((((LinearMap.ker d).subtype).baseChange ℚ[D]) x) =
            ((((LinearMap.ker d).subtype).restrictScalars ℤ).lTensor ℚ) (eKer x) := by
        induction x using TensorProduct.inductionOn with
        | add a b ha hb => simp [map_add, ha, hb]
        | tmul r m =>
          induction r using MonoidAlgebra.induction_linear with
          | zero => simp
          | add r₁ r₂ hr₁ hr₂ =>
            rw [TensorProduct.add_tmul, map_add, map_add, map_add, map_add, hr₁, hr₂]
          | single g c =>
            simp only [eK, eKer, LinearEquiv.restrictScalars_apply, LinearMap.baseChange_tmul,
              monoidAlgebraBaseChangeEquiv_tmul_single, LinearMap.lTensor_tmul]
            rfl
      intro x y hxy
      apply eKer.injective
      apply hinj0
      rw [← hsq1 x, ← hsq1 y, hxy]
    have hex_ℚ2 : Function.Exact (d.baseChange ℚ[D]) (q.baseChange ℚ[D]) :=
      lTensor_exact ℚ[D] hex hq
    have hsurj_ℚ : Function.Surjective (q.baseChange ℚ[D]) :=
      LinearMap.lTensor_surjective ℚ[D] hq
    -- Now base-change from `ℚ[D]` to `κ` (which is flat over `ℚ[D]`!): stays 4-term exact!
    have hinj_κ := Module.Flat.lTensor_preserves_injective_linearMap (M := κ) _ hinj_ℚ
    have hex_κ1 := Module.Flat.lTensor_exact κ hex_ℚ1
    have hex_κ2 := Module.Flat.lTensor_exact κ hex_ℚ2
    have hsurj_κ := LinearMap.lTensor_surjective κ hsurj_ℚ
    -- Finite-dimensionality over `κ`.
    have _ : Module.Finite ℤ[D] (LinearMap.ker d) := Module.Finite.of_restrictScalars_finite ℤ ℤ[D] _
    have _ : Module.Finite ℤ[D] K := Module.Finite.of_restrictScalars_finite ℤ ℤ[D] _
    have _ : Module.Finite ℤ[D] B := Module.Finite.of_restrictScalars_finite ℤ ℤ[D] _
    have _ : Module.Finite ℤ[D] Coker := Module.Finite.of_restrictScalars_finite ℤ ℤ[D] _
    have _ : Module.Finite ℚ[D] (ℚ[D] ⊗[ℤ[D]] LinearMap.ker d) := inferInstance
    have _ : Module.Finite ℚ[D] (ℚ[D] ⊗[ℤ[D]] K) := inferInstance
    have _ : Module.Finite ℚ[D] (ℚ[D] ⊗[ℤ[D]] B) := inferInstance
    have _ : Module.Finite ℚ[D] (ℚ[D] ⊗[ℤ[D]] Coker) := inferInstance
    have _ : Module.Finite κ (κ ⊗[ℚ[D]] (ℚ[D] ⊗[ℤ[D]] LinearMap.ker d)) := inferInstance
    have _ : Module.Finite κ (κ ⊗[ℚ[D]] (ℚ[D] ⊗[ℤ[D]] K)) := inferInstance
    have _ : Module.Finite κ (κ ⊗[ℚ[D]] (ℚ[D] ⊗[ℤ[D]] B)) := inferInstance
    have _ : Module.Finite κ (κ ⊗[ℚ[D]] (ℚ[D] ⊗[ℤ[D]] Coker)) := inferInstance
    have hdim := finrank_add_finrank_eq_of_exact_fourTerm
      ((((LinearMap.ker d).subtype).baseChange ℚ[D]).baseChange κ)
      ((d.baseChange ℚ[D]).baseChange κ)
      ((q.baseChange ℚ[D]).baseChange κ)
      hinj_κ hex_κ1 hex_κ2 hsurj_κ
    let eκ : (κ ⊗[ℚ[D]] (ℚ[D] ⊗[ℤ[D]] LinearMap.ker d)) ≃ₗ[κ]
        (κ ⊗[ℚ[D]] (ℚ[D] ⊗[ℤ[D]] Coker)) :=
      TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl κ κ) eℚ
    have heq_ker_coker :
        Module.finrank κ (κ ⊗[ℚ[D]] (ℚ[D] ⊗[ℤ[D]] LinearMap.ker d)) =
        Module.finrank κ (κ ⊗[ℚ[D]] (ℚ[D] ⊗[ℤ[D]] Coker)) :=
      eκ.finrank_eq
    have hdim_KB : Module.finrank κ (κ ⊗[ℚ[D]] (ℚ[D] ⊗[ℤ[D]] K)) =
        Module.finrank κ (κ ⊗[ℚ[D]] (ℚ[D] ⊗[ℤ[D]] B)) := by omega
    -- Identify `rankAtStalk (O[D] ⊗[ℤ[D]] K) 𝔭` with `finrank κ (κ ⊗[ℚ[D]] (ℚ[D] ⊗[ℤ[D]] K))`.
    let hcancelK : (κ ⊗[O[D]] (O[D] ⊗[ℤ[D]] K)) ≃ₗ[κ] (κ ⊗[ℚ[D]] (ℚ[D] ⊗[ℤ[D]] K)) :=
      tensorCommRingSwitchEquiv (R := ℤ[D]) (S₁ := O[D]) (S₂ := ℚ[D]) (κ := κ) (M := K)
        fun r ↦ (RingHom.congr_fun hcomp_ℤD r).symm
    rw [Module.rankAtStalk_eq, hcancelK.finrank_eq, hdim_KB,
      Module.finrank_eq_card_basis ((bB.baseChange ℚ[D]).baseChange κ)]
  have hfin_basis : Nonempty (Module.Basis (Fin (Fintype.card ι)) O[D] (O[D] ⊗[ℤ[D]] K)) :=
    New.nonempty_basis_of_rankAtStalk_eq (O[D] ⊗[ℤ[D]] K) (Fintype.card ι)
      (New.rankAtStalk_eq_of_forall_minimalPrimes (O[D] ⊗[ℤ[D]] K) (Fintype.card ι) hrank)
  obtain ⟨bFin⟩ := hfin_basis
  exact ⟨bFin.reindex (Fintype.equivFin ι).symm⟩

/-- **Base-change to any `O[D]`-algebra `A`** (in particular `A = minusGroupRing ℤ_[2] D c`!):
if `O[D] ⊗[ℤ[D]] K` has an `ι`-basis, then `A ⊗[ℤ[D]] K` has an `ι`-basis over `A`. -/
theorem nonempty_basis_algebra_of_exact_fourTerm {O D K B Coker ι A : Type*}
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    {p : ℕ} [Fact p.Prime] [CharP (IsLocalRing.ResidueField O) p]
    [CommGroup D] [Fintype D] [DecidableEq D] [Fintype ι]
    [CommRing A] [Algebra ℤ[D] A] [Algebra O[D] A]
    (hcomp : ∀ r : ℤ[D],
      algebraMap O[D] A (MonoidAlgebra.mapAlgHom D (Algebra.ofId ℤ O) r) = algebraMap ℤ[D] A r)
    [AddCommGroup K] [Module ℤ[D] K]
    [AddCommGroup B] [Module ℤ[D] B]
    [AddCommGroup Coker] [Module ℤ[D] Coker]
    (d : K →ₗ[ℤ[D]] B) (q : B →ₗ[ℤ[D]] Coker)
    (hex : Function.Exact d q) (hq : Function.Surjective q)
    (bB : Module.Basis ι ℤ[D] B)
    [Module.Free ℤ (LinearMap.ker d)] [Module.Finite ℤ (LinearMap.ker d)]
    (P : Sylow p D)
    (h1 : @New.Selmer.H1Vanishes ℤ P.toSubgroup _ _ K _ (restrictSubgroupModule P.toSubgroup K))
    (h2 : @New.Selmer.H2Vanishes ℤ P.toSubgroup _ _ K _ (restrictSubgroupModule P.toSubgroup K))
    (eℚ : letI : Algebra ℤ[D] ℚ[D] := intMonoidAlgebraAlgebra ℚ D
      (ℚ[D] ⊗[ℤ[D]] LinearMap.ker d) ≃ₗ[ℚ[D]] (ℚ[D] ⊗[ℤ[D]] Coker)) :
    Nonempty (Module.Basis ι A (A ⊗[ℤ[D]] K)) := by
  let _ : Algebra ℤ[D] O[D] := intMonoidAlgebraAlgebra O D
  have _ : IsScalarTower ℤ[D] O[D] A :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (hcomp r).symm
  obtain ⟨bO⟩ := nonempty_basis_monoidAlgebra_of_exact_fourTerm (O := O) (p := p)
    d q hex hq bB P h1 h2 eℚ
  let eA : (A ⊗[O[D]] (O[D] ⊗[ℤ[D]] K)) ≃ₗ[A] (A ⊗[ℤ[D]] K) :=
    TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ[D] O[D] A A K
  exact ⟨(bO.baseChange A).map eA⟩

end UpperBasisEngine

/-! ### Direct upper-basis construction on `localGlobalSquare` and `RitterWeissLayerFitting` -/

section LocalGlobalUpperBasis

private abbrev localUpperTerm {D : Type} [Group D] [TopologicalSpace D] {J : Type}
    (S : J → Subgroup D) [∀ j, Fintype (S j)]
    {LP : J → Type} [∀ j, AddCommGroup (LP j)] [∀ j, TopologicalSpace (LP j)]
    [∀ j, DiscreteTopology (LP j)]
    {τ : ∀ j, Representation ℤ (S j) (LP j)} (p : ∀ j, New.Z2 (τ j)) (j : J) :=
  (Rep.ind (S j).subtype (Rep.of (action (p j)))).ρ.asModule

private abbrev localLowerTerm {D : Type} [Group D] {J : Type} (S : J → Subgroup D) (j : J) :=
  (Rep.ind (S j).subtype (Rep.of (Representation.leftRegular ℤ (S j)))).ρ.asModule

private local instance instUpperBasisUpperAdd {D : Type} [Group D] [TopologicalSpace D] {J : Type} (S : J → Subgroup D)
    [∀ j, Fintype (S j)]
    {LP : J → Type} [∀ j, AddCommGroup (LP j)] [∀ j, TopologicalSpace (LP j)]
    [∀ j, DiscreteTopology (LP j)]
    {τ : ∀ j, Representation ℤ (S j) (LP j)} (p : ∀ j, New.Z2 (τ j)) :
    ∀ j, AddCommGroup (localUpperTerm S p j) := fun _ ↦ inferInstance

private local instance instUpperBasisUpperMod {D : Type} [Group D] [TopologicalSpace D] {J : Type} (S : J → Subgroup D)
    [∀ j, Fintype (S j)]
    {LP : J → Type} [∀ j, AddCommGroup (LP j)] [∀ j, TopologicalSpace (LP j)]
    [∀ j, DiscreteTopology (LP j)]
    {τ : ∀ j, Representation ℤ (S j) (LP j)} (p : ∀ j, New.Z2 (τ j)) :
    ∀ j, Module ℤ[D] (localUpperTerm S p j) := fun _ ↦ inferInstance

private local instance instUpperBasisLowerAdd {D : Type} [Group D] {J : Type} (S : J → Subgroup D) :
    ∀ j, AddCommGroup (localLowerTerm S j) := fun _ ↦ inferInstance

private local instance instUpperBasisLowerMod {D : Type} [Group D] {J : Type} (S : J → Subgroup D) :
    ∀ j, Module ℤ[D] (localLowerTerm S j) := fun _ ↦ inferInstance

/-- **Actual upper-kernel basis construction on `erh-18`'s `localGlobalSquare`** over ANY
`O[D]`-algebra `A` (including `O[D] = ℤ_[ℓ][D]` and the dyadic minus group ring
`A = minusGroupRing ℤ_[2] D c`!):

Constructs `Nonempty (Module.Basis {j : J // j ≠ j₀} A (A ⊗[ℤ[D]] ker Q.v))` directly from:
1. ordinary surjectivity `hv : Function.Surjective Q.v`,
2. `H¹(P, U) = H²(P, U) = 0`, local class-formation axioms on `(S j, p j)` at `(r P r⁻¹) ∩ S j`,
   and global class-formation axioms on `(D, F)` at a Sylow `ℓ`-subgroup `P : Sylow ℓ D`,
3. `Module.Free ℤ (ker (kernelDifferential Q))` & `Module.Finite ℤ (ker (kernelDifferential Q))`,
4. Herbrand `ℚ[D]`-isomorphism
   `(ℚ[D] ⊗[ℤ[D]] ker (kernelDifferential Q)) ≃ₗ[ℚ[D]] (ℚ[D] ⊗[ℤ[D]] Nabla Q)`. -/
theorem nonempty_upperBasis_localGlobalSquare {O A : Type}
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    {ℓ : ℕ} [Fact ℓ.Prime] [CharP (IsLocalRing.ResidueField O) ℓ]
    {D : Type} [CommGroup D] [Fintype D] [DecidableEq D] [TopologicalSpace D]
    [CommRing A] [Algebra ℤ[D] A] [Algebra O[D] A]
    (hcomp : ∀ r : ℤ[D],
      algebraMap O[D] A (MonoidAlgebra.mapAlgHom D (Algebra.ofId ℤ O) r) = algebraMap ℤ[D] A r)
    {C : Type} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    {σ : Representation ℤ D C} (F : New.Z2 σ)
    {J : Type} [Fintype J] [DecidableEq J] (S : J → Subgroup D)
    [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
    {LP : J → Type} [∀ j, AddCommGroup (LP j)] [∀ j, TopologicalSpace (LP j)]
    [∀ j, DiscreteTopology (LP j)]
    {τ : ∀ j, Representation ℤ (S j) (LP j)} (p : ∀ j, New.Z2 (τ j))
    (v : ∀ j, (τ j).IntertwiningMap (σ.comp (S j).subtype))
    (h : ∀ j, CompatibleClasses (p j) F (subgroupIncl (S j)) (v j))
    {U : Type} [AddCommGroup U] [Module ℤ[D] U] (u : U →ₗ[ℤ[D]] σ.asModule)
    (j₀ : J)
    (hv : Function.Surjective (localGlobalSquare F S p v h u).v)
    [Module.Free ℤ (LinearMap.ker (kernelDifferential (localGlobalSquare F S p v h u)))]
    [Module.Finite ℤ (LinearMap.ker (kernelDifferential (localGlobalSquare F S p v h u)))]
    (P : Sylow ℓ D) [Fintype P.toSubgroup]
    (h1U : @New.Selmer.H1Vanishes ℤ P.toSubgroup _ _ U _ (restrictSubgroupModule P.toSubgroup U))
    (h2U : @New.Selmer.H2Vanishes ℤ P.toSubgroup _ _ U _ (restrictSubgroupModule P.toSubgroup U))
    (h1Loc : ∀ (j : J) (r : D) (z : conjImageInS (S j) P.toSubgroup r → LP j),
      (∀ g h : conjImageInS (S j) P.toSubgroup r, z (g * h) = z g + τ j (g : S j) (z h)) →
      ∃ m : LP j, ∀ g : conjImageInS (S j) P.toSubgroup r, z g = τ j (g : S j) m - m)
    (hordLoc : ∀ (j : J) (r : D) (k : ℤ) (c : conjImageInS (S j) P.toSubgroup r → LP j),
      (∀ g h : conjImageInS (S j) P.toSubgroup r,
        k • (p j).val ((g : S j), (h : S j)) = τ j (g : S j) (c h) - c (g * h) + c g) →
      (Nat.card (conjImageInS (S j) P.toSubgroup r) : ℤ) ∣ k)
    (hgenLoc : ∀ (j : J) (r : D)
      (u₀ : conjImageInS (S j) P.toSubgroup r × conjImageInS (S j) P.toSubgroup r → LP j),
      (∀ g h k : conjImageInS (S j) P.toSubgroup r,
        τ j (g : S j) (u₀ (h, k)) - u₀ (g * h, k) + u₀ (g, h * k) - u₀ (g, h) = 0) →
      ∃ (k : ℤ) (c : conjImageInS (S j) P.toSubgroup r → LP j),
        ∀ g h : conjImageInS (S j) P.toSubgroup r,
          u₀ (g, h) = k • (p j).val ((g : S j), (h : S j)) +
            (τ j (g : S j) (c h) - c (g * h) + c g))
    (h1Glob : ∀ z : P.toSubgroup → C,
      (∀ g h : P.toSubgroup, z (g * h) = z g + σ (g : D) (z h)) →
      ∃ m : C, ∀ g : P.toSubgroup, z g = σ (g : D) m - m)
    (hordGlob : ∀ (k : ℤ) (c : P.toSubgroup → C),
      (∀ g h : P.toSubgroup, k • F.val ((g : D), (h : D)) = σ (g : D) (c h) - c (g * h) + c g) →
      (Nat.card P.toSubgroup : ℤ) ∣ k)
    (htnGlob : ∀ m : C, (∀ g : P.toSubgroup, σ (g : D) m = m) →
      ∃ (a : P.toSubgroup → ℤ) (m₁ : C),
        m = (∑ g : P.toSubgroup, σ (g : D) m₁) +
          ∑ h : P.toSubgroup, a h • ∑ g : P.toSubgroup, F.val ((g : D), (h : D)))
    (eℚ : letI : Algebra ℤ[D] ℚ[D] := intMonoidAlgebraAlgebra ℚ D
      (ℚ[D] ⊗[ℤ[D]] LinearMap.ker (kernelDifferential (localGlobalSquare F S p v h u))) ≃ₗ[ℚ[D]]
        (ℚ[D] ⊗[ℤ[D]] AssembledModule F S p v h u)) :
    Nonempty (Module.Basis {j : J // j ≠ j₀} A
      (A ⊗[ℤ[D]] LinearMap.ker (localGlobalSquare F S p v h u).v)) := by
  classical
  let Q := localGlobalSquare F S p v h u
  have h12 := h1_h2_ker_localGlobalSquare_v F S p v h u hv P.toSubgroup h1U h2U
    h1Loc hordLoc hgenLoc h1Glob hordGlob htnGlob
  let d := kernelDifferential Q
  let q := (kernelCokernelEquiv Q hv).toLinearMap ∘ₗ (LinearMap.range d).mkQ
  have hq : Function.Surjective q :=
    (kernelCokernelEquiv Q hv).surjective.comp (LinearMap.range d).mkQ_surjective
  have hex : Function.Exact d q :=
    LinearEquiv.postcomp_exact_iff_exact.2 d.exact_map_mkQ_range
  exact nonempty_basis_algebra_of_exact_fourTerm (O := O) (p := ℓ) (A := A) hcomp
    d q hex hq (lowerKernelBasis F S p v h u j₀) P h12.1 h12.2 eℚ

/-- Compatibility tower `ℤ[D] → O[D] → minusGroupRing O D c` for `erh-18`'s `minusScalarAlgebra`. -/
lemma isScalarTower_minusScalarAlgebra (O D : Type) [CommRing O] [CommGroup D] (c : D) :
    letI : Algebra ℤ[D] O[D] := intMonoidAlgebraAlgebra O D
    letI : Algebra ℤ[D] (New.BrumerStark.minusGroupRing O D c) := minusScalarAlgebra O c
    IsScalarTower ℤ[D] O[D] (New.BrumerStark.minusGroupRing O D c) :=
  letI : Algebra ℤ[D] O[D] := intMonoidAlgebraAlgebra O D
  letI : Algebra ℤ[D] (New.BrumerStark.minusGroupRing O D c) := minusScalarAlgebra O c
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

/-- The residue field of `ℤ_[p]` has characteristic `p`. -/
lemma charP_residueField_padicInt (p : ℕ) [hp : Fact p.Prime] :
    CharP (IsLocalRing.ResidueField ℤ_[p]) p := by
  refine (CharP.charP_iff_prime_eq_zero hp.out).2 ?_
  have hmem : (p : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PadicInt.isUnit_iff]
    have hnorm : ‖(p : ℤ_[p])‖ = (p : ℝ)⁻¹ := by
      simp
    rw [hnorm]
    exact ne_of_lt (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hp.out.one_lt))
  simpa using (IsLocalRing.residue_eq_zero_iff (p : ℤ_[p])).2 hmem

/-- Helper extracting the domain type of a linear map (for concise `H1Vanishes`/`H2Vanishes`
statements on `layerResidualCoefficient`). -/
abbrev linearMapDomain {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (_ : M →ₗ[R] N) : Type _ := M

end LocalGlobalUpperBasis

/-! ### Direct elimination of the upper-basis hypothesis from `RitterWeissLayerFitting` -/

section DyadicLayerEndpoint

open NumberField New.BrumerStark
open scoped DiscreteCoefficients Classical

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
private local instance instUpperBasisThePrimeTwo : New.ThePrime 2 := @New.ThePrime.mk 2 ⟨Nat.prime_two⟩
local notation "realBase" => maximalRealSubfield E
private local instance instUpperBasisLayerAlgebra (b : ℕ) : Algebra realBase (layerField 2 E b) := layerBaseAlgebra b
open scoped IsMulCommutative in
private local instance instUpperBasisLayerCommGroup (b : ℕ) : CommGroup (layerField 2 E b ≃ₐ[realBase] layerField 2 E b) :=
  { (inferInstance : Group (layerField 2 E b ≃ₐ[realBase] layerField 2 E b)) with
    mul_comm := fun x y ↦ by
      let := isAbelianGalois_layer_over_real (ℓ := 2) (E := E) b
      exact mul_comm x y }

variable (b : ℕ)
local notation "H" => layerField 2 E b
local notation "G" => H ≃ₐ[realBase] H
local notation "c" => layerAction (ℓ := 2) b (1 : Gal(New.Ω / E)) true
local notation "A⁻" => minusGroupRing ℤ_[2] G c
private local instance instUpperBasisMinusAlg : Algebra ℤ[G] A⁻ := minusScalarAlgebra ℤ_[2] c
private local instance instUpperBasisRatAlg : Algebra ℤ[G] ℚ[G] := intMonoidAlgebraAlgebra ℚ G
local notation "dyadic" => dyadicPlaces (E := E) b
local notation "arch" => (Finset.univ : Finset (InfinitePlace H))
local notation "i₀" =>
  (Sum.inr (Subtype.mk (layerRealPlace (ℓ := 2) (E := E) b) (Finset.mem_univ _) : arch) : dyadic ⊕ arch)
local notation "S" => orbitDecomposition (F := realBase) dyadic arch i₀
local notation "emb" => orbitEmbedding (F := realBase) dyadic arch i₀
local notation "J" => exceptionalOrbits (F := realBase) dyadic arch
local notation "j₀" => orbitOf (F := realBase) dyadic arch i₀
local notation "labels" => (ZMod (2 ^ b))ˣ × ℤˣ

private abbrev layerLocalCoeff (j : J) := orbitLocalRep (F := realBase) dyadic arch i₀ j
private abbrev layerStab (j : J) := S j
private abbrev layerEmb (j : J) := emb j

variable (z : New.Z2 (galoisClassRep (maximalRealSubfield E) (layerField 2 E b)))
  (p : ∀ j, New.Z2 (layerLocalCoeff (E := E) b j))
  (h : ∀ j, CompatibleClasses (p j) z (subgroupIncl (layerStab (E := E) b j))
    (layerEmb (E := E) b j))

local notation "cone(" q ")" => AssembledModule z S p emb h (layerResidualCoefficient (E := E) b q)
local notation "sq(" q ")" => localGlobalSquare z S p emb h (layerResidualCoefficient (E := E) b q)
local notation "resMod(" q ")" => linearMapDomain (layerResidualCoefficient (E := E) b q)
local notation "word(" θ ")" =>
  (∑ s : G, θ (Subtype.val (layerLabelEquiv (ℓ := 2) b s))⁻¹ • MonoidAlgebra.of ℤ G s)

private theorem inverseClass_kills_layer (q : FinPlace realBase) (θ : labels → ℤ)
    (hm : ∃ hf : Module.Finite A⁻ (A⁻ ⊗[ℤ[G]] cone(q)), haveI := hf
      algebraMap ℤ[G] A⁻ word(θ) ∈ New.Selmer.fitt A⁻ (A⁻ ⊗[ℤ[G]] cone(q))) :
    ∀ t : cone(q), (1 : ℤ_[2]) ⊗ₜ[ℤ] (Submodule.Quotient.mk
      (inverseClassTheta (E := E) b θ • t) : cone(q) ⧸ normImage c (cone(q))) = 0 := by
  obtain ⟨hf, hθ⟩ := hm
  let := hf
  have hmem : algebraMap ℤ[G] A⁻ (inverseClassTheta (E := E) b θ) ∈
      New.Selmer.fitt A⁻ (A⁻ ⊗[ℤ[G]] cone(q)) := by
    let P₀ : ℤ[G] → Prop := fun r ↦ algebraMap ℤ[G] A⁻ r ∈ New.Selmer.fitt A⁻ (A⁻ ⊗[ℤ[G]] cone(q))
    exact Eq.mpr (congrArg P₀ (inverseClassTheta_eq_sum_galois (E := E) b θ)) hθ
  exact minus_tmul_eq_zero_of_mem_fitt ℤ_[2] c (cone(q)) (inverseClassTheta (E := E) b θ) hmem

private theorem localizedAnnihilation_of_layer_fitting_aux
    (hfit : ∀ η : Ideal (𝓞 realBase) →* ℤ, IsRelSymbol 2 E η →
      ∀ (q : FinPlace realBase) (q₀ : labels),
      (q₀.1 : ZMod (2 ^ b)) = (q.q : ZMod (2 ^ b)) → (q₀.2 : ℤ) = η q.asIdeal →
      (∀ r : ℕ, r.Prime → (r : 𝓞 realBase) ∈ q.asIdeal → Module.finrank ℚ realBase + 1 < r) →
      ∀ v : labels → ℂ, (∀ i, IsDirichletValue (classCoeff 2 η b i) 0 (v i)) →
      ∀ θ : labels → ℤ, (∀ i, (θ i : ℂ) = v i - (q.q : ℂ) * v (i * q₀⁻¹)) →
      ∃ hf : Module.Finite A⁻ (A⁻ ⊗[ℤ[G]] cone(q)),
        haveI := hf
        algebraMap ℤ[G] A⁻ word(θ) ∈ New.Selmer.fitt A⁻ (A⁻ ⊗[ℤ[G]] cone(q))) :
    LocalizedAnnihilationStatement 2 E b :=
  localizedAnnihilation_of_layer_cone (E := E) b z p h fun η hη q q₀ hq₁ hq₂ hr v hv θ hθ ↦
    inverseClass_kills_layer b z p h q θ (hfit η hη q q₀ hq₁ hq₂ hr v hv θ hθ)

private abbrev layerLowerTerm (j : J) :=
  (Rep.ind (S j).subtype (Rep.of (Representation.leftRegular ℤ (S j)))).ρ.asModule
private abbrev layerUpperTerm (j : J) :=
  (Rep.ind (S j).subtype (Rep.of (action (p j)))).ρ.asModule
private local instance instUpperBasisLayerLowerAdd : ∀ j, AddCommGroup (layerLowerTerm (E := E) b j) := fun _ ↦ inferInstance
private local instance instUpperBasisLayerLowerMod : ∀ j, Module ℤ[G] (layerLowerTerm (E := E) b j) := fun _ ↦ inferInstance
private local instance instUpperBasisLayerUpperAdd : ∀ j, AddCommGroup (layerUpperTerm b p j) := fun _ ↦ inferInstance
private local instance instUpperBasisLayerUpperMod : ∀ j, Module ℤ[G] (layerUpperTerm b p j) := fun _ ↦ inferInstance

/-- **Dyadic layer upper-basis existence on `erh-18`'s actual CM tower** over
`A⁻ = minusGroupRing ℤ_[2] G c`: eliminates `∃ V : Module.Basis ...` from
`RitterWeissLayerFitting.localizedAnnihilation_of_layer_upperDet` using `Sylow 2 G`
cohomology (`h1_h2_ker_localGlobalSquare_v`), `NakayamaTateProjective`,
`ProjectiveFreeOfGenericRank`, and the Herbrand `ℚ[G]`-isomorphism on `ker d` vs `cone(q)`. -/
theorem nonempty_upperBasis_dyadicLayer (q : FinPlace realBase)
    (hv : Function.Surjective (sq(q)).v)
    [Module.Free ℤ (LinearMap.ker (kernelDifferential (sq(q))))]
    [Module.Finite ℤ (LinearMap.ker (kernelDifferential (sq(q))))]
    (P : Sylow 2 G)
    (h1U : @New.Selmer.H1Vanishes ℤ P.toSubgroup _ _ resMod(q) _
      (restrictSubgroupModule P.toSubgroup resMod(q)))
    (h2U : @New.Selmer.H2Vanishes ℤ P.toSubgroup _ _ resMod(q) _
      (restrictSubgroupModule P.toSubgroup resMod(q)))
    (h1Loc : ∀ (j : J) (r : G) (f : conjImageInS (S j) P.toSubgroup r → _),
      (∀ g h : conjImageInS (S j) P.toSubgroup r,
        f (g * h) = f g + (layerLocalCoeff (E := E) b j) (g : S j) (f h)) →
      ∃ m, ∀ g : conjImageInS (S j) P.toSubgroup r,
        f g = (layerLocalCoeff (E := E) b j) (g : S j) m - m)
    (hordLoc : ∀ (j : J) (r : G) (k : ℤ) (c₀ : conjImageInS (S j) P.toSubgroup r → _),
      (∀ g h : conjImageInS (S j) P.toSubgroup r,
        k • (p j).val ((g : S j), (h : S j)) =
          (layerLocalCoeff (E := E) b j) (g : S j) (c₀ h) - c₀ (g * h) + c₀ g) →
      (Nat.card (conjImageInS (S j) P.toSubgroup r) : ℤ) ∣ k)
    (hgenLoc : ∀ (j : J) (r : G)
      (u₀ : conjImageInS (S j) P.toSubgroup r × conjImageInS (S j) P.toSubgroup r → _),
      (∀ g h k : conjImageInS (S j) P.toSubgroup r,
        (layerLocalCoeff (E := E) b j) (g : S j) (u₀ (h, k)) - u₀ (g * h, k) +
          u₀ (g, h * k) - u₀ (g, h) = 0) →
      ∃ (k : ℤ) (c₀ : conjImageInS (S j) P.toSubgroup r → _),
        ∀ g h : conjImageInS (S j) P.toSubgroup r,
          u₀ (g, h) = k • (p j).val ((g : S j), (h : S j)) +
            ((layerLocalCoeff (E := E) b j) (g : S j) (c₀ h) - c₀ (g * h) + c₀ g))
    (h1Glob : ∀ f : P.toSubgroup → _,
      (∀ g h : P.toSubgroup, f (g * h) = f g + (galoisClassRep realBase H) (g : G) (f h)) →
      ∃ m, ∀ g : P.toSubgroup, f g = (galoisClassRep realBase H) (g : G) m - m)
    (hordGlob : ∀ (k : ℤ) (c₀ : P.toSubgroup → _),
      (∀ g h : P.toSubgroup, k • z.val ((g : G), (h : G)) =
        (galoisClassRep realBase H) (g : G) (c₀ h) - c₀ (g * h) + c₀ g) →
      (Nat.card P.toSubgroup : ℤ) ∣ k)
    (htnGlob : ∀ m, (∀ g : P.toSubgroup, (galoisClassRep realBase H) (g : G) m = m) →
      ∃ (a : P.toSubgroup → ℤ) (m₁ : _),
        m = (∑ g : P.toSubgroup, (galoisClassRep realBase H) (g : G) m₁) +
          ∑ h : P.toSubgroup, a h • ∑ g : P.toSubgroup, z.val ((g : G), (h : G)))
    (eℚ : (ℚ[G] ⊗[ℤ[G]] LinearMap.ker (kernelDifferential (sq(q)))) ≃ₗ[ℚ[G]]
      (ℚ[G] ⊗[ℤ[G]] cone(q))) :
    Nonempty (Module.Basis {j : J // j ≠ j₀} A⁻ (A⁻ ⊗[ℤ[G]] LinearMap.ker (sq(q)).v)) := by
  have _ : CharP (IsLocalRing.ResidueField ℤ_[2]) 2 := charP_residueField_padicInt 2
  exact nonempty_upperBasis_localGlobalSquare (O := ℤ_[2]) (A := A⁻) (ℓ := 2) (fun _ ↦ rfl)
    z S p emb h (layerResidualCoefficient (E := E) b q) j₀ hv P h1U h2U
    h1Loc hordLoc hgenLoc h1Glob hordGlob htnGlob eℚ

private abbrev layerLocalCarrier (j : J) :=
  Additive (localFactor (orbitPlace (F := realBase) dyadic arch i₀ j))

/-- **Single-place Fitting membership on the dyadic CM layer directly from Sylow-2 cohomology,
Herbrand rational rank, and the basis-independent determinant divisibility** (analogous to
`RitterWeissLayerFitting.layer_fitting_of_upperDet`, with **ZERO** `V : Module.Basis ...`
assumption!). -/
theorem layer_fitting_of_cohomology_and_det (q : FinPlace realBase) (θ : labels → ℤ)
    (hv : Function.Surjective (sq(q)).v)
    [Module.Free ℤ (LinearMap.ker (kernelDifferential (sq(q))))]
    [Module.Finite ℤ (LinearMap.ker (kernelDifferential (sq(q))))]
    (P : Sylow 2 G)
    (h1U : @New.Selmer.H1Vanishes ℤ P.toSubgroup _ _ resMod(q) _
      (restrictSubgroupModule P.toSubgroup resMod(q)))
    (h2U : @New.Selmer.H2Vanishes ℤ P.toSubgroup _ _ resMod(q) _
      (restrictSubgroupModule P.toSubgroup resMod(q)))
    (h1Loc : ∀ (j : J) (r : G)
      (f : conjImageInS (S j) P.toSubgroup r → layerLocalCarrier (E := E) b j),
      (∀ g h : conjImageInS (S j) P.toSubgroup r,
        f (g * h) = f g + (layerLocalCoeff (E := E) b j) (g : S j) (f h)) →
      ∃ m, ∀ g : conjImageInS (S j) P.toSubgroup r,
        f g = (layerLocalCoeff (E := E) b j) (g : S j) m - m)
    (hordLoc : ∀ (j : J) (r : G) (k : ℤ)
      (c₀ : conjImageInS (S j) P.toSubgroup r → layerLocalCarrier (E := E) b j),
      (∀ g h : conjImageInS (S j) P.toSubgroup r,
        k • (p j).val ((g : S j), (h : S j)) =
          (layerLocalCoeff (E := E) b j) (g : S j) (c₀ h) - c₀ (g * h) + c₀ g) →
      (Nat.card (conjImageInS (S j) P.toSubgroup r) : ℤ) ∣ k)
    (hgenLoc : ∀ (j : J) (r : G)
      (u₀ : conjImageInS (S j) P.toSubgroup r × conjImageInS (S j) P.toSubgroup r →
        layerLocalCarrier (E := E) b j),
      (∀ g h k : conjImageInS (S j) P.toSubgroup r,
        (layerLocalCoeff (E := E) b j) (g : S j) (u₀ (h, k)) - u₀ (g * h, k) +
          u₀ (g, h * k) - u₀ (g, h) = 0) →
      ∃ (k : ℤ) (c₀ : conjImageInS (S j) P.toSubgroup r → layerLocalCarrier (E := E) b j),
        ∀ g h : conjImageInS (S j) P.toSubgroup r,
          u₀ (g, h) = k • (p j).val ((g : S j), (h : S j)) +
            ((layerLocalCoeff (E := E) b j) (g : S j) (c₀ h) - c₀ (g * h) + c₀ g))
    (h1Glob : ∀ f : P.toSubgroup → Additive (IdeleClassGroup (𝓞 H) H),
      (∀ g h : P.toSubgroup, f (g * h) = f g + (galoisClassRep realBase H) (g : G) (f h)) →
      ∃ m, ∀ g : P.toSubgroup, f g = (galoisClassRep realBase H) (g : G) m - m)
    (hordGlob : ∀ (k : ℤ) (c₀ : P.toSubgroup → Additive (IdeleClassGroup (𝓞 H) H)),
      (∀ g h : P.toSubgroup, k • z.val ((g : G), (h : G)) =
        (galoisClassRep realBase H) (g : G) (c₀ h) - c₀ (g * h) + c₀ g) →
      (Nat.card P.toSubgroup : ℤ) ∣ k)
    (htnGlob : ∀ m : Additive (IdeleClassGroup (𝓞 H) H),
      (∀ g : P.toSubgroup, (galoisClassRep realBase H) (g : G) m = m) →
      ∃ (a : P.toSubgroup → ℤ) (m₁ : Additive (IdeleClassGroup (𝓞 H) H)),
        m = (∑ g : P.toSubgroup, (galoisClassRep realBase H) (g : G) m₁) +
          ∑ h : P.toSubgroup, a h • ∑ g : P.toSubgroup, z.val ((g : G), (h : G)))
    (eℚ : (ℚ[G] ⊗[ℤ[G]] LinearMap.ker (kernelDifferential (sq(q)))) ≃ₗ[ℚ[G]]
      (ℚ[G] ⊗[ℤ[G]] cone(q)))
    (hdet : ∀ V : Module.Basis {j : J // j ≠ j₀} A⁻ (A⁻ ⊗[ℤ[G]] LinearMap.ker (sq(q)).v),
      let B := lowerKernelBasis z S p emb h (layerResidualCoefficient (E := E) b q) j₀
      (toMatrix V (B.baseChange A⁻) ((kernelDifferential (sq(q))).baseChange A⁻)).det ∣
        algebraMap ℤ[G] A⁻ word(θ)) :
    ∃ hf : Module.Finite A⁻ (A⁻ ⊗[ℤ[G]] cone(q)),
      haveI := hf
      algebraMap ℤ[G] A⁻ word(θ) ∈ New.Selmer.fitt A⁻ (A⁻ ⊗[ℤ[G]] cone(q)) := by
  obtain ⟨V⟩ := nonempty_upperBasis_dyadicLayer b z p h q hv P h1U h2U
    h1Loc hordLoc hgenLoc h1Glob hordGlob htnGlob eℚ
  let u := layerResidualCoefficient (E := E) b q
  let B := lowerKernelBasis z S p emb h u j₀
  let : Module.Finite ℤ[G] (LinearMap.ker (sq(q)).b) := Module.Finite.of_basis B
  let : Module.Finite ℤ[G] (cone(q)) :=
    Module.Finite.of_surjective (fromKernelCokernel (sq(q))) (fromKernelCokernel_surjective (sq(q)) hv)
  refine ⟨inferInstance, ?_⟩
  rw [fitt_nabla_baseChange_of_upperBasis z S p emb h u A⁻ j₀ hv V, Ideal.mem_span_singleton]
  exact hdet V

/-- **Dyadic Brumer–Stark annihilation (`LocalizedAnnihilationStatement 2 E b`) directly from
Sylow-2 cohomology, Herbrand rational rank, and the basis-independent determinant divisibility**
(consuming `RitterWeissLayerFitting.localizedAnnihilation_of_layer_cone` +
`RitterWeissLowerKernel.fitt_nabla_baseChange_of_upperBasis` with **ZERO**
`∃ V : Module.Basis ...` assumption!). -/
theorem localizedAnnihilation_of_layer_cohomology_and_det
    (P : Sylow 2 G)
    (h1Loc : ∀ (j : J) (r : G)
      (f : conjImageInS (S j) P.toSubgroup r → layerLocalCarrier (E := E) b j),
      (∀ g h : conjImageInS (S j) P.toSubgroup r,
        f (g * h) = f g + (layerLocalCoeff (E := E) b j) (g : S j) (f h)) →
      ∃ m, ∀ g : conjImageInS (S j) P.toSubgroup r,
        f g = (layerLocalCoeff (E := E) b j) (g : S j) m - m)
    (hordLoc : ∀ (j : J) (r : G) (k : ℤ)
      (c₀ : conjImageInS (S j) P.toSubgroup r → layerLocalCarrier (E := E) b j),
      (∀ g h : conjImageInS (S j) P.toSubgroup r,
        k • (p j).val ((g : S j), (h : S j)) =
          (layerLocalCoeff (E := E) b j) (g : S j) (c₀ h) - c₀ (g * h) + c₀ g) →
      (Nat.card (conjImageInS (S j) P.toSubgroup r) : ℤ) ∣ k)
    (hgenLoc : ∀ (j : J) (r : G)
      (u₀ : conjImageInS (S j) P.toSubgroup r × conjImageInS (S j) P.toSubgroup r →
        layerLocalCarrier (E := E) b j),
      (∀ g h k : conjImageInS (S j) P.toSubgroup r,
        (layerLocalCoeff (E := E) b j) (g : S j) (u₀ (h, k)) - u₀ (g * h, k) +
          u₀ (g, h * k) - u₀ (g, h) = 0) →
      ∃ (k : ℤ) (c₀ : conjImageInS (S j) P.toSubgroup r → layerLocalCarrier (E := E) b j),
        ∀ g h : conjImageInS (S j) P.toSubgroup r,
          u₀ (g, h) = k • (p j).val ((g : S j), (h : S j)) +
            ((layerLocalCoeff (E := E) b j) (g : S j) (c₀ h) - c₀ (g * h) + c₀ g))
    (h1Glob : ∀ f : P.toSubgroup → Additive (IdeleClassGroup (𝓞 H) H),
      (∀ g h : P.toSubgroup, f (g * h) = f g + (galoisClassRep realBase H) (g : G) (f h)) →
      ∃ m, ∀ g : P.toSubgroup, f g = (galoisClassRep realBase H) (g : G) m - m)
    (hordGlob : ∀ (k : ℤ) (c₀ : P.toSubgroup → Additive (IdeleClassGroup (𝓞 H) H)),
      (∀ g h : P.toSubgroup, k • z.val ((g : G), (h : G)) =
        (galoisClassRep realBase H) (g : G) (c₀ h) - c₀ (g * h) + c₀ g) →
      (Nat.card P.toSubgroup : ℤ) ∣ k)
    (htnGlob : ∀ m : Additive (IdeleClassGroup (𝓞 H) H),
      (∀ g : P.toSubgroup, (galoisClassRep realBase H) (g : G) m = m) →
      ∃ (a : P.toSubgroup → ℤ) (m₁ : Additive (IdeleClassGroup (𝓞 H) H)),
        m = (∑ g : P.toSubgroup, (galoisClassRep realBase H) (g : G) m₁) +
          ∑ h : P.toSubgroup, a h • ∑ g : P.toSubgroup, z.val ((g : G), (h : G)))
    (hplace : ∀ η : Ideal (𝓞 realBase) →* ℤ, IsRelSymbol 2 E η →
      ∀ (q : FinPlace realBase) (q₀ : labels),
      (q₀.1 : ZMod (2 ^ b)) = (q.q : ZMod (2 ^ b)) → (q₀.2 : ℤ) = η q.asIdeal →
      (∀ r : ℕ, r.Prime → (r : 𝓞 realBase) ∈ q.asIdeal → Module.finrank ℚ realBase + 1 < r) →
      ∀ v : labels → ℂ, (∀ i, IsDirichletValue (classCoeff 2 η b i) 0 (v i)) →
      ∀ θ : labels → ℤ, (∀ i, (θ i : ℂ) = v i - (q.q : ℂ) * v (i * q₀⁻¹)) →
      Function.Surjective (sq(q)).v ∧
      Module.Free ℤ (LinearMap.ker (kernelDifferential (sq(q)))) ∧
      Module.Finite ℤ (LinearMap.ker (kernelDifferential (sq(q)))) ∧
      @New.Selmer.H1Vanishes ℤ P.toSubgroup _ _ resMod(q) _
        (restrictSubgroupModule P.toSubgroup resMod(q)) ∧
      @New.Selmer.H2Vanishes ℤ P.toSubgroup _ _ resMod(q) _
        (restrictSubgroupModule P.toSubgroup resMod(q)) ∧
      Nonempty ((ℚ[G] ⊗[ℤ[G]] LinearMap.ker (kernelDifferential (sq(q)))) ≃ₗ[ℚ[G]]
        (ℚ[G] ⊗[ℤ[G]] cone(q))) ∧
      (∀ V : Module.Basis {j : J // j ≠ j₀} A⁻ (A⁻ ⊗[ℤ[G]] LinearMap.ker (sq(q)).v),
        let B := lowerKernelBasis z S p emb h (layerResidualCoefficient (E := E) b q) j₀
        (toMatrix V (B.baseChange A⁻) ((kernelDifferential (sq(q))).baseChange A⁻)).det ∣
          algebraMap ℤ[G] A⁻ word(θ))) :
    LocalizedAnnihilationStatement 2 E b := by
  apply localizedAnnihilation_of_layer_fitting_aux b z p h
  intro η hη q q₀ h₁ h₂ hr v hval θ hθ
  obtain ⟨hv, hfree, hfin, h1U, h2U, ⟨eℚ⟩, hdet⟩ := hplace η hη q q₀ h₁ h₂ hr v hval θ hθ
  have _ := hfree
  have _ := hfin
  exact layer_fitting_of_cohomology_and_det b z p h q θ hv P h1U h2U
    h1Loc hordLoc hgenLoc h1Glob hordGlob htnGlob eℚ hdet

end DyadicLayerEndpoint

end New.OddPart.RitterWeiss.Tate
