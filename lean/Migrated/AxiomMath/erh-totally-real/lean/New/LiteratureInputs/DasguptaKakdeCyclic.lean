import New.LiteratureInputs.DasguptaKakdeLiteral
import New.LiteratureInputs.FullDualTensor
import New.Congruences.FirstOrder.RibetLayerMinusIndex
import New.Congruences.BrumerStark.PadicNormIndexH5

/-! # The DK ray-class Fitting relation in the actual cyclic presentation

For an odd coefficient prime, antisymmetrization maps the full contragredient
dual onto the scalar-extended anti-invariant dual. On anti-invariant integral
characters the composite is multiplication by two. -/

noncomputable section
namespace ERH.LiteratureInputs
open New New.OddPart New.OddPart.SelmerLayer New.BrumerStark NumberField
open New.OddPart.RitterWeiss.Tate
open scoped MonoidAlgebra TensorProduct

variable {ℓ b : ℕ} [ThePrime ℓ] {E : Type} [Field E] [NumberField E]
  [IsCMField E] [Algebra E Ω]
attribute [local instance] layerBaseAlgebra ribetLayerCommGroup
local notation "GalH" => RibetLayerGroup ℓ E b
local notation "conjH" => layerConjugation ℓ E b
local notation "Cyc" => MonoidHom.range (cyclotomicCharMod (Γ := Gal(Ω/E)) Ω (ℓ ^ b))
local notation "A" => ℤ[GalH]
local notation "B" => ℤ_[ℓ][Cyc]
local notation "σ" => layerMinusSpecialization ℓ E b

variable (q : FinPlace (maximalRealSubfield E))
local notation "V" => DKRayDual (ℓ := ℓ) (b := b) q
local notation "ρ" => dkRayDualRepresentation (ℓ := ℓ) (b := b) q
local notation "ι" => dkRayDualIdelicEquiv (ℓ := ℓ) (b := b) q
local notation "M" => layerRayPontryaginMinus (ℓ := ℓ) (b := b) q
local notation "τ" => fullRayDualCyclicRepresentation (ℓ := ℓ) (b := b) q
local notation "T" => fullRayDualTensorRepresentation (ℓ := ℓ) (b := b) q ℤ_[ℓ]
local notation "cR" => MulEquiv.toAdditive (starRayClassAut b (empty_stable_twist b 1 true)
  (layerPlacesAbove_stable_twist b 1 true q))

private theorem conj_read (f : V) (x) : ι (ρ conjH f) x = ι f (cR x) :=
  dkRayDualIdelicEquiv_apply_inverse q conjH 1 true
    (mul_eq_one_iff_eq_inv.mp (layerConj_sq b)) f x

private theorem twice_conj (f : V) : ρ conjH (ρ conjH f) = f := by
  change (ρ conjH * ρ conjH) f = f
  rw [← map_mul, layerConj_sq, map_one]
  rfl

/-- Transport the integral difference of a character and its conjugate. -/
private def antisym : V →+ M where
  toFun f := ⟨ι (f - ρ conjH f), by
    apply AddMonoidHom.ext
    intro x
    change ι (f - ρ conjH f) (cR x) = -(ι (f - ρ conjH f) x)
    rw [← conj_read, map_sub, twice_conj, ← neg_sub, map_neg]
    rfl⟩
  map_zero' := Subtype.ext (by simp)
  map_add' f g := Subtype.ext (by simp [add_sub_add_comm])

private theorem antisym_include (f : M) : antisym q ((ι).symm f.val) = f + f := by
  apply Subtype.ext
  apply AddMonoidHom.ext
  intro x
  change ι ((ι).symm f.val - ρ conjH ((ι).symm f.val)) x = f.val x + f.val x
  rw [map_sub, AddMonoidHom.sub_apply, conj_read, AddEquiv.apply_symm_apply]
  have hf : f.val (cR x) = -f.val x := DFunLike.congr_fun f.property x
  rw [hf, sub_neg_eq_add]

private theorem antisym_conj (f : V) : antisym q (ρ conjH f) = -antisym q f := by
  apply Subtype.ext
  change ι (ρ conjH f - ρ conjH (ρ conjH f)) = -ι (f - ρ conjH f)
  rw [twice_conj, ← neg_sub, map_neg]

private theorem antisym_cyclic (g : Gal(Ω/E)) (f : V) :
    antisym q (ρ (layerAction b g false) f) =
      τ (ERHLiteratureInputs.layerCyclicClass (b := b) g) (antisym q f) := by
  let a : GalH := layerAction b g false
  have comm : ρ conjH (ρ a f) = ρ a (ρ conjH f) := by
    change (ρ conjH * ρ a) f = (ρ a * ρ conjH) f
    rw [← map_mul, mul_comm conjH a, map_mul]
  apply Subtype.ext
  change ι (ρ a f - ρ conjH (ρ a f)) = _
  rw [comm, ← map_sub]
  have act := dkRayDualIdelicEquiv_cyclic q g (antisym q f)
  change ι (ρ a ((ι).symm (ι (f - ρ conjH f)))) = _ at act
  rwa [AddEquiv.symm_apply_apply] at act

private local instance : Algebra A B := (σ).toAlgebra
private local instance : Module A (T).asModule := Module.compHom (T).asModule σ
private local instance : IsScalarTower A B (T).asModule :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

private def oneTensor : M →+ (T).asModule :=
  (T).asModuleEquiv.symm.toAddMonoidHom.comp ((TensorProduct.mk ℤ ℤ_[ℓ] M 1).toAddMonoidHom)

private def sendChar : V →+ (T).asModule := (oneTensor q).comp (antisym q)

private theorem send_false (g : Gal(Ω/E)) (f : V) :
    sendChar q (ρ (layerAction b g false) f) =
      σ (MonoidAlgebra.of ℤ GalH (layerAction b g false)) • sendChar q f := by
  have hb : σ (MonoidAlgebra.of ℤ GalH (layerAction b g false)) =
      MonoidAlgebra.of ℤ_[ℓ] Cyc (ERHLiteratureInputs.layerCyclicClass (b := b) g) := by
    rw [LayerRibetDatum.layerMinusSpecialization_of, layerOverCM_action, layerLabelEquiv_apply]
    rfl
  rw [hb]
  change (T).asModuleEquiv.symm (1 ⊗ₜ[ℤ] antisym q (ρ (layerAction b g false) f)) =
    _ • (T).asModuleEquiv.symm (1 ⊗ₜ[ℤ] antisym q f)
  rw [← Representation.asModuleEquiv_symm_map_rho, antisym_cyclic]
  rfl

private theorem send_basis (g : GalH) (f : V) :
    sendChar q (ρ g f) = σ (MonoidAlgebra.of ℤ GalH g) • sendChar q f := by
  obtain ⟨a, ε, rfl⟩ := exists_layerAction b g
  cases ε with
  | false => exact send_false q a f
  | true =>
    let t : GalH := layerAction b a false
    let basis := MonoidAlgebra.of ℤ GalH
    have hr : σ (basis (conjH * t)) = -σ (basis t) := by
      rw [map_mul basis conjH t, map_mul σ (basis conjH) (basis t)]
      change σ (MonoidAlgebra.of ℤ GalH conjH) * σ (basis t) = _
      rw [layerMinusSpecialization_conj, neg_one_mul]
    have hm : sendChar q (ρ conjH (ρ t f)) = -sendChar q (ρ t f) :=
      (congrArg (oneTensor q) (antisym_conj q (ρ t f))).trans
        ((oneTensor q).map_neg (antisym q (ρ t f)))
    calc
      sendChar q (ρ (layerAction b a true) f) = sendChar q (ρ conjH (ρ t f)) :=
        congrArg (sendChar q) (DFunLike.congr_fun (map_mul ρ conjH t) f)
      _ = -sendChar q (ρ t f) := hm
      _ = -(σ (basis t) • sendChar q f) := congrArg Neg.neg (send_false q a f)
      _ = σ (basis (layerAction b a true)) • sendChar q f :=
        (neg_smul (σ (basis t)) (sendChar q f)).symm.trans
          (congrArg (fun r : B ↦ r • sendChar q f) hr.symm)

private def sendLinear : (ρ).asModule →ₗ[A] (T).asModule where
  toAddHom := ((sendChar q).comp (ρ).asModuleEquiv.toAddMonoidHom).toAddHom
  map_smul' r x := by
    change sendChar q ((ρ).asModuleEquiv (r • x)) = σ r • sendChar q ((ρ).asModuleEquiv x)
    induction r using MonoidAlgebra.induction_on with
    | of g =>
      have h := (ρ).asModuleEquiv_symm_map_rho g ((ρ).asModuleEquiv x)
      rw [LinearEquiv.symm_apply_apply] at h
      rw [← h, LinearEquiv.apply_symm_apply]
      exact send_basis q g _
    | add r s hr hs => simp only [add_smul, map_add, hr, hs]
    | smul n r hr => simp only [smul_assoc, map_zsmul, hr]

private theorem twoUnit [Fact (ℓ ≠ 2)] : IsUnit (2 : ℤ_[ℓ]) := by
  exact PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2
    ((Nat.coprime_primes (Fact.out : ℓ.Prime) Nat.prime_two).2 (Fact.out : ℓ ≠ 2)))

private theorem send_onto [Fact (ℓ ≠ 2)] :
    Function.Surjective ((sendLinear (ℓ := ℓ) (b := b) q).liftBaseChange B) := by
  let L := sendLinear (ℓ := ℓ) (b := b) q
  let H := L.liftBaseChange B
  let N := (LinearMap.range H).restrictScalars ℤ_[ℓ]
  have pure (x : M) : oneTensor q x ∈ N := by
    let f := (ρ).asModuleEquiv.symm ((ι).symm x.val)
    have hx : antisym q ((ρ).asModuleEquiv f) = x + x := antisym_include q x
    have twice : H (1 ⊗ₜ[A] f) = (2 : ℤ_[ℓ]) • oneTensor q x :=
      (LinearMap.liftBaseChange_one_tmul B L f).trans <|
        ((congrArg (oneTensor q) hx).trans ((oneTensor q).map_add x x)).trans
          (two_smul ℤ_[ℓ] (oneTensor q x)).symm
    exact (N.smul_mem_iff_of_isUnit (twoUnit (ℓ := ℓ))).mp ⟨_, twice⟩
  intro z
  change z ∈ N
  obtain ⟨t,rfl⟩ := (T).asModuleEquiv.symm.surjective z
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => exact ((T).asModuleEquiv.symm.map_add x y).symm ▸ N.add_mem hx hy
  | tmul a x =>
    have eqn : (T).asModuleEquiv.symm (a ⊗ₜ[ℤ] x) = a • oneTensor q x :=
      (congrArg (T).asModuleEquiv.symm (TensorProduct.tmul_eq_smul_one_tmul a x)).trans
        ((T).asModuleEquiv.symm.map_smul a (1 ⊗ₜ[ℤ] x))
    exact eqn.symm ▸ N.smul_mem a (pure x)

local notation "K" => Localization.Away (2 : ℤ)
local notation "R" => minusGroupRing K GalH conjH
local notation "Rℓ" => minusGroupRing ℤ_[ℓ] GalH conjH
private local instance : Algebra A R := minusScalarAlgebra K conjH
private local instance : Algebra A Rℓ := minusScalarAlgebra ℤ_[ℓ] conjH

private def coefficientMap [Fact (ℓ ≠ 2)] : K →+* ℤ_[ℓ] :=
  IsLocalization.Away.lift (2 : ℤ) (g := Int.castRingHom ℤ_[ℓ]) (by simpa using (twoUnit (ℓ := ℓ)))

private theorem change_minus_coefficients {J O P : Type} [CommGroup J] [CommRing O] [CommRing P]
    (φ : O →+* P) (c : J) (x : ℤ[J]) :
    letI : Algebra ℤ[J] (minusGroupRing O J c) := minusScalarAlgebra O c
    letI : Algebra ℤ[J] (minusGroupRing P J c) := minusScalarAlgebra P c
    minusGroupRingMap φ c (algebraMap ℤ[J] (minusGroupRing O J c) x) =
      algebraMap ℤ[J] (minusGroupRing P J c) x := by
  let : Algebra ℤ[J] (minusGroupRing O J c) := minusScalarAlgebra O c
  let : Algebra ℤ[J] (minusGroupRing P J c) := minusScalarAlgebra P c
  change Ideal.Quotient.mk _ (MonoidAlgebra.mapRingHom J φ
    ((MonoidAlgebra.mapAlgHom J (Algebra.ofId ℤ O)).toRingHom x)) =
    Ideal.Quotient.mk _ ((MonoidAlgebra.mapAlgHom J (Algebra.ofId ℤ P)).toRingHom x)
  congr 1
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add r s hr hs => simp only [map_add, hr, hs]
  | single g n => simp

private theorem change_coeff [Fact (ℓ ≠ 2)] (x : A) :
    minusGroupRingMap (coefficientMap (ℓ := ℓ)) conjH (algebraMap A R x) =
      algebraMap A Rℓ x :=
  change_minus_coefficients coefficientMap conjH x

/-- The odd DK relation on the full arithmetic dual implies the required
Fitting relation on the actual cyclic action of the marked stage. -/
theorem dk13_fullRayDualCyclicFitting [Fact (ℓ ≠ 2)] [HasUnitSubStar E]
    (D : LayerRibetDatum (p := ℓ) (E := E) (b := b)) (h : DK13LayerStatement D) :
    New.Selmer.evalGen ℤ_[ℓ] D.generator D.polynomial ∈
      New.Selmer.fitt B (FullDualTensorModule (b := b) D.q ℤ_[ℓ]) := by
  let V₀ := (dkRayDualRepresentation (ℓ := ℓ) (b := b) D.q).asModule
  let : Finite (DKRayClass (ℓ := ℓ) (b := b) D.q) :=
    finite_brumerStark_rayClassGroup (finite_layerPlacesAbove b D.q)
  let : Finite V₀ := Finite.of_equiv _ (dkRayDualRepresentation D.q).asModuleEquiv.toEquiv.symm
  let : Module.Finite A V₀ := Module.Finite.of_finite
  let w := groupRingInvolution ℤ GalH (dkClassWord D)
  let e := minusGroupRingLayerEquivCyc (ℓ := ℓ) (E := E) ℤ_[ℓ] b
  let u := e.toRingHom.comp (minusGroupRingMap coefficientMap conjH)
  have compat (a : A) : u (algebraMap A R a) = σ a :=
    (congrArg e (change_coeff a)).trans (LayerRibetDatum.minusEquiv_specialization a)
  change algebraMap A R w ∈ New.Selmer.fitt R (R ⊗[A] V₀) at h
  rw [New.Selmer.fitt_baseChange] at h
  have mem := Ideal.mem_map_of_mem u h
  rw [Ideal.map_map, show u.comp (algebraMap A R) = algebraMap A B from RingHom.ext compat,
    ← New.Selmer.fitt_baseChange, compat] at mem
  have eqword : σ w = New.Selmer.evalGen ℤ_[ℓ] D.generator D.polynomial :=
    (LayerRibetDatum.minusEquiv_specialization w).symm.trans (dkClassWord_full_depletion D).2
  rw [← eqword]
  exact New.Selmer.fitt_le_of_surjective _ (send_onto (ℓ := ℓ) (b := b) D.q) mem

end ERH.LiteratureInputs
