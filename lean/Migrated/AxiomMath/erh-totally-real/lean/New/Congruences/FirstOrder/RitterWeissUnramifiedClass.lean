import New.Congruences.FirstOrder.RitterWeissAuxiliaryFrobenius
import New.Congruences.FirstOrder.RitterWeissAuxiliaryValuation
import New.Congruences.FirstOrder.RitterWeissCyclicValuation
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification

/-! # The unramified Frobenius–uniformizer class

Take a uniformizer in the base number field. Its image in the completion
upstairs is fixed by the place stabilizer and has order one at an unramified
place. Pair it with the character of arithmetic Frobenius to obtain an
explicit local cocycle, and compute its valuation for its entire class.
-/

noncomputable section

namespace New.OddPart.RitterWeiss.Tate

open LinearMap NumberField GroundTheory.Global.AdeleBaseChange
open scoped DiscreteCoefficients NumberField.AdeleRing

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  [Algebra F K] (w : FinPlace K)
local notation "D" => MulAction.stabilizer (K ≃ₐ[F] K) (Sum.inl w : RWPlace K)
local notation "ρ" => localRep (K := K) (F := F) (Sum.inl w)
private local instance : Fintype (D) := Fintype.ofFinite _

private def baseUnitAt (x : Fˣ) : (LocField w)ˣ :=
  Units.map ((algebraMap K (LocField w)).comp (algebraMap F K)).toMonoidHom x

omit [NumberField F] in
private theorem conjugate_baseUnitAt (s : D) (x : Fˣ) :
    conjugateUnit s.val (.inl w) (.inl w) (baseUnitAt w x) = baseUnitAt w x := by
  let a := baseUnitAt w x
  let y : (LocField w)ˣ := conjugateUnit s.val (.inl w) (.inl w) a
  have hfix : s.val⁻¹ • w = w := Sum.inl.inj s⁻¹.property
  have hp : w.comap s.val.toRingHom = w := (comapPrime_eq_inv_smul s.val w).trans hfix
  have h := congrArg (finitePart K)
    (placeIdele_conjugateUnit s.val (w := .inl w) (v := .inl w) s.property a)
  have h' := congrArg (fun t : (𝔸f K)ˣ ↦ t.val w)
    (h.trans (finitePart_smul s.val (placeIdele (.inl w) a)))
  change (locIdele w y).val w = (finiteTransport s.val (locIdele w a)).val w at h'
  apply Units.ext
  change y.val = a.val
  calc
    y.val = (locIdele w y).val w := (locIdele_apply_self w y).symm
    _ = locMap s.val.toRingHom hp ((locIdele w a).val w) := h'.trans (adeleMap_apply _ hp _)
    _ = a.val := by
      rw [locIdele_apply_self]
      change locMap _ _ (algebraMap K (LocField w) (algebraMap F K x.val)) = _
      rw [locMap_algebraMap]
      exact congrArg (algebraMap K (LocField w)) (s.val.commutes x.val)

/-- A uniformizer of the base field, embedded into the invariants of the local multiplicative group. -/
def baseUniformizerInvariant : (ρ).invariants :=
  let v := w.below F
  let x := Units.mk0 (v.valuation_exists_uniformizer F).choose (v.valuation_uniformizer_ne_zero F)
  ⟨Additive.ofMul (baseUnitAt w x), fun s ↦ congrArg Additive.ofMul (conjugate_baseUnitAt w s x)⟩

theorem localOrder_baseUniformizer (hw : Algebra.IsUnramifiedAt (𝓞 F) w.asIdeal) :
    localOrder w (baseUniformizerInvariant (F := F) w).val = 1 := by
  let v := w.below F
  have : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  let x := (v.valuation_exists_uniformizer F).choose
  change -WithZero.log (Valued.v (algebraMap K (LocField w) (algebraMap F K x))) = 1
  rw [v_algebraMap_eq_valuation, ← v.valuation_liesOver K w x,
    Ideal.ramificationIdx_eq_one_of_isUnramifiedAt, pow_one,
    (v.valuation_exists_uniformizer F).choose_spec, WithZero.log_exp, neg_neg]

variable [IsGalois F K] (hw : Algebra.IsUnramifiedAt (𝓞 F) w.asIdeal)
local notation "χ" => generatorCharacter (auxiliaryFrobenius w hw) (mem_zpowers_auxiliaryFrobenius w hw)

/-- The carry cocycle of arithmetic Frobenius times an invariant base uniformizer. -/
def unramifiedLocalCocycle : New.Z2 (ρ) :=
  ⟨_, New.carry_smul_mem_Z2 (ρ) (χ) (baseUniformizerInvariant (F := F) w)⟩

theorem unramifiedLocalCocycle_class :
    (Submodule.Quotient.mk (unramifiedLocalCocycle w hw) : New.H2 (ρ)) =
      New.cyclicClass (ρ) (χ) (baseUniformizerInvariant (F := F) w) := rfl

/-- The normalized valuation class for every local representative of the
Frobenius–uniformizer class. -/
theorem valuationClass_of_unramifiedLocalClass (t : New.Z2 (ρ))
    (ht : (Submodule.Quotient.mk t : New.H2 (ρ)) = New.cyclicClass (ρ) (χ)
      (baseUniformizerInvariant (F := F) w)) :
    (Submodule.Quotient.mk (valuationCocycle (F := F) w t) :
      New.H2 (Representation.trivial ℤ (D) ℤ)) =
      New.cyclicClass _ (χ) ⟨1, fun _ ↦ rfl⟩ := by
  let u := localOrderMap (F := F) w
  let π := baseUniformizerInvariant (F := F) w
  let m : New.H2 (ρ) →ₗ[ℤ] New.H2 (Representation.trivial ℤ (D) ℤ) :=
    New.pairMapH2 (ContinuousMonoidHom.id (D)) u.toLinearMap u.isIntertwining
  change m (Submodule.Quotient.mk t) = _
  rw [ht]
  apply congrArg (Quotient.mk _)
  apply Subtype.ext
  funext a
  change u (((χ).val a.1).carry ((χ).val a.2) • π.val) = ((χ).val a.1).carry ((χ).val a.2) • (1 : ℤ)
  rw [map_zsmul, show u π.val = 1 from localOrder_baseUniformizer w hw]

end New.OddPart.RitterWeiss.Tate
