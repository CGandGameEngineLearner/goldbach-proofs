import New.Congruences.FirstOrder.RitterWeissLayerGroup

/-! # The integral minus specialization of the arithmetic layer group

The signs in a layer label act twice. They correct the cyclotomic exponent
to an element over E and supply the sign of the corresponding basis vector.
Thus complex conjugation acts by minus one, including at depth zero. -/

noncomputable section

namespace New.OddPart.SelmerLayer

open New NumberField New.Selmer New.OddPart.RitterWeiss.Tate
open scoped MonoidAlgebra

variable (p : ℕ) [ThePrime p] (E : Type) [Field E] [NumberField E] [IsCMField E] [Algebra E Ω] (b : ℕ)

attribute [local instance] layerBaseAlgebra

/-- The actual finite layer over the maximal real subfield. -/
abbrev RibetLayerGroup := layerField p E b ≃ₐ[maximalRealSubfield E] layerField p E b

/-- The abelian group law on these arithmetic automorphisms. -/
abbrev ribetLayerCommGroup : CommGroup (RibetLayerGroup p E b) :=
  { (inferInstance : Group (RibetLayerGroup p E b)) with
    mul_comm := fun x y ↦ (layerLabelEquiv b).injective (by simp [mul_comm]) }

attribute [local instance] ribetLayerCommGroup
local notation "G" => RibetLayerGroup p E b
local notation "cyc" => cyclotomicCharMod (Γ := Gal(Ω/E)) Ω (p ^ b)
local notation "Γ" => MonoidHom.range cyc
local notation "B" => ℤ_[p][Γ]

/-- The class of complex conjugation in the realized signed group. -/
abbrev layerConjugation : G := layerAction b (1 : Gal(Ω/E)) true

private abbrev correctSign (x : (ZMod (p ^ b))ˣ × ℤˣ) : (ZMod (p ^ b))ˣ :=
  x.1 * Units.map (Int.castRingHom (ZMod (p ^ b))).toMonoidHom x.2

/-- The cyclotomic coordinate after stripping off the complex conjugation. -/
def layerOverCM : G →* Γ where
  toFun x := ⟨correctSign p b (layerLabelEquiv b x).val, by
    obtain ⟨g, ε, h⟩ := (layerLabelEquiv b x).property
    refine ⟨g, ?_⟩
    rw [← h]
    cases ε <;> simp [correctSign, layerClass]⟩
  map_one' := Subtype.ext (by simp [correctSign])
  map_mul' x y := Subtype.ext (by simp [correctSign, mul_mul_mul_comm])

theorem layerOverCM_action (g : Gal(Ω/E)) (ε : Bool) :
    layerOverCM p E b (layerAction b g ε) = (cyc).rangeRestrict g := by
  apply Subtype.ext
  change correctSign p b (layerLabelEquiv b (layerAction b g ε)).val = cyc g
  rw [layerLabelEquiv_apply]
  cases ε <;> simp [correctSign, layerClass]

theorem layerOverCM_surjective : Function.Surjective (layerOverCM p E b) := by
  rintro ⟨_,g,rfl⟩
  exact ⟨layerAction b g false, layerOverCM_action p E b g false⟩

/-- Send the layer group to the cyclotomic character group in the
inverse convention of the pre-involution determinant. -/
def inverseLayerOverCM : G →* Γ := invMonoidHom.comp (layerOverCM p E b)

theorem inverseLayerOverCM_surjective : Function.Surjective (inverseLayerOverCM p E b) :=
  inv_involutive.surjective.comp (layerOverCM_surjective p E b)

/-- The sign of the action on the CM base in any integral coefficient ring. -/
def layerSign (O : Type) [CommRing O] : G →* Oˣ :=
  (Units.map (Int.castRingHom O).toMonoidHom).comp
    ((MonoidHom.snd _ _).comp ((layerLabelSubgroup (ℓ := p) (E := E) b).subtype.comp
      (layerLabelEquiv b).toMonoidHom))

theorem layerSign_action (O : Type) [CommRing O] (g : Gal(Ω/E)) (ε : Bool) :
    (layerSign p E b O (layerAction b g ε) : O) = if ε then -1 else 1 := by
  change (((layerLabelEquiv b (layerAction b g ε)).val.2 : ℤ) : O) = _
  rw [layerLabelEquiv_apply]
  cases ε <;> simp [layerClass]

private def signedBasis : G →* B :=
  { toFun := fun x ↦ MonoidAlgebra.single (layerOverCM p E b x) (((layerLabelEquiv b x).val.2 : ℤ) : ℤ_[p])
    map_one' := by simp [MonoidAlgebra.one_def]
    map_mul' := fun x y ↦ by simp [MonoidAlgebra.single_mul_single] }

/-- The group-ring map used to present the odd Selmer layer and to specialize
the single integral Tate square at all its character orbits. -/
def layerMinusSpecialization : ℤ[G] →+* B := (MonoidAlgebra.lift ℤ B G (signedBasis p E b)).toRingHom

/-- Inverse basis elements are evaluated by the inverse cyclotomic coordinate
and the original sign. The sign unit is its own inverse. -/
theorem layerMinusSpecialization_inv_basis (g : G) :
    layerMinusSpecialization p E b (MonoidAlgebra.of ℤ G g⁻¹) =
      MonoidAlgebra.single (inverseLayerOverCM p E b g) (((layerLabelEquiv b g).val.2 : ℤ) : ℤ_[p]) := by
  change MonoidAlgebra.lift ℤ B G (signedBasis p E b) (MonoidAlgebra.single g⁻¹ 1) = _
  simp [MonoidAlgebra.lift_single, signedBasis, inverseLayerOverCM, Int.units_inv_eq_self]

theorem layerMinusSpecialization_conj :
    layerMinusSpecialization p E b (MonoidAlgebra.of ℤ G (layerConjugation p E b)) = -1 := by
  have label : (layerLabelEquiv b (layerConjugation p E b)).val = (-1, -1) := by
    rw [layerConjugation, layerLabelEquiv_apply]
    simp [layerClass]
  have one : layerOverCM p E b (layerConjugation p E b) = 1 := Subtype.ext (by
    change correctSign p b (layerLabelEquiv b (layerConjugation p E b)).val = 1
    rw [label]
    simp [correctSign])
  change (MonoidAlgebra.lift ℤ B G (signedBasis p E b)) (MonoidAlgebra.single _ 1) = _
  simp [MonoidAlgebra.lift_single, signedBasis, label, one, MonoidAlgebra.one_def, ← MonoidAlgebra.single_neg]

end New.OddPart.SelmerLayer
