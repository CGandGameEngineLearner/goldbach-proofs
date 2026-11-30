import New.Congruences.FirstOrder.RitterWeissClassFormationAction
import New.Congruences.FirstOrder.RitterWeissAuxiliaryUnits

/-! # Unmarked residual units and the finite local class formation -/

noncomputable section
namespace New.OddPart.RitterWeiss.Tate
open NumberField
open scoped NumberField.AdeleRing DiscreteCoefficients

variable {K : Type} [Field K] [NumberField K] (w : FinPlace K)
  (B : Finset (FinPlace K)) (T : Set (FinPlace K))
local notation "W" => residualUnits B (rayIdeleSubgroup K B T)
local notation "U" => auxiliaryUnitsAt w W

/-- Writing an unmarked coordinate as a unit of the completion's valuation
ring preserves the field element and its inverse. -/
def unmarkedUnitEquiv (hwB : w ∉ B) (hwT : w ∉ T) : U ≃* (LocInt w)ˣ where
  toFun x :=
    let h := (mem_auxiliaryUnitsAt_ray w hwB hwT x.val).mp x.property
    { val := ⟨x.val.val, h.le⟩
      inv := ⟨(x.val⁻¹).val, by
        change Valued.v (x.val⁻¹).val ≤ 1
        rw [Units.val_inv_eq_inv_val, map_inv₀, h, inv_one]⟩
      val_inv := Subtype.ext x.val.val_inv
      inv_val := Subtype.ext x.val.inv_val }
  invFun u := ⟨Units.map (LocInt w).subtype.toMonoidHom u,
    (mem_auxiliaryUnitsAt_ray w hwB hwT _).mpr (by
      have h : Valued.v (u.val.val) * Valued.v (u.inv.val) = 1 := by
        rw [← map_mul, show u.val.val * u.inv.val = 1 from congrArg Subtype.val u.val_inv, map_one]
      have hle : Valued.v u.inv.val ≤ 1 := u.inv.property
      exact le_antisymm u.val.property (by
        calc 1 = Valued.v u.val.val * Valued.v u.inv.val := h.symm
             _ ≤ Valued.v u.val.val * 1 := mul_le_mul_of_nonneg_left hle zero_le
             _ = _ := mul_one _))⟩
  left_inv x := Subtype.ext (Units.ext rfl)
  right_inv u := Units.ext (Subtype.ext rfl)
  map_mul' _ _ := Units.ext (Subtype.ext rfl)

variable {F : Type} [Field F] [NumberField F] [Algebra F K] [IsGalois F K]
local notation "G" => K ≃ₐ[F] K
local notation "D" => MulAction.stabilizer G (Sum.inl w : RWPlace K)
variable (hB : ∀ (g : K ≃ₐ[F] K) v, v ∈ B → g • v ∈ B)
  (hT : ∀ (g : K ≃ₐ[F] K) v, v ∈ T → g • v ∈ T)
local notation "ρ" => auxiliaryUnitRep (F := F) w W (nativeResidual_stable B T hB hT)
variable (hwB : w ∉ B) (hwT : w ∉ T)
local notation "coords" => MulEquiv.toAdditive (unmarkedUnitEquiv w B T hwB hwT)

/-- The residual idèle action agrees with local class formation on these
coordinates, including the stabilizer's action on integral units. -/
theorem unmarkedUnitEquiv_action (g : D) (x : Additive U) :
    coords (ρ g x) =
      (New.finCompletionIntUnitsModule F w).ρ (toFormationStabilizer (.inl w) g) (coords x) := by
  apply Additive.toMul.injective
  apply Units.ext
  apply Subtype.ext
  exact congrArg (fun a : Additive (LocField w)ˣ ↦ a.toMul.val)
    (localFormation_action (F := F) (.inl w) g (Additive.ofMul x.toMul.val)).symm

end New.OddPart.RitterWeiss.Tate
