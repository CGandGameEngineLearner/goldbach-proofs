import Lib.CM.TateEmbeddingCosets

/-! # Continuity of the half-transfer

The embedding transported by an absolute automorphism is determined by
the image of one primitive element. Thus its chosen representative is
locally constant even though no continuous choice of lifts was imposed. -/

noncomputable section
open NumberField Finset
open scoped Classical
namespace New.CMType
variable (E : Type) [Field E] [CMType E]
local notation "M" => E →ₐ[ℚ] Ω
local notation "G" => Gal(Ω/ℚ)

theorem locallyConstant_tateAction (ρ : M) : IsLocallyConstant (fun g : G ↦ tateAction E g ρ) := by
  let b := Field.powerBasisOfFiniteOfSeparable ℚ E
  have h : IsLocallyConstant (fun g : G ↦ g • (ρ b.gen)) := isLocallyConstant_smul _
  exact h.desc _ (fun r : M ↦ r b.gen) (fun _ _ he ↦ b.algHom_ext he)

variable [Algebra E Ω]

theorem TateLiftSystem.continuous_correction (v w : TateLiftSystem E) (ρ : M) :
    Continuous fun g : G ↦ v.correction w g ρ := by
  let i : Gal(Ω/E) →* G := AlgEquiv.restrictScalarsHom ℚ
  have hi := isClosedEmbedding_of_smul_eq_smul (K := ℚ) (L := E) i (fun _ _ ↦ rfl)
  apply hi.isEmbedding.continuous_iff.mpr
  change Continuous (fun g : G ↦ (v.lift (tateAction E g ρ))⁻¹ * g * w.lift ρ)
  exact (((locallyConstant_tateAction E ρ).comp v.lift).continuous.inv.mul continuous_id).mul continuous_const

@[fun_prop] theorem TateLiftSystem.continuous_product (w : TateLiftSystem E) (S : Finset M) :
    Continuous (w.product S) := by
  apply continuous_finsetProd
  exact fun ρ _ ↦ QuotientGroup.continuous_mk.comp (w.continuous_correction E w ρ)

@[fun_prop] theorem continuous_tateHalfTransfer : Continuous (tateHalfTransfer E) :=
  (tateSystem E).continuous_product E _

@[fun_prop] theorem continuous_tateTransfer : Continuous (tateTransfer E) := by
  simpa only [show (tateTransfer E : G → _) = (tateSystem E).product univ from
    funext (tateTransfer_eq_product E _)] using (tateSystem E).continuous_product E univ

end New.CMType
