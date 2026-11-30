import New.Congruences.FirstOrder.RitterWeissGalois
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.Frobenius

/-! # Arithmetic Frobenius at a Ritter–Weiss auxiliary place

At an unramified finite place the reduction action identifies the actual
place stabilizer with the residue Galois group. In particular its distinguished
Frobenius lift generates it, including when the residue degree is one.
-/

noncomputable section

namespace New.OddPart.RitterWeiss.Tate

open NumberField
open scoped Pointwise Classical

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  [Algebra F K] [IsGalois F K] (w : FinPlace K)

private local instance : w.asIdeal.LiesOver (w.below F).asIdeal := ⟨rfl⟩

local instance placeResidueFintype {L : Type} [Field L] [NumberField L] (v : FinPlace L) :
    Fintype (𝓞 L ⧸ v.asIdeal) :=
  have := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  Fintype.ofFinite _

omit [NumberField F] [NumberField K] [IsGalois F K] in
private theorem finitePlaceStabilizer_eq :
    MulAction.stabilizer (K ≃ₐ[F] K) (Sum.inl w : RWPlace K) =
      MulAction.stabilizer (K ≃ₐ[F] K) w.asIdeal := by
  ext g
  change Sum.inl (g • w) = (Sum.inl w : FinPlace K ⊕ InfinitePlace K) ↔ g • w.asIdeal = w.asIdeal
  rw [Sum.inl.injEq]
  exact ⟨fun h ↦ congrArg (fun v : FinPlace K ↦ v.asIdeal) h, fun h ↦ by
    apply IsDedekindDomain.HeightOneSpectrum.ext
    exact h⟩

/-- Reduction of the place stabilizer on the actual residue fields. -/
def finitePlaceResidueAction :
    MulAction.stabilizer (K ≃ₐ[F] K) (Sum.inl w : RWPlace K) →*
      ((𝓞 K ⧸ w.asIdeal) ≃ₐ[𝓞 F ⧸ (w.below F).asIdeal] (𝓞 K ⧸ w.asIdeal)) :=
  (Ideal.Quotient.stabilizerHom w.asIdeal (w.below F).asIdeal (K ≃ₐ[F] K)).comp
    (MulEquiv.subgroupCongr (finitePlaceStabilizer_eq (F := F) w)).toMonoidHom

/-- For an unramified place this reduction is an isomorphism. -/
theorem finitePlaceResidueAction_bijective (hw : Algebra.IsUnramifiedAt (𝓞 F) w.asIdeal) :
    Function.Bijective (finitePlaceResidueAction (F := F) w) := by
  let p := (w.below F).asIdeal
  have : w.asIdeal.LiesOver p := ⟨rfl⟩
  have hI : w.asIdeal.inertia (K ≃ₐ[F] K) = ⊥ := by
    rw [Subgroup.eq_bot_iff_card, Ideal.card_inertia_eq_ramificationIdxIn (G := K ≃ₐ[F] K) p w.asIdeal,
      Ideal.ramificationIdxIn_eq_ramificationIdx p w.asIdeal (K ≃ₐ[F] K),
      Ideal.ramificationIdx_eq_one_of_isUnramifiedAt]
  have hk : (Ideal.Quotient.stabilizerHom w.asIdeal p (K ≃ₐ[F] K)).ker = ⊥ := by
    apply (Subgroup.map_eq_bot_iff_of_injective _ (Subgroup.subtype_injective _)).mp
    exact (Ideal.Quotient.map_ker_stabilizer_subtype w.asIdeal p (K ≃ₐ[F] K)).trans hI
  have hb : Function.Bijective (Ideal.Quotient.stabilizerHom w.asIdeal p (K ≃ₐ[F] K)) :=
    ⟨(MonoidHom.ker_eq_bot_iff _).mp hk, Ideal.Quotient.stabilizerHom_surjective (K ≃ₐ[F] K) p w.asIdeal⟩
  exact hb.comp (MulEquiv.subgroupCongr (finitePlaceStabilizer_eq (F := F) w)).bijective

attribute [local instance] Ideal.Quotient.field

/-- The lift of arithmetic Frobenius in the stabilizer of this finite place. -/
def auxiliaryFrobenius (hw : Algebra.IsUnramifiedAt (𝓞 F) w.asIdeal) :
    MulAction.stabilizer (K ≃ₐ[F] K) (Sum.inl w : RWPlace K) :=
  (MulEquiv.ofBijective _ (finitePlaceResidueAction_bijective w hw)).symm
    (FiniteField.frobeniusAlgEquivOfAlgebraic (𝓞 F ⧸ (w.below F).asIdeal) (𝓞 K ⧸ w.asIdeal))

theorem auxiliaryFrobenius_reduction (hw : Algebra.IsUnramifiedAt (𝓞 F) w.asIdeal) :
    finitePlaceResidueAction w (auxiliaryFrobenius w hw) =
      FiniteField.frobeniusAlgEquivOfAlgebraic (𝓞 F ⧸ (w.below F).asIdeal) (𝓞 K ⧸ w.asIdeal) :=
  (MulEquiv.ofBijective _ (finitePlaceResidueAction_bijective w hw)).apply_symm_apply _

theorem mem_zpowers_auxiliaryFrobenius (hw : Algebra.IsUnramifiedAt (𝓞 F) w.asIdeal)
    (g : MulAction.stabilizer (K ≃ₐ[F] K) (Sum.inl w : RWPlace K)) :
    g ∈ Subgroup.zpowers (auxiliaryFrobenius w hw) := by
  obtain ⟨n, hn⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow
    (𝓞 F ⧸ (w.below F).asIdeal) (𝓞 K ⧸ w.asIdeal)).2 (finitePlaceResidueAction w g)
  have he : auxiliaryFrobenius w hw ^ n.val = g := by
    apply (finitePlaceResidueAction_bijective w hw).1
    rw [map_pow, auxiliaryFrobenius_reduction]
    exact hn
  rw [← he]
  exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _

end New.OddPart.RitterWeiss.Tate
