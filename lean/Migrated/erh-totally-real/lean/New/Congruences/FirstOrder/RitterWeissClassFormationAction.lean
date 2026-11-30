import Lib.ClassField.Global.FullIdeleCohomology
import New.Congruences.FirstOrder.RitterWeissArithmetic

/-! # Class-formation actions on the idèlic Ritter–Weiss square

The identity on the actual idèles and completion units intertwines the
class-formation action with the action defining the arithmetic cone. -/
noncomputable section

namespace New.OddPart.RitterWeiss.Tate

open NumberField GroundTheory.Global.AdeleBaseChange
open scoped NumberField.AdeleRing DiscreteCoefficients

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  [IsGalois F K]

omit [NumberField F] [NumberField K] [IsGalois F K] in
private theorem archTransfer_eq (g : K ≃ₐ[F] K) (w : InfinitePlace K) :
    New.infTransferHom F g w = infiniteCompletionMap g.toRingEquiv w := by
  apply RingHom.ext
  refine (AbsoluteValue.Completion.denseRange_coe (w.comap g.toRingHom).1).eq ?_
    (New.continuous_infTransferHom F g w) (continuous_infiniteTransport g w)
  · intro x
    exact (New.infTransferHom_coe F g w x).trans
      (infiniteCompletionMap_algebraMap g.toRingEquiv w x.ofAbs).symm

omit [NumberField F] [IsGalois F K] in
/-- The two actions agree before quotienting by principal idèles. -/
theorem fullIdeleAut_eq_smul (g : K ≃ₐ[F] K) (x : IdeleGroup (𝓞 K) K) :
    New.fullIdeleAut F g x = g • x := by
  apply Units.ext
  apply Prod.ext
  · funext w
    change New.infTransferHom F g w _ = (g • x.val).1 w
    rw [smul_fst, archTransfer_eq]
    rfl
  · exact (congrArg Units.val (finitePart_smul g x)).symm

/-- On the actual class group the quotient actions agree on every class. -/
theorem classFormation_action (g : K ≃ₐ[F] K) (x : Additive (IdeleClassGroup (𝓞 K) K)) :
    (New.ideleClassModule F K).ρ g x = galoisClassRep F K g x := by
  apply Additive.toMul.injective
  obtain ⟨a, ha⟩ := QuotientGroup.mk'_surjective (IdeleGroup.principalSubgroup (𝓞 K) K) x.toMul
  change New.ideleClassAut F g x.toMul = GroundTheory.Global.ideleClassAut F K g x.toMul
  rw [← ha]
  exact (congrArg (GroundTheory.Global.IdeleClassGroup.mk K) (fullIdeleAut_eq_smul g a)).trans
    (GroundTheory.Global.smul_mk g a).symm

/-- The decomposition subgroup for either local construction consists of
the same automorphisms over the base field. -/
def formationStabilizer (w : RWPlace K) : Subgroup (K ≃ₐ[F] K) :=
  match w with
  | .inl v => New.finDecompGal F v
  | .inr v => New.infDecompGal F v

omit [NumberField F] [IsGalois F K] in
theorem formationStabilizer_eq (w : RWPlace K) :
    formationStabilizer (F := F) w = MulAction.stabilizer (K ≃ₐ[F] K) w := by
  ext g
  cases w with
  | inl v =>
    change v.comap g.toRingHom = v ↔ Sum.inl (g • v) = (Sum.inl v : RWPlace K)
    rw [show v.comap g.toRingHom = g⁻¹ • v from comapPrime_eq_inv_smul g v, inv_smul_eq_iff]
    simp [eq_comm]
  | inr v =>
    change v.comap g.toRingHom = v ↔ Sum.inr (g • v) = (Sum.inr v : RWPlace K)
    rw [show v.comap g.toRingHom = g⁻¹ • v from comap_eq_inv_smul g v, inv_smul_eq_iff]
    simp [eq_comm]

/-- Restrict a class-formation cocycle to exactly the place stabilizer used
by the induced Tate term. -/
def toFormationStabilizer (w : RWPlace K) :
    MulAction.stabilizer (K ≃ₐ[F] K) w →* formationStabilizer (F := F) w :=
  Subgroup.inclusion (formationStabilizer_eq (F := F) w).ge

/-- The local coefficient action in class formation at a finite or infinite place. -/
def formationLocalRep (w : RWPlace K) :
    Representation ℤ (formationStabilizer (F := F) w) (Additive (localFactor w)) :=
  match w with
  | .inl v => (New.finCompletionUnitsModule F v).ρ
  | .inr v => (New.infCompletionUnitsModule F v).ρ

/-- The local actions agree on the whole completion unit group at any
finite or infinite place. -/
theorem localFormation_action (w : RWPlace K) (g : MulAction.stabilizer (K ≃ₐ[F] K) w)
    (x : Additive (localFactor w)) :
    formationLocalRep (F := F) w (toFormationStabilizer w g) x = localRep (F := F) w g x := by
  apply Additive.toMul.injective
  apply placeIdele_injective w
  refine Eq.trans ?_ (placeIdele_conjugateUnit g.val g.property x.toMul).symm
  rw [← fullIdeleAut_eq_smul]
  cases w with
  | inl v => exact congrArg Additive.toMul (New.finPlaceToIdele_equivariant F v (toFormationStabilizer (.inl v) g) x)
  | inr v => exact congrArg Additive.toMul (New.infPlaceToIdele_equivariant F v (toFormationStabilizer (.inr v) g) x)

end New.OddPart.RitterWeiss.Tate
