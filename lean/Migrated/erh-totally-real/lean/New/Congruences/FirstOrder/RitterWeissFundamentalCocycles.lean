import New.Congruences.FirstOrder.RitterWeissClassFormationAction

/-! # Fundamental cocycles on the coefficient modules of the arithmetic square

Transport the actual local fundamental classes at finite and infinite places.
Local–global compatibility is transported through the very same idèle
embeddings, using a representative of the given global class. -/

noncomputable section

namespace New.OddPart.RitterWeiss.Tate

open NumberField LinearMap
open scoped DiscreteCoefficients

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] [IsGalois F K]

/-- The class of local invariant one over the group order, at either kind of place. -/
def formationFundamentalClass (w : RWPlace K) : New.H2 (formationLocalRep (F := F) w) :=
  match w with
  | .inl v => New.localFinFundamentalClass F v
  | .inr v => New.localInfFundamentalClass F v

/-- Transport a representative without changing its values in the idèle class group. -/
def formationGlobalCocycle (α : (New.ideleClassModule F K).H2) :
    New.Z2 (galoisClassRep F K) :=
  ⟨α.out.val, continuous_of_discreteTopology, fun g h k ↦
    (α.out.property.2 g h k).trans
      (congrArg (_ + ·) (classFormation_action (F := F) (K := K) g (α.out.val (h, k))))⟩

/-- The local fundamental cocycle at the stabilizer used in the Ritter–Weiss square. -/
def formationLocalCocycle (w : RWPlace K) : New.Z2 (localRep (F := F) w) := by
  let p := (formationFundamentalClass (F := F) w).out
  let j := toFormationStabilizer (F := F) w
  refine ⟨fun t ↦ p.val (j t.1, j t.2), continuous_of_discreteTopology, fun g h k ↦ ?_⟩
  change p.val (j (g * h), j k) = p.val (j g, j (h * k)) - p.val (j g, j h) + _
  rw [map_mul, map_mul, p.property.2]
  exact congrArg (_ + ·) (localFormation_action w g _)

/-- Pullback in degree two from class formation to the stabilizer and
the completion action used by the cone. -/
def formationLocalH2 (w : RWPlace K) :
    New.H2 (formationLocalRep (F := F) w) →ₗ[ℤ] New.H2 (localRep (F := F) w) :=
  New.pairMapH2 ⟨toFormationStabilizer (F := F) w, continuous_of_discreteTopology⟩
    LinearMap.id (localFormation_action w)

theorem formationLocalCocycle_class (w : RWPlace K) :
    (Submodule.Quotient.mk (formationLocalCocycle (F := F) w) : New.H2 (localRep (F := F) w)) =
      formationLocalH2 (F := F) w (formationFundamentalClass (F := F) w) := by
  let α := formationFundamentalClass (F := F) w
  exact (congrArg (formationLocalH2 (F := F) w) (Quotient.out_eq α))

/-- The single-place map for the source class formation, at either kind of place. -/
def formationPlaceMap (w : RWPlace K) : (formationLocalRep (F := F) w).IntertwiningMap
    ((New.ideleClassModule F K).ρ.comp (formationStabilizer (F := F) w).subtype) :=
  match w with
  | .inl v => ⟨New.finPlaceToClass F v, fun g ↦ LinearMap.ext <| New.finPlaceToClass_equivariant F v g⟩
  | .inr v => ⟨New.infPlaceToClass F v, fun g ↦ LinearMap.ext <| New.infPlaceToClass_equivariant F v g⟩

theorem formationPlaceMap_apply (w : RWPlace K) (x : Additive (localFactor w)) :
    formationPlaceMap (F := F) w x = placeIntertwiner (F := F) w x := by
  cases w <;> rfl

/-- Restriction of the global class to the decomposition group equals the
single-place image of the normalized local fundamental class. -/
def FormationCompatibleAt (α : (New.ideleClassModule F K).H2) (w : RWPlace K) : Prop :=
  New.pairMapH2 (ρ := (New.ideleClassModule F K).ρ)
        (ρ' := (New.ideleClassModule F K).ρ.comp (formationStabilizer (F := F) w).subtype)
        (subgroupIncl (formationStabilizer (F := F) w)) LinearMap.id (fun _ _ ↦ rfl) α =
      New.pairMapH2 (ContinuousMonoidHom.id _) (formationPlaceMap (F := F) w).toLinearMap
        (formationPlaceMap (F := F) w).isIntertwining (formationFundamentalClass (F := F) w)

/-- If restriction agrees with the single-place image for the source
fundamental classes, their representatives satisfy the receiver's exact
compatibility equation. -/
theorem formationLocalCocycle_compatible (α : (New.ideleClassModule F K).H2) (w : RWPlace K)
    (hc : FormationCompatibleAt α w) :
    CompatibleClasses (formationLocalCocycle (F := F) w) (formationGlobalCocycle α)
      (subgroupIncl _) (placeIntertwiner (F := F) w) := by
  let z := α.out
  let p := (formationFundamentalClass (F := F) w).out
  have hz : (Submodule.Quotient.mk z : (New.ideleClassModule F K).H2) = α := Quotient.out_eq _
  have hp : (Submodule.Quotient.mk p : New.H2 (formationLocalRep (F := F) w)) =
      formationFundamentalClass (F := F) w := Quotient.out_eq _
  unfold FormationCompatibleAt at hc
  rw [← hz, ← hp] at hc
  obtain ⟨c, _, h⟩ := (Submodule.Quotient.eq _).mp hc
  apply (Submodule.Quotient.eq _).mpr
  let j := toFormationStabilizer (F := F) w
  refine ⟨fun g ↦ c (j g), continuous_of_discreteTopology, fun g i ↦ ?_⟩
  have e := h (j g) (j i)
  change z.val (g.val, i.val) - formationPlaceMap (F := F) w (p.val (j g, j i)) =
    (New.ideleClassModule F K).ρ g.val (c (j i)) - c (j g * j i) + c (j g) at e
  calc
    _ = z.val (g.val, i.val) - formationPlaceMap (F := F) w (p.val (j g, j i)) :=
      congrArg (z.val (g.val, i.val) - ·) (formationPlaceMap_apply w (p.val (j g, j i))).symm
    _ = _ := e
    _ = _ := congrArg (fun t : (New.ideleClassModule F K).V ↦ t - c (j g * j i) + c (j g))
      (classFormation_action (F := F) (K := K) g.val (c (j i)))

end New.OddPart.RitterWeiss.Tate
