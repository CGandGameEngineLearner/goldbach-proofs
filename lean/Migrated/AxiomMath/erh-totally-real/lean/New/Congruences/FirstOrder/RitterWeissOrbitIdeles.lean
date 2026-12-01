import New.Congruences.FirstOrder.RitterWeissGalois

/-! # The induced local coefficient module inside the full idèles

The induction–restriction adjoint of the single-place embedding includes
one completion at each conjugate place. Translating an idèle and reading
its component at the representative recovers the coinduced coordinates.
-/

noncomputable section

namespace New.OddPart.RitterWeiss.Tate

open CategoryTheory NumberField
open scoped NumberField.AdeleRing MonoidAlgebra Classical

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
local notation "G" => K ≃ₐ[F] K
local notation "full" => GroundTheory.Global.IdeleGroup K

abbrev galoisIdeleRep (F K : Type) [Field F] [Field K] [NumberField K] [Algebra F K] :=
  Representation.ofMulDistribMulAction (K ≃ₐ[F] K) (GroundTheory.Global.IdeleGroup K)

variable (w : RWPlace K)
local notation "S" => MulAction.stabilizer G w
local notation "ρ" => localRep (F := F) w
local notation "A" => Rep.of (ρ)
local notation "C" => Rep.of (galoisIdeleRep F K)

/-- The local embedding before passage to idèle classes. -/
def singleIdeleIntertwiner : (ρ).IntertwiningMap ((galoisIdeleRep F K).comp (S).subtype) :=
  ⟨(placeIdele w).toAdditive.toIntLinearMap, fun s ↦ LinearMap.ext fun x ↦
    congrArg Additive.ofMul (placeIdele_conjugateUnit s.val s.property x.toMul)⟩

private abbrev liftIdele := ((Rep.indResAdjunction ℤ (S).subtype).homEquiv (A) (C)).symm
  (Rep.ofHom (singleIdeleIntertwiner (F := F) w))

/-- Induced integral coefficients on one orbit, assembled as full idèles. -/
abbrev inducedPlaceIdele := groupLinear (liftIdele (F := F) w)

omit [NumberField F] in
theorem inducedPlaceIdele_mk (t : G) (x : Additive (localFactor w)) :
    inducedPlaceIdele (F := F) w (Representation.IndV.mk (S).subtype (ρ) t x) =
      Additive.ofMul (t⁻¹ • placeIdele w x.toMul) := by
  change ((((Rep.indResAdjunction ℤ (S).subtype).homEquiv (A) (C)).symm
    (Rep.ofHom (singleIdeleIntertwiner (F := F) w))).hom
      (Representation.IndV.mk (S).subtype (ρ) t x)) = _
  rw [inductionLift_mk]
  rfl

/-- Read a translated idèle at the chosen place. -/
private abbrev readAt (t : G) :=
  ((placeAt w).comp (MulDistribMulAction.toMonoidHom full t)).toAdditive.toIntLinearMap

theorem read_inducedPlaceIdele (t : G) (x : (Rep.ind (S).subtype (A)).ρ.asModule) :
    readAt w t (inducedPlaceIdele (F := F) w x) =
      ((Rep.indCoindIso (A)).hom.hom x).val t := by
  let r := (readAt w t).comp (liftIdele (F := F) w).hom.toLinearMap
  let e := (LinearMap.proj t).comp ((Representation.coindV (S).subtype (ρ)).subtype.comp
    (Rep.indCoindIso (A)).hom.hom.toLinearMap)
  have he : r = e := by
    apply Representation.IndV.hom_ext (S).subtype
    intro k
    apply LinearMap.ext
    intro (a : Additive (localFactor w))
    change readAt w t (inducedPlaceIdele (F := F) w (Representation.IndV.mk (S).subtype (ρ) k a)) =
      (Rep.indToCoind (A) (Representation.IndV.mk (S).subtype (ρ) k a)).val t
    rw [inducedPlaceIdele_mk]
    change Additive.ofMul (placeAt w (t • k⁻¹ • placeIdele w a.toMul)) = _
    rw [smul_smul]
    by_cases h : (QuotientGroup.rightRel (S)).r t k
    · simp [Rep.indToCoind, Representation.IndV.mk, Rep.indToCoindAux, h]
      rfl
    · have hn : (t * k⁻¹)⁻¹ • w ≠ w := fun heq ↦ h <| QuotientGroup.rightRel_apply.mpr <|
        (by simpa only [mul_inv_rev, inv_inv] using (show (t * k⁻¹)⁻¹ ∈ (S) from heq))
      rw [placeAt_smul_eq_one (t * k⁻¹) w (placeIdele w a.toMul) (placeAt_other hn a.toMul)]
      simp [Rep.indToCoind, Representation.IndV.mk, Rep.indToCoindAux, h]
  exact LinearMap.congr_fun he x

/-- Distinct conjugate places give independent coordinates before passing
to idèle classes. -/
theorem inducedPlaceIdele_injective : Function.Injective (inducedPlaceIdele (F := F) w) := by
  intro x y h
  have hi := (Rep.mono_iff_injective (Rep.indCoindIso (A)).hom).mp inferInstance
  refine hi (a₁ := x) (a₂ := y) ?_
  apply Subtype.ext
  funext t
  exact (read_inducedPlaceIdele w t x).symm.trans ((congrArg (readAt w t) h).trans
    (read_inducedPlaceIdele w t y))

omit [NumberField F] in
/-- A local coefficient at any conjugate place has an explicit preimage. -/
theorem exists_inducedPlaceIdele_single {v : RWPlace K} (t : G) (ht : t • w = v) (a : localFactor v) :
    ∃ x, inducedPlaceIdele (F := F) w x = Additive.ofMul (placeIdele v a) := by
  obtain ⟨b, rfl⟩ := conjugateUnit_surjective t ht a
  refine ⟨Representation.IndV.mk (S).subtype (ρ) t⁻¹ (Additive.ofMul b), ?_⟩
  rw [inducedPlaceIdele_mk, inv_inv, placeIdele_conjugateUnit t ht]
  rfl

omit [NumberField F] in
/-- An induced idèle has trivial components off the orbit of its place. -/
theorem inducedPlaceIdele_off {v : RWPlace K} (hv : ∀ g : G, g • w ≠ v)
    (x : (Rep.ind (S).subtype (A)).ρ.asModule) :
    placeAt v (inducedPlaceIdele (F := F) w x).toMul = 1 := by
  let f := (placeAt v).toAdditive.toIntLinearMap.comp (liftIdele (F := F) w).hom.toLinearMap
  have hz : f = 0 := by
    apply Representation.IndV.hom_ext (S).subtype
    intro t
    apply LinearMap.ext
    intro (a : Additive (localFactor w))
    change placeAt v (inducedPlaceIdele (F := F) w (Representation.IndV.mk (S).subtype (ρ) t a)).toMul = 1
    rw [inducedPlaceIdele_mk]
    apply placeAt_smul_eq_one t⁻¹ v
    exact placeAt_other (fun e ↦ hv t⁻¹ (inv_smul_eq_iff.mp e).symm) _
  exact LinearMap.congr_fun hz x

end New.OddPart.RitterWeiss.Tate
