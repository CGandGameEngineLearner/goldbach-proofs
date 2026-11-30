import Lib.CM.Colmez.PrimitiveTangentReduction
import New.Reduction.PhysicalCMIntegralTangents

/-! # Nonvanishing of the physical primitive period column at every place -/

noncomputable section

open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Space New.Arakelov
open TrivSqZeroExt PointFn
open scoped Classical

namespace ERH.VacuumDescent.CubicalFibreModel

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k]

/-- The derivative at the global period scale in any local étale chart is
integral, with at least one unit entry. Both the jet and its primitivity
come from the selected global model. -/
theorem physicalPrimitiveCoordinates_localColumn (P : Parameters k) (s p : ℕ) [Fact p.Prime]
    [PadicPlace p] (τ : P.Φ s) :
    let M := physicalIntegralModel P s
    let G := M.stage
    let A := G.principal.group
    let b := integralBase M.F.val.toRingHom p
    let R := embValRing (p := p)
    let c := (Over.mapPullbackAdj (complexBase M.F.val.toRingHom)).counit.app A
    letI := G.action
    ∀ {I : Type} [Fintype I] {U : A.left.Opens} (z : I → Γ(A.left,U)) {m : 𝓞 (P.E s) → Matrix I I R},
      IsLieChart A b U z m →
      ∃ v : I → R, (∃ j, IsUnit (v j)) ∧
        ∀ j, (v j : ℂ) = fderiv ℂ (fun a ↦ ofSection (z j) _
          (atGeneric G.uniformisation.expMap a ≫ c.left)) 0
          (Pi.single (τ,()) ((physicalPrimitiveCoordinates P s).scale τ)) := by
  intro M G A b R c I instI U z m chart
  let := G.action
  let C := physicalPrimitiveCoordinates P s
  let ρ : 𝓞 M.F →+* R := (M.F.val.toRingHom.comp (algebraMap (𝓞 M.F) M.F)).codRestrict
    R.toSubring (norm_ringOfIntegers_le (ιₚ.comp M.F.val.toRingHom))
  let σ : R →+* ℂ := R.subtype
  let κ := IsLocalRing.residue R
  let w := placeOfEmb (ιₚ.comp M.F.val.toRingHom)
  let e := markedExpMap (M := G.principal.model G.parallelogram) G.uniformisation
  obtain ⟨y,hy,axis,jet⟩ := physicalPrimitiveCoordinates_jets P s τ
  have primeKer (a : 𝓞 M.F) : κ.comp ρ a = 0 ↔ a ∈ w.asIdeal := by
    rw [RingHom.comp_apply,IsLocalRing.residue_eq_zero_iff,Valuation.mem_maximalIdeal_iff]
    exact (mem_placeOfEmb (ιₚ (p := p) |>.comp M.F.val.toRingHom) a).symm
  have nz := primitive_tangent_reduction_ne_zero C.chart M.dimension (τ,())
    (fun u h ↦ (C.saturation _ u).1 h) hy axis w (κ.comp ρ) primeKer
  let t := specMap (inlHom R R) ≫ b
  have hb : specMap (dualMap ρ) ≫ intDualBase M.F = t := by
    change Spec.map (ofHom (dualMap ρ)) ≫ Spec.map (ofHom _) = Spec.map (ofHom _) ≫ Spec.map (ofHom ρ)
    rw [← Spec.map_comp,← Spec.map_comp,← ofHom_comp,← ofHom_comp,dualMap_comp_inlHom]
  let x := dualRestrict ρ hb y
  have hx := isInfinitesimal_dualRestrict ρ hb hy
  have hc : specMap (dualMap κ) ≫ t = specMap (dualMap (κ.comp ρ)) ≫ intDualBase M.F := by
    rw [← hb,← Category.assoc,specMap,specMap,← Spec.map_comp,← ofHom_comp,← dualMap_comp]
  have hr : dualRestrict κ hc x ≠ 0 := by
    change dualRestrict κ hc (dualRestrict ρ hb y) ≠ 0
    rw [dualRestrict_dualRestrict ρ κ hb hc rfl]
    exact nz
  have hU : LandsIn (0 : Over.mk b ⟶ A).left U :=
    chart.zero_landsIn (φ := 𝟙 _) (by rw [Spec.map_id,Category.id_comp])
  have hUt : LandsIn (0 : Over.mk t ⟶ A).left U :=
    chart.zero_landsIn (φ := ofHom (inlHom R R)) rfl
  obtain ⟨j,hj⟩ := exists_tangentCoord_residue_ne_zero hx chart.isEtaleChart hUt κ hc hr
  refine ⟨fun j ↦ (tangentCoords z x j).snd,⟨j,(IsLocalRing.residue_ne_zero_iff_isUnit _).1 hj⟩,?_⟩
  intro j
  have hxb : LandsIn x.left U := (inferInstance : IsSqZeroExt (dualFst R)).landsIn_of_comp
    (by rw [hx.map_comp_left]; exact hUt.comp _)
  have zeroR : (ofSection (z j) _ (0 : Over.mk t ⟶ A).left).snd = 0 := by
    rw [← comp_zero_left (A := A) (specMap (inlHom R R)) (rfl : _ = t)]
    have h := isRegularOn_ofSection (z j) (ofHom (inlHom R R)) _ hU
    exact (congrArg snd h).trans (snd_inl _ _)
  have dualComp : specMap (dualMap σ) ≫ specMap (dualMap ρ) =
      specMap (dualMap M.F.val.toRingHom) ≫ specMap (dualIncl M.F) := by
    have inc : dualIncl M.F = dualMap (algebraMap (𝓞 M.F) M.F) := RingHom.ext fun _ ↦ rfl
    have coeff : σ.comp ρ = M.F.val.toRingHom.comp (algebraMap (𝓞 M.F) M.F) := rfl
    simp only [inc,specMap,← Spec.map_comp,← ofHom_comp,← dualMap_comp,coeff]
  have complexJet : specMap (dualMap σ) ≫ x.left =
      specMap (dualMap M.F.val.toRingHom) ≫ (genericTangent A y).left := by
    change specMap (dualMap σ) ≫ specMap (dualMap ρ) ≫ y.left = _
    rw [← Category.assoc,dualComp,Category.assoc]
    rfl
  have cm : specMap σ ≫ b = complexBase M.F.val.toRingHom := (Spec.map_comp _ _).symm
  have he : LandsIn (e 0).left U := by rw [map_zero]; exact chart.zero_landsIn cm
  change IsJet (fun v ↦ (e v).left) 0 (LinearMap.applyₗ _)
    (specMap (dualMap M.F.val.toRingHom) ≫ (genericTangent A y).left) at jet
  have natural := isRegularOn_ofSection (z j) (ofHom (dualMap σ)) _ hxb
  have read := natural.symm.trans ((congrArg (ofSection (z j) (of (TrivSqZeroExt ℂ ℂ)))
    complexJet).trans (jet.ofSection_eq he (z j)))
  have expr (a) : (e a).left = atGeneric G.uniformisation.expMap a ≫ c.left :=
    complexPointEquiv_left _ _
  change σ (tangentCoords z x j).snd = _
  rw [tangentCoords,snd_sub,zeroR,sub_zero,← snd_dualMap]
  have eq := congrArg snd read
  simp only [snd_add,snd_inl,snd_inr,zero_add,LinearMap.applyₗ_apply_apply,
    ContinuousLinearMap.coe_coe] at eq
  simp_rw [← expr]
  convert eq using 1
  rfl

end ERH.VacuumDescent.CubicalFibreModel
