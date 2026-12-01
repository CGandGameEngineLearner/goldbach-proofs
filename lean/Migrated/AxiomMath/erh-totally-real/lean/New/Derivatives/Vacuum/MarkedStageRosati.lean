import New.Derivatives.Vacuum.AlgebraicParallelogramSections
import New.Derivatives.Vacuum.PhysicalThetaCube
import New.Derivatives.Vacuum.MarkedGenericFibre
import New.Derivatives.Vacuum.PrincipalThetaGraphDescent

/-! # Rosati adjunction for the line of the marked principal stage -/

noncomputable section

open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Variety New.Space
open CategoryTheory.CartesianMonoidalCategory
open scoped MonoidalCategory Classical

namespace ERH.VacuumDescent.PrincipalThetaModel

open CubicalFibreModel

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : Parameters k} {s : ℕ}
    {K : IntermediateField ℚ ℂ} [NumberField K] (D : PrincipalThetaModel K)

/-- Adjointness for the common integral CM action, tested on the complex square. -/
def HasComplexRosati [ModuleObj (𝓞 (P.E s)) D.group] : Prop :=
  ∀ b : 𝓞 (P.E s),
    let x := CartesianMonoidalCategory.fst D.group D.group
    let y := CartesianMonoidalCategory.snd D.group D.group
    let π := ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app (D.group ⊗ D.group)).left
    (D.line.picClass.pairing (b • x) y).pull π = (D.line.picClass.pairing x (star b • y)).pull π

end ERH.VacuumDescent.PrincipalThetaModel

namespace ERH.VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : Parameters k}
    {s : ℕ} {K : IntermediateField ℚ ℂ} [NumberField K] (G : MarkedPrincipalCMStage P s K)

local notation "stageGroup" => G.principal.group
local notation "β" => complexBase K.val.toRingHom
local notation "complexGroup" => CategoryTheory.Functor.obj (Over.pullback β) G.principal.group
local notation "complexProjection" => Limits.pullback.fst G.principal.group.hom β
local instance : ModuleObj (𝓞 (P.E s)) G.principal.group := G.action

/-- The CM linearity of the marked exponential on the integral group
gives the same action on its specified complex fibre. -/
theorem uniformisation_cm (a : 𝓞 (P.E s)) (z : P.Φ s × Unit → ℂ) :
    G.uniformisation.expMap (cmActionFock (P.E s) Unit a z) = a • G.uniformisation.expMap z := by
  let h := isGroupBaseChange_counit (O := 𝓞 (P.E s)) β (A := stageGroup)
  apply h.pointEquiv.injective
  apply (cancel_epi (complexBaseIso K.val.toRingHom).hom).mp
  rw [map_smul, ModuleObj.comp_smul]
  exact G.cm_marked a z

/-- The actual signed generator and the standard signed half-ideal line have
the same factors on the marked exponential. A symmetric projective embedding algebraizes
the comparison between their frames, so complex conjugation is adjoint on this very line. -/
theorem pairing_complex_of_projective
    {J : Type} [Finite J] {N : LineBundle (complexGroup).left J}
    (emb : N.IsProjEmbedding (complexGroup).hom) (npar : N.picClass.ParallelogramLaw (A := complexGroup))
    (a : 𝓞 (P.E s)) {B : Over (Spec (of ℂ))} (x y : B ⟶ complexGroup) :
    (G.principal.line.pull complexProjection).picClass.pairing (A := complexGroup) (a • x) y =
      (G.principal.line.pull complexProjection).picClass.pairing (A := complexGroup) x (star a • y) := by
  let H := G.principal.line.pull complexProjection
  let proj := isGroupBaseChange_counit (O := 𝓞 (P.E s)) β (A := stageGroup)
  have par : H.picClass.ParallelogramLaw (A := complexGroup) := by
    rw [← Pic.pull_picClass]
    exact proj.parallelogram_pull _ G.parallelogram
  obtain ⟨I, _, L, F, _, _, adj, _, law, _, _, _, _, autoL, _⟩ :=
    exists_rigidifiedCMVacuum_on_projective_halfIdeal G.uniformisation G.lattice G.uniformisation_cm emb npar
  let C := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K.val.toRingHom)
    (M := G.principal.model G.parallelogram) G.uniformisation G.lattice G.principal.isSection G.divisor
  have point (z) : atGeneric (O := ℂ) G.uniformisation.expMap z ≫ complexProjection = C.point z :=
    (complexPointEquiv_left (M := G.principal.model G.parallelogram)
      (isGroupBaseChange_counit (O := ℤ) β) (G.uniformisation.expMap z)).symm
  have lands (z) (i : G.principal.chart) :
      LandsIn (atGeneric (O := ℂ) G.uniformisation.expMap z) (H.opens i) ↔
        LandsIn (C.point z) (G.principal.line.opens i) :=
    landsIn_preimage.trans (point z ▸ Iff.rfl)
  let F₀ : AppellHumbertLine.CoverFrame (atGeneric (O := ℂ) G.uniformisation.expMap) H :=
    { value := C.basis
      nonzero := fun z i hi ↦ C.nonzero z i ((lands z i).mp hi)
      analytic := fun z i hi ↦ C.analytic z i ((lands z i).mp hi)
      transition := fun z i j hi hj ↦ by
        change C.basis z i * G.principal.line.transition i j _ (atGeneric (O := ℂ) G.uniformisation.expMap z ≫ complexProjection) = _
        rw [point]
        exact C.transition z i j ((lands z i).mp hi) ((lands z j).mp hj) }
  obtain ⟨r, hr, _⟩ := exists_isomorphism_of_matching_coverFrames G.uniformisation emb npar par law F₀ F (by
    intro l hl z i j hi _
    obtain ⟨γ, hγ, rfl⟩ := mem_realLattice.mp (G.lattice ▸ hl)
    change C.basis (z + realImage γ) i * F.value z j = C.basis z i * F.value (z + realImage γ) j
    rw [C.automorphy γ hγ z i ((lands z i).mp hi), autoL γ hγ]
    ring)
  have eq : H.picClass = L.picClass := LineBundle.picClass_eq_iff.mpr ⟨r, hr⟩
  change H.picClass.pairing (A := complexGroup) (a • x) y = H.picClass.pairing (A := complexGroup) x (star a • y)
  rw [eq]
  exact adj a x y

/-- The Rosati comparison on the complex fibre of the integral square
follows by pulling the two universal points back to the same complex group. -/
theorem complexRosati_of_projective
    {J : Type} [Finite J] {N : LineBundle (complexGroup).left J}
    (emb : N.IsProjEmbedding (complexGroup).hom) (npar : N.picClass.ParallelogramLaw (A := complexGroup)) :
    G.principal.HasComplexRosati (P := P) (s := s) := by
  intro a x y ρ
  let h := isGroupBaseChange_counit (O := 𝓞 (P.E s)) β (A := stageGroup)
  let p := (Over.mapPullbackAdj β).counit.app (stageGroup ⊗ stageGroup)
  let X := h.pointEquiv.symm (p ≫ x)
  let Z := h.pointEquiv.symm (p ≫ y)
  have eq := G.pairing_complex_of_projective emb npar a X Z
  let π' := ((Over.mapPullbackAdj β).counit.app stageGroup).left
  change (G.principal.line.pull π').picClass.pairing (A := complexGroup) (a • X) Z =
    (G.principal.line.pull π').picClass.pairing (A := complexGroup) X (star a • Z) at eq
  rw [← Pic.pull_picClass, h.pairing_pull, h.pairing_pull, map_smul, map_smul,
    h.pointEquiv.apply_symm_apply, h.pointEquiv.apply_symm_apply] at eq
  change (G.principal.line.picClass.pairing (a • x) y).pull p.left =
    (G.principal.line.picClass.pairing x (star a • y)).pull p.left
  simpa only [Pic.pairing, Pic.atPoint, map_add, map_sub, ← Pic.pull_comp, ← Over.comp_left,
    comp_add, comp_zero, ModuleObj.comp_smul] using eq

/-- Projectivity of one marked power provides the symmetric projective
embedding needed for adjunction on the complex square. -/
theorem complexRosati_of_markedPowers
    (powers : HasMarkedThetaPowers (E := P.E s) G.principal G.uniformisation) :
    G.principal.HasComplexRosati (P := P) (s := s) := by
  obtain ⟨_, d, J, _, N, cls, emb, _⟩ := powers
  refine G.complexRosati_of_projective emb ?_
  let proj := isGroupBaseChange_counit (O := 𝓞 (P.E s)) β (A := stageGroup)
  let π' : (complexGroup).left ⟶ G.principal.group.left :=
    ((Over.mapPullbackAdj β).counit.app stageGroup).left
  have par : (G.principal.line.pull π').picClass.ParallelogramLaw (A := complexGroup) := by
    rw [← Pic.pull_picClass]
    exact proj.parallelogram_pull _ G.parallelogram
  intro T v w
  rw [cls]
  simpa only [Pic.atPoint, map_nsmul, nsmul_add, smul_comm (2 : ℕ) d] using
    congrArg (d • ·) (par v w)

end ERH.VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage
