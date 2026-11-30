import New.Derivatives.Vacuum.PhysicalHalfIdealSignedStage
import New.Derivatives.Vacuum.AlgebraicParallelogramSections

/-! # Integral Rosati and normalized similitudes of the signed physical theta line

The complex adjunction on the marked half-ideal determines the Rosati equality
on the integral square by rigidified Picard descent. A norm similitude acts on
the cofinal integral line in the normalization of its zero section.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField New New.Variety New.Space New.ThetaTori
open ERH.VacuumDescent.AppellHumbertLine
open scoped MonoidalCategory

namespace ERH.VacuumDescent.CubicalFibreModel

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
variable (P : Parameters k) (n : ℕ)

local notation "Eₙ" => P.E n
local notation "W" => P.Φ n × Unit → ℂ

local notation "Q" => P.cmVariety n
local notation "u" => P.cmVarietyUniformisation n

/-- Conjugation is the Rosati adjoint on the given signed primitive line. -/
theorem SignedCMLine.rosati (D : SignedCMLine P n) (b : 𝓞 Eₙ) {T : Over (Spec (CommRingCat.of ℂ))} (x y : T ⟶ Q) :
    D.line.picClass.pairing (b • x) y = D.line.picClass.pairing x (star b • y) :=
  D.quotient.pairing_cm u (P.cmVarietyUniformisation_smul n) (P.isProjEmbedding_cmVarietyBundle n)
    (P.parallelogramLaw_cmVarietyBundle n) b x y

/-- The norm-similitude isomorphism on the marked signed line. Its chart
coefficient identifies the two prescribed analytic frames pointwise. -/
theorem SignedCMLine.similitudeFrame (D : SignedCMLine P n) (b : 𝓞 Eₙ) {m : ℕ}
    (hm : b * star b = (m : 𝓞 Eₙ)) :
    ∃ w : D.chart × (Fin m → D.chart) → PointFn (P.cmVariety n).left,
      ((D.line.pull (b • 𝟙 Q).left).mul (D.line.pow m).inv).IsFrame w ∧
      ∀ z i j, LandsIn ((P.cmVarietyUniformisation n).expMap z).left ((D.line.pull (b • 𝟙 Q).left).opens i) →
        LandsIn ((P.cmVarietyUniformisation n).expMap z).left ((D.line.pow m).opens j) →
        D.frame.value (cmActionFock Eₙ Unit b z) i * w (i,j) (.of ℂ) ((P.cmVarietyUniformisation n).expMap z).left =
          ∏ t, D.frame.value z (j t) := by
  let F := cmActionFock Eₙ Unit b
  let f := b • 𝟙 Q
  have lift (z) : atGeneric (O := ℂ) (P.cmVarietyUniformisation n).expMap z ≫ f.left = atGeneric (O := ℂ) (P.cmVarietyUniformisation n).expMap (F z) := by
    change ((P.cmVarietyUniformisation n).expMap z).left ≫ (b • 𝟙 Q).left =
      ((P.cmVarietyUniformisation n).expMap (cmActionFock Eₙ Unit b z)).left
    rw [← Over.comp_left, ModuleObj.comp_smul, Category.comp_id]
    exact (congrArg CommaMorphism.left (P.cmVarietyUniformisation_smul n b z)).symm
  let U := D.frame.pull f.left F lift
  let G : AnalyticPowerFrame D.line (atGeneric (O := ℂ) (P.cmVarietyUniformisation n).expMap) 1 :=
    ⟨D.frame.value, D.frame.nonzero, D.frame.analytic, by simpa only [pow_one] using D.frame.transition⟩
  let V := G.tensorPower m
  let V' : CoverFrame (atGeneric (O := ℂ) (P.cmVarietyUniformisation n).expMap) (D.line.pow m) :=
    ⟨V.value, V.unit, V.analytic, by simpa only [pow_one] using V.changeChart⟩
  have pullLaw : (D.line.pull f.left).picClass.ParallelogramLaw := by
    intro T x y
    simpa only [← Pic.pull_picClass, Pic.atPoint, ← Pic.pull_comp, ← Over.comp_left,
      add_comp, AddGrpObj.sub_comp, AddMonObj.zero_comp] using D.parallelogram (x ≫ f) (y ≫ f)
  have powLaw : (D.line.pow m).picClass.ParallelogramLaw := by
    intro T x y
    have h := congrArg (m • ·) (D.parallelogram x y)
    simp only [LineBundle.picClass_pow, Pic.atPoint, map_nsmul, smul_add, smul_comm m (2 : ℕ)] at h ⊢
    exact h
  apply exists_isomorphism_of_matching_coverFrames u (P.isProjEmbedding_cmVarietyBundle n)
    (P.parallelogramLaw_cmVarietyBundle n) pullLaw powLaw U V'
  intro l hl z i j _ _
  obtain ⟨γ, hγ, rfl⟩ := mem_realLattice.mp (P.lattice_cmVarietyUniformisation n ▸ hl)
  change D.frame.value (F (z + realImage γ)) i * (∏ t, D.frame.value z (j t)) =
    D.frame.value (F z) i * ∏ t, D.frame.value (z + realImage γ) (j t)
  have normE : (b : Eₙ) * star (b : Eₙ) = (m : Eₙ) := by
    exact_mod_cast hm
  have shift := ahMultiplier_smul_cmDiag_eq_pow normE γ z
  change ahMultiplier ((b : Eₙ) • γ) (F z) = ahMultiplier γ z ^ m at shift
  rw [map_add, cmActionFock_realImage, D.automorphy _ (smul_mem_idealLattice (coe_mem_Ô b) hγ), shift]
  simp only [D.automorphy γ hγ, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

/-- The actual two-division coefficient lies in the ring of integers of the
stage field. Its field of definition comes from the marked stage, and its
integrality at every place comes from the cubical comparison for its section. -/
theorem IntegralCMStage.exists_integer_halfReading {K : IntermediateField ℚ ℂ} [NumberField K]
    (G : IntegralCMStage P n K) (half : G.HasHalfReadings) (γ : Unit → Eₙ)
    (hγ : (2 : ℕ) • γ ∈ idealLattice Eₙ Unit) :
    ∃ t : 𝓞 K, K.val (t : K) = ratShift γ (G.chart.sectionFunction G.principal.section) 0 := by
  let z : K := ⟨_, half γ hγ⟩
  have hz : IsIntegral ℤ (algebraMap K ℂ z) :=
    (G.chart.torsionCharts G.principal.isSection).isIntegral_ratShift G.principal.isSection γ
  exact ⟨⟨z, isIntegral_algebraMap_iff.mp hz⟩, rfl⟩

/-- Both universal Picard discrepancies of a translated arithmetic
representative vanish at the origin and on the marked complex fibre. -/
theorem physicalSignedLine_reference_restrictions
    {K : IntermediateField ℚ ℂ} [NumberField K]
    (A : Over (Spec (CommRingCat.of (𝓞 K)))) [IsAbelianScheme A] [ModuleObj (𝓞 Eₙ) A]
    (e : Q ≅ (Over.pullback (complexBase K.val.toRingHom)).obj A) [IsLinear (R := 𝓞 Eₙ) e.inv]
    {J : Type} (R : LineBundle A.left J)
    (ref : ∃ q : ComplexPoint ((Over.pullback (complexBase K.val.toRingHom)).obj A),
      ((physicalSignedModel P n).line.pull e.inv.left).picClass =
        ((R.pull ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app A).left).pull
          (translation q).left).picClass) :
    (R.picClass.universalCube.atPoint (A := (A ⊗ A) ⊗ A) (0 : Over.mk (𝟙 _) ⟶ (A ⊗ A) ⊗ A) = 0 ∧
      R.picClass.universalCube.pull ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app
        ((A ⊗ A) ⊗ A)).left = 0) ∧
    ∀ a : 𝓞 Eₙ, (R.picClass.rosatiDifference a).atPoint (A := A ⊗ A) (0 : Over.mk (𝟙 _) ⟶ A ⊗ A) = 0 ∧
      (R.picClass.rosatiDifference a).pull ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app
        (A ⊗ A)).left = 0 := by
  let D := physicalSignedLine P n
  exact ⟨universalCube_restrictions_of_translatedClass e D.line R D.cube ref,
    fun a ↦ rosati_restrictions_of_translatedClass (O := 𝓞 Eₙ) e D.line R D.cube ref a (D.rosati P n a)⟩

private theorem eq_zero_of_complex_origin {K : IntermediateField ℚ ℂ} [NumberField K]
    (B : Over (Spec (CommRingCat.of (𝓞 K)))) [IsAbelianScheme B] (c : Pic B.left)
    (h : c.atPoint (A := B) (0 : Over.mk (𝟙 _) ⟶ B) = 0 ∧
      c.pull ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app B).left = 0) : c = 0 :=
  Pic.eq_zero_of_pull_abelian_fibre_eq_zero (K.val.toRingHom.comp (algebraMap (𝓞 K) K))
    (K.val.injective.comp (RingOfIntegers.coe_injective (K := K))) B
    (CategoryTheory.IsPullback.of_hasPullback B.hom (complexBase K.val.toRingHom)) h.1 h.2

/-- The reference on the arithmetic group is cubical and CM multiplication has
Rosati adjoint complex conjugation. Apply rigidified Picard uniqueness on the
third and second powers of the same group, respectively. -/
theorem physicalSignedLine_reference_laws
    {K : IntermediateField ℚ ℂ} [NumberField K]
    (A : Over (Spec (CommRingCat.of (𝓞 K)))) [IsAbelianScheme A] [ModuleObj (𝓞 Eₙ) A]
    (e : Q ≅ (Over.pullback (complexBase K.val.toRingHom)).obj A) [IsLinear (R := 𝓞 Eₙ) e.inv]
    {J : Type} (R : LineBundle A.left J)
    (ref : ∃ q : ComplexPoint ((Over.pullback (complexBase K.val.toRingHom)).obj A),
      ((physicalSignedModel P n).line.pull e.inv.left).picClass =
        ((R.pull ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app A).left).pull
          (translation q).left).picClass) :
    R.picClass.CubeLaw ∧ ∀ (a : 𝓞 Eₙ) {T : Over (Spec (CommRingCat.of (𝓞 K)))} (x y : T ⟶ A),
      R.picClass.pairing (a • x) y = R.picClass.pairing x (star a • y) := by
  let : IsAbelianScheme (A ⊗ A) := IsAbelianScheme.prod
  let : IsAbelianScheme ((A ⊗ A) ⊗ A) := IsAbelianScheme.prod
  obtain ⟨hc, hr⟩ := physicalSignedLine_reference_restrictions P n A e R ref
  refine ⟨R.picClass.cubeLaw_iff_universalCube_eq_zero.mpr (eq_zero_of_complex_origin _ _ hc), ?_⟩
  intro a T x y
  apply sub_eq_zero.mp
  rw [← R.picClass.pull_rosatiDifference a x y, eq_zero_of_complex_origin _ _ (hr a), map_zero]

section StageFrame

open CartesianMonoidalCategory

/-- Compare the normalized coordinates of the integral generator's line with
the signed physical line on the fixed group, including over its theta divisor. -/
theorem IntegralCMStage.exists_markedLineFrame {K : IntermediateField ℚ ℂ} [NumberField K] (G : IntegralCMStage P n K)
    (i : (Over.pullback (complexBase K.val.toRingHom)).obj G.principal.group ≅ P.cmVariety n)
    (mark : ∀ z, G.uniformisation.expMap z ≫ i.hom = (P.cmVarietyUniformisation n).expMap z) :
    let π := ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app G.principal.group).left
    let D := physicalSignedLine P n
    let L := (G.principal.line.pull π).pull i.inv.left
    ∃ w : G.principal.chart × D.chart → PointFn (P.cmVariety n).left, (L.mul D.line.inv).IsFrame w ∧
      ∀ z j t, LandsIn ((P.cmVarietyUniformisation n).expMap z).left (L.opens j) →
        LandsIn ((P.cmVarietyUniformisation n).expMap z).left (D.line.opens t) →
        G.chart.basis z j * w (j,t) (.of ℂ) ((P.cmVarietyUniformisation n).expMap z).left = D.frame.value z t := by
  intro π D L
  let := G.action
  have : IsLinear (R := 𝓞 Eₙ) i.hom := G.isLinear_of_markedExponential u i.hom mark (P.cmVarietyUniformisation_smul n)
  let base := Variety.isGroupBaseChange_counit (O := ℤ) (A := (G.principal.model G.parallelogram).group) (complexBase K.val.toRingHom)
  have eqn (z) : ((P.cmVarietyUniformisation n).expMap z).left ≫ i.inv.left ≫ π = (G.chart.expMap z).left := by
    have ez : (P.cmVarietyUniformisation n).expMap z ≫ i.inv = G.uniformisation.expMap z := by
      rw [← mark z, Category.assoc, i.hom_inv_id, Category.comp_id]
    rw [← Category.assoc, ← Over.comp_left, ez]
    exact (complexPointEquiv_left (M := G.principal.model G.parallelogram) base (G.uniformisation.expMap z)).symm
  have lands (z j) (h : LandsIn ((P.cmVarietyUniformisation n).expMap z).left (L.opens j)) :
      LandsIn (G.chart.expMap z).left (G.principal.line.opens j) := by
    rw [← eqn z, ← Category.assoc]
    exact landsIn_preimage.mp (landsIn_preimage.mp h)
  let F : CoverFrame (atGeneric (O := ℂ) (P.cmVarietyUniformisation n).expMap) L :=
    { value := G.chart.basis
      nonzero := fun z j h ↦ G.chart.nonzero z j (lands z j h)
      analytic := fun z j h ↦ G.chart.analytic z j (lands z j h)
      transition := fun z j t hj ht ↦ by
        change G.chart.basis z j * G.principal.line.transition j t (.of ℂ)
          ((((P.cmVarietyUniformisation n).expMap z).left ≫ i.inv.left) ≫ π) = G.chart.basis z t
        rw [Category.assoc, eqn]
        exact G.chart.transition z j t (lands z j hj) (lands z t ht) }
  have par : L.picClass.ParallelogramLaw := by
    intro T x y
    let c := G.principal.line.picClass.pull π
    have law : c.ParallelogramLaw (A := (Over.pullback (complexBase K.val.toRingHom)).obj G.principal.group) := base.parallelogram_pull _ G.parallelogram
    change (c.pull i.inv.left).atPoint (x+y) + (c.pull i.inv.left).atPoint (x-y) +
      2 • (c.pull i.inv.left).atPoint (0 : T ⟶ Q) =
        2 • ((c.pull i.inv.left).atPoint x + (c.pull i.inv.left).atPoint y)
    simpa only [Pic.atPoint, ← Pic.pull_comp, ← Over.comp_left, add_comp,
      AddGrpObj.sub_comp, AddMonObj.zero_comp] using law (x ≫ i.inv) (y ≫ i.inv)
  apply exists_isomorphism_of_matching_coverFrames u (P.isProjEmbedding_cmVarietyBundle n)
    (P.parallelogramLaw_cmVarietyBundle n) par D.parallelogram F D.frame
  intro l hl z j t hj _
  obtain ⟨γ, hγ, rfl⟩ := mem_realLattice.mp (P.lattice_cmVarietyUniformisation n ▸ hl)
  change G.chart.basis (z + realImage γ) j * _ = G.chart.basis z j * _
  rw [G.chart.automorphy γ hγ z j (lands _ _ hj), D.automorphy γ hγ]
  ring

/-- The Rosati pairing of the cofinal principal generator, with the same CM
action as its half readings. Its complex class is identified by the marked frame. -/
theorem IntegralCMStage.rosati_of_markedIso {K : IntermediateField ℚ ℂ} [NumberField K]
    (G : IntegralCMStage P n K)
    (i : (Over.pullback (complexBase K.val.toRingHom)).obj G.principal.group ≅ Q)
    (mark : ∀ z, G.uniformisation.expMap z ≫ i.hom = (P.cmVarietyUniformisation n).expMap z) :
    letI := G.action
    ∀ (a : 𝓞 Eₙ) {T : Over (Spec (CommRingCat.of (𝓞 K)))} (x y : T ⟶ G.principal.group),
      G.principal.line.picClass.pairing (a • x) y = G.principal.line.picClass.pairing x (star a • y) := by
  let := G.action
  let π := ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app G.principal.group).left
  obtain ⟨w, hw, _⟩ := G.exists_markedLineFrame P n i mark
  have cls : ((G.principal.line.pull π).pull i.inv.left).picClass = (physicalSignedModel P n).line.picClass :=
    LineBundle.picClass_eq_iff.mpr ⟨w, hw⟩
  have : IsLinear (R := 𝓞 Eₙ) i.symm.inv := G.isLinear_of_markedExponential u i.hom mark (P.cmVarietyUniformisation_smul n)
  intro a T x y
  apply (physicalSignedLine_reference_laws P n G.principal.group i.symm G.principal.line ?_).2 a x y
  refine ⟨0, ?_⟩
  let X := (Over.pullback (complexBase K.val.toRingHom)).obj G.principal.group
  let c : Pic X.left := (G.principal.line.pull π).picClass
  let d : Pic (P.cmVariety n).left := (physicalSignedLine P n).line.picClass
  change c.pull i.inv.left = d at cls
  have eq : d.pull i.hom.left = c := by
    rw [← cls, ← Pic.pull_comp, ← Over.comp_left, i.hom_inv_id, Over.id_left, Pic.pull_id]
  have tr {S : Scheme.{0}} {A : Over S} [AddObj A] (l : Pic A.left) :
      l.pull (translation (0 : 𝟙_ _ ⟶ A)).left = l := by
    rw [show translation (0 : 𝟙_ _ ⟶ A) = 𝟙 A by simp [translation, AddMonObj.comp_zero],
      Over.id_left, Pic.pull_id]
  exact eq.trans (tr (A := X) c).symm

/-- A CM similitude on the actual principal stage pulls its line back to the
corresponding tensor power over the integers of the stage field. -/
theorem IntegralCMStage.similitude_of_markedIso {K : IntermediateField ℚ ℂ} [NumberField K]
    (G : IntegralCMStage P n K)
    (i : (Over.pullback (complexBase K.val.toRingHom)).obj G.principal.group ≅ Q)
    (mark : ∀ z, G.uniformisation.expMap z ≫ i.hom = (P.cmVarietyUniformisation n).expMap z)
    (b : 𝓞 Eₙ) {m : ℕ} (norm : b * star b = (m : 𝓞 Eₙ)) :
    letI := G.action
    (G.principal.line.pull (b • 𝟙 G.principal.group).left).IsIsomorphic (G.principal.line.pow m) := by
  let := G.action
  let A := G.principal.group
  let X := (Over.pullback (complexBase K.val.toRingHom)).obj A
  let π : X.left ⟶ A.left := ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app A).left
  let h := Variety.isGroupBaseChange_counit (O := 𝓞 Eₙ) (A := A) (complexBase K.val.toRingHom)
  let c : Pic A.left := G.principal.line.picClass
  let d : Pic (P.cmVariety n).left := (physicalSignedLine P n).line.picClass
  let f := b • 𝟙 A
  let f' := b • 𝟙 X
  let u₀ := b • 𝟙 Q
  have : IsLinear (R := 𝓞 Eₙ) i.hom := G.isLinear_of_markedExponential u i.hom mark (P.cmVarietyUniformisation_smul n)
  have sq : i.inv ≫ f' = u₀ ≫ i.inv := by
    apply (cancel_mono i.hom).mp
    rw [Category.assoc, IsLinear.smul_comp, Category.id_comp, ModuleObj.comp_smul,
      i.inv_hom_id, Category.assoc, i.inv_hom_id, Category.comp_id]
  have proj : f'.left ≫ π = π ≫ f.left := by
    have e := h.pointEquiv.map_smul b (𝟙 X)
    have ee : h.pointEquiv f' = h.pointEquiv (𝟙 X) ≫ f := by
      simpa only [f, ModuleObj.comp_smul, Category.comp_id] using e
    have e' := congrArg CommaMorphism.left ee
    change f'.left ≫ π = ((𝟙 X.left) ≫ π) ≫ f.left at e'
    simpa only [Category.id_comp] using e'
  have comm : i.inv.left ≫ π ≫ f.left = u₀.left ≫ i.inv.left ≫ π := by
    rw [← proj, ← Category.assoc, ← Over.comp_left, sq, Over.comp_left, Category.assoc]
  obtain ⟨w, hw, _⟩ := G.exists_markedLineFrame P n i mark
  have cls : (c.pull π).pull i.inv.left = d := LineBundle.picClass_eq_iff.mpr
    (show ((G.principal.line.pull π).pull i.inv.left).IsIsomorphic (physicalSignedLine P n).line from ⟨w, hw⟩)
  obtain ⟨v, hv, _⟩ := (physicalSignedLine P n).similitudeFrame P n b norm
  have geom : d.pull u₀.left = m • d := by
    simpa only [d, Pic.pull_picClass, LineBundle.picClass_pow] using LineBundle.picClass_eq_iff.mpr
      (show ((physicalSignedLine P n).line.pull u₀.left).IsIsomorphic ((physicalSignedLine P n).line.pow m) from ⟨v,hv⟩)
  let δ := c.pull f.left - m • c
  have refr : (δ.pull π).pull i.inv.left = 0 := by
    have hcom := congrArg (fun p ↦ c.pull p) comm
    simp only [Pic.pull_comp] at hcom
    change ((c.pull f.left - m • c).pull π).pull i.inv.left = 0
    rw [map_sub, map_sub, map_nsmul, map_nsmul, hcom, cls, geom, sub_self]
  have complex : δ.pull π = 0 := by
    let t := δ.pull π
    have eq : (t.pull i.inv.left).pull i.hom.left = 0 := by
      rw [show t.pull i.inv.left = 0 from refr, map_zero]
    rwa [← Pic.pull_comp, ← Over.comp_left, i.hom_inv_id, Over.id_left, Pic.pull_id] at eq
  let z : 𝟙_ _ ⟶ A := 0
  have zero : c.pull z.left = 0 := by
    have h1 : (LineBundle.one : LineBundle (Spec (CommRingCat.of (𝓞 K))) Unit).IsFrame 1 := by
      simp [LineBundle.IsFrame, LineBundle.IsSection, PointFn.IsRegularOn]
    exact (LineBundle.picClass_eq_iff.mpr ⟨_, G.principal.rigidified.mul h1.inv⟩).trans LineBundle.picClass_one
  have origin : δ.atPoint z = 0 := by
    have fix : z ≫ f = z := by simp [f, z]
    change (c.pull f.left - m • c).pull z.left = 0
    rw [map_sub, map_nsmul, ← Pic.pull_comp, ← Over.comp_left, fix, zero, smul_zero, sub_self]
  have law := sub_eq_zero.mp (eq_zero_of_complex_origin A δ ⟨origin, complex⟩)
  apply LineBundle.picClass_eq_iff.mp
  rw [LineBundle.picClass_pow]
  exact law

/-- Extend a prescribed frame on a section whenever the line is trivial. Divide
the two frames on the section and pull their ratio back from the base. -/
private theorem extend_frame_on_section {S X : Scheme.{0}} {p : X ⟶ S} {z : S ⟶ X} (hz : z ≫ p = 𝟙 S)
    {I : Type} {L : LineBundle X I} {v : I → PointFn X} (hv : L.IsFrame v)
    {r : I → PointFn S} (hr : (L.pull z).IsFrame r) :
    ∃ w : I → PointFn X, L.IsFrame w ∧ ∀ i (B : CommRingCat) (t : Spec B ⟶ S),
      LandsIn t ((L.pull z).opens i) → w i B (t ≫ z) = r i B t := by
  obtain ⟨c, hc⟩ := (hv.pull z).exists_eq_mul hr.1
  have top : ⊤ ≤ S.basicOpen c := le_of_cover (L.pull z).isOpenCover fun i B t hi _ ↦ by
    apply (PointFn.landsIn_basicOpen landsIn_top c).mpr
    exact isUnit_of_mul_isUnit_left ((hc i B t hi) ▸ hr.2 i B t hi)
  let a := (PointFn.ofSection c).pull p
  have reg (i) : a.IsRegularOn (L.opens i) :=
    ((PointFn.isRegularOn_ofSection c).pull p).mono (by simp)
  refine ⟨fun i ↦ a * v i, ⟨⟨fun i ↦ ?_, fun i j B t hi hj ↦ ?_⟩, fun i B t hi ↦ ?_⟩, ?_⟩
  · exact ((reg i).mul (hv.1.1 i)).mono (le_inf le_rfl le_rfl)
  · change a B t * v i B t = L.transition i j B t * (a B t * v j B t)
    rw [hv.1.2 i j B t hi hj, mul_left_comm]
  · exact ((PointFn.landsIn_basicOpen landsIn_top c).mp
      ((landsIn_top (t := t ≫ p)).mono top)).mul (hv.2 i B t hi)
  · intro i B t hi
    change PointFn.ofSection c B ((t ≫ z) ≫ p) * v i B (t ≫ z) = r i B t
    rw [Category.assoc, hz, Category.comp_id, hc i B t hi]
    rfl

/-- The locus where a section generates a line is open. If its restriction
along a morphism is a frame, the entire morphism factors through this open. -/
private theorem section_unit_open {S X : Scheme.{0}} {o : S ⟶ X} {I : Type}
    {L : LineBundle X I} {v : I → PointFn X} (hs : L.IsSection v)
    (ho : (L.pull o).IsFrame (fun i ↦ (v i).pull o)) :
    ∃ U : X.Opens, LandsIn o U ∧ ∀ {Y : Scheme.{0}} (j : Y ⟶ X), LandsIn j U →
      (L.pull j).IsFrame (fun i ↦ (v i).pull j) := by
  choose b hb using fun i ↦ (hs.1 i).exists_ofSection
  let U := ⨆ i, X.basicOpen (b i)
  have incl (i) : X.basicOpen (b i) ≤ U := le_iSup (fun j : I ↦ X.basicOpen (b j)) i
  have origin : LandsIn o U := by
    apply le_of_cover (L.pull o).isOpenCover
    intro i A t ht _
    apply landsIn_preimage.mpr
    apply LandsIn.mono _ (incl i)
    apply (PointFn.landsIn_basicOpen (landsIn_preimage.mp ht) _).mpr
    rw [hb i _ _ (landsIn_preimage.mp ht)]
    exact ho.2 i A t ht
  refine ⟨U,origin,fun j hit ↦ ⟨hs.pull j,?_⟩⟩
  intro i B t ht
  have hi := landsIn_preimage.mp ht
  change IsUnit (v i B (t ≫ j))
  rw [← hb i B _ hi, ← PointFn.landsIn_basicOpen hi]
  intro x hx
  let y := (t ≫ j) x
  have residue (openSet : X.Opens) : LandsIn (X.fromSpecResidueField y) openSet ↔ y ∈ openSet :=
    landsIn_iff_mem.trans ((congrArg (fun z : X ↦ z ∈ openSet) (X.fromSpecResidueField_apply y _)).to_iff)
  have yi : LandsIn (X.fromSpecResidueField y) (L.opens i) := (residue _).mpr (hi hx)
  obtain ⟨a,ha⟩ := TopologicalSpace.Opens.mem_iSup.mp (show y ∈ U from (hit.comp t) hx)
  have ya := (residue _).mpr ha
  have ya' := ya.mono (X.basicOpen_le _)
  have hu := (PointFn.landsIn_basicOpen ya' (b a)).mp ya
  rw [hb a _ _ ya'] at hu
  change y ∈ X.basicOpen (b i)
  apply (residue (X.basicOpen (b i))).mp
  apply (PointFn.landsIn_basicOpen yi (b i)).mpr
  rw [hb i _ _ yi,hs.2 i a _ _ yi ya']
  exact (L.isUnit_transition yi ya').mul hu

/-- A line with generating square and cube along a section is trivial on one
neighborhood of the entire section, in the prescribed rigidification. -/
theorem exists_rigidified_open_of_power_sections {S X : Scheme.{0}} {p : X ⟶ S} {o : S ⟶ X}
    (based : o ≫ p = 𝟙 S) {I : Type} (L : LineBundle X I)
    {r : I → PointFn S} (hr : (L.pull o).IsFrame r)
    (exts : ∀ n : ℕ, 2 ≤ n → ∃ t : (Fin n → I) → PointFn X, (L.pow n).IsSection t ∧
      ((L.pow n).pull o).IsFrame (fun i ↦ (t i).pull o)) :
    ∃ (U : X.Opens) (z : S ⟶ U), z ≫ U.ι = o ∧
      ∃ w : I → PointFn U, (L.pull U.ι).IsFrame w ∧ ∀ i (B : CommRingCat) (t : Spec B ⟶ S),
        LandsIn (t ≫ o) (L.opens i) → w i B (t ≫ z) = r i B t := by
  obtain ⟨v,hv,hvo⟩ := exts 2 (by decide)
  obtain ⟨v',hv',hvo'⟩ := exts 3 (by decide)
  obtain ⟨U₂,o₂,w₂⟩ := section_unit_open hv hvo
  obtain ⟨U₃,o₃,w₃⟩ := section_unit_open hv' hvo'
  let U := U₂ ⊓ U₃
  have has : LandsIn o U := landsIn_inf.mpr ⟨o₂,o₃⟩
  have range : Set.range o ⊆ Set.range U.ι := by
    rw [U.range_ι]
    rintro _ ⟨x,rfl⟩
    exact has (TopologicalSpace.Opens.mem_top x)
  let z := IsOpenImmersion.lift U.ι o range
  have fac : z ≫ U.ι = o := IsOpenImmersion.lift_fac ..
  have hit : LandsIn U.ι U := by simp [LandsIn]
  let ones : (LineBundle.one : LineBundle U Unit).IsFrame 1 := by
    simp [LineBundle.IsFrame, LineBundle.IsSection, PointFn.IsRegularOn]
  have vanish : ∀ (m : ℕ) (values : (Fin m → I) → PointFn U), ((L.pow m).pull U.ι).IsFrame values →
      m • (L.pull U.ι).picClass = 0 := by
    intro m values frame
    have h := (LineBundle.picClass_eq_iff.mpr ⟨_,frame.mul ones.inv⟩).trans LineBundle.picClass_one
    simpa only [← Pic.pull_picClass,LineBundle.picClass_pow,map_nsmul] using h
  have two := vanish 2 _ (w₂ U.ι (hit.mono inf_le_left))
  have three := vanish 3 _ (w₃ U.ι (hit.mono inf_le_right))
  have zero : (L.pull U.ι).picClass = 0 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl,add_nsmul,two,zero_add,one_nsmul] at three
    exact three
  obtain ⟨a,ha⟩ := LineBundle.exists_isFrame_of_picClass_eq_zero zero
  have hz : z ≫ U.ι ≫ p = 𝟙 S := by rw [← Category.assoc,fac,based]
  have rigid : ((L.pull U.ι).pull z).IsFrame r := by rwa [← LineBundle.pull_comp,fac]
  obtain ⟨w,hw,hw₀⟩ := extend_frame_on_section hz ha rigid
  refine ⟨U,z,fac,w,hw,fun i B t h ↦ hw₀ i B t ?_⟩
  exact landsIn_preimage.mpr (landsIn_preimage.mpr (by rwa [Category.assoc,fac]))

/-- Gluing the signed analytic bases in a regular frame on an open gives
one nonvanishing analytic function on the inverse image of that open. -/
theorem analyticBasis_on_framed_open {K E : Type} [Field K] [NumberField K]
    [Field E] [CMType E] [WeilData E] {σ : K →+* ℂ} {M : CubicalFibreModel (Spec (.of (𝓞 K)))}
    (C : SignedCharts σ M E) (U : M.X.Opens) {w : M.chart → PointFn U}
    (hw : (M.line.pull U.ι).IsFrame w) :
    ∃ H : (InfinitePlace E × Unit → ℂ) → ℂ,
      (∀ z, LandsIn (C.point z) U → AnalyticAt ℂ H z ∧ H z ≠ 0) ∧
      (∀ z i (x : Spec (.of ℂ) ⟶ U), x ≫ U.ι = C.point z → LandsIn (C.point z) (M.line.opens i) →
        H z = C.basis z i * w i _ x) ∧
      ∀ i, ∃ v : PointFn M.X, v.IsRegularOn (U ⊓ M.line.opens i) ∧
        (∀ (A : CommRingCat) (x : Spec A ⟶ U), v A (x ≫ U.ι) = w i A x) ∧
        ∀ a, LandsIn (C.point a) U → LandsIn (C.point a) (M.line.opens i) → H a = C.basis a i * v _ (C.point a) := by
  classical
  let lift {B : CommRingCat} (x : Spec B ⟶ M.X) (h : LandsIn x U) : Spec B ⟶ U :=
    IsOpenImmersion.lift U.ι x (by rw [U.range_ι]; rintro _ ⟨b,rfl⟩; exact h (TopologicalSpace.Opens.mem_top b))
  have fac {B : CommRingCat} (x : Spec B ⟶ M.X) (h : LandsIn x U) : lift x h ≫ U.ι = x :=
    IsOpenImmersion.lift_fac ..
  let v (i : M.chart) : PointFn M.X := fun B x ↦ if h : LandsIn x U then w i B (lift x h) else 0
  have reg (i) : (v i).IsRegularOn (U ⊓ M.line.opens i) := by
    intro A B φ x hit
    obtain ⟨ho,hi⟩ := landsIn_inf.mp hit
    have nat : lift (Spec.map φ ≫ x) (ho.comp _) = Spec.map φ ≫ lift x ho := by
      apply (cancel_mono U.ι).mp
      rw [fac _ (ho.comp _),Category.assoc,fac x ho]
    simp only [v,dite_eq_left ho,dite_eq_left (ho.comp _),nat]
    apply hw.1.1 i φ
    exact landsIn_preimage.mpr ((fac x ho).symm ▸ hi)
  choose J hJ using fun z ↦ M.line.exists_landsIn (C.point z)
  let H z := C.basis z (J z) * v (J z) _ (C.point z)
  have reads (z i) (ho : LandsIn (C.point z) U) (hi : LandsIn (C.point z) (M.line.opens i)) :
      H z = C.basis z i * v i _ (C.point z) := by
    let x := lift (C.point z) ho
    have occ (a) (ha : LandsIn (C.point z) (M.line.opens a)) :
        LandsIn x ((M.line.pull U.ι).opens a) := landsIn_preimage.mpr ((fac _ ho).symm ▸ ha)
    have tr := hw.1.2 (J z) i _ x (occ _ (hJ z)) (occ i hi)
    change w (J z) _ x = M.line.transition (J z) i _ (x ≫ U.ι) * w i _ x at tr
    rw [show x ≫ U.ι = C.point z from fac _ ho] at tr
    simp only [H,v,dite_eq_left ho]
    rw [tr,← mul_assoc,C.transition z _ i (hJ z) hi]
  refine ⟨H,?_,?_,?_⟩
  · intro z ho
    let i := J z
    have hi := hJ z
    obtain ⟨near,an⟩ := C.holomorphic z (reg i) (landsIn_inf.mpr ⟨ho,hi⟩)
    refine ⟨((C.analytic z i hi).mul an).congr ?_,?_⟩
    · exact near.mono fun y hy ↦ (reads y i (landsIn_inf.mp hy).1 (landsIn_inf.mp hy).2).symm
    · have land : LandsIn (lift (C.point z) ho) ((M.line.pull U.ι).opens i) :=
        landsIn_preimage.mpr ((fac _ ho).symm ▸ hi)
      exact mul_ne_zero (C.nonzero z i hi) (by
        simpa only [v,dite_eq_left ho] using (hw.2 i _ _ land).ne_zero)
  · intro z i x hx hi
    have ho : LandsIn (C.point z) U := hx ▸ landsIn_comp_incl
    have same : lift (C.point z) ho = x := (cancel_mono U.ι).mp ((fac _ ho).trans hx.symm)
    simpa only [v,dite_eq_left ho,same] using reads z i ho hi
  · intro i
    refine ⟨v i,reg i,?_,fun a ho hi ↦ reads a i ho hi⟩
    intro B x
    have ho : LandsIn (x ≫ U.ι) U := landsIn_comp_incl
    have eqx : lift (x ≫ U.ι) ho = x := (cancel_mono U.ι).mp (fac _ ho)
    simp only [v,dite_eq_left ho,eqx]

/-- The rigidification of the line induces the product rigidification on every tensor power. -/
theorem origin_power_frame {S X : Scheme.{0}} {z : S ⟶ X} {I : Type}
    (L : LineBundle X I) {r : I → PointFn S} (hr : (L.pull z).IsFrame r) (m : ℕ) :
    ((L.pow m).pull z).IsFrame (fun j B t ↦ ∏ a, r (j a) B t) := by
  have land (j : Fin m → I) (B : CommRingCat) (t : Spec B ⟶ S) (ht : LandsIn t (((L.pow m).pull z).opens j))
      (a : Fin m) : LandsIn t ((L.pull z).opens (j a)) :=
    landsIn_preimage.mpr ((landsIn_iInf _).mp (landsIn_preimage.mp ht) a)
  refine ⟨⟨fun j B C f t ht ↦ ?_, fun j k B t hj hk ↦ ?_⟩, fun j B t hj ↦ ?_⟩
  · rw [map_prod]
    exact Finset.prod_congr rfl fun a _ ↦ hr.1.1 (j a) f t (land _ _ _ ht a)
  · simp only [LineBundle.pull, LineBundle.pow, LineBundle.pi_transition, PointFn.pull,
      Finset.prod_apply, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun a _ ↦ hr.1.2 _ _ _ _ (land _ _ _ hj a) (land _ _ _ hk a)
  · exact IsUnit.prod_univ_iff.mpr fun a ↦ hr.2 _ _ _ (land _ _ _ hj a)

/-- The integral norm-similitude frame can be chosen with its prescribed value
on the entire arithmetic zero section. The same frame serves every prime. -/
theorem IntegralCMStage.exists_rigidifiedSimilitude {K : IntermediateField ℚ ℂ} [NumberField K]
    (G : IntegralCMStage P n K)
    (i : (Over.pullback (complexBase K.val.toRingHom)).obj G.principal.group ≅ Q)
    (mark : ∀ z, G.uniformisation.expMap z ≫ i.hom = (P.cmVarietyUniformisation n).expMap z)
    (b : 𝓞 Eₙ) {m : ℕ} (norm : b * star b = (m : 𝓞 Eₙ)) :
    letI := G.action
    let D := G.principal
    let N := (D.line.pull (b • 𝟙 D.group).left).mul (D.line.pow m).inv
    let z := (0 : 𝟙_ _ ⟶ D.group).left
    ∃ w : D.chart × (Fin m → D.chart) → PointFn D.group.left, N.IsFrame w ∧
      ∀ j (B : CommRingCat) (t : Spec B ⟶ Spec (CommRingCat.of (𝓞 K))), LandsIn t ((N.pull z).opens j) →
        w j B (t ≫ z) * (∏ a, D.rigidification (j.2 a) B t) = D.rigidification j.1 B t := by
  let := G.action
  let D := G.principal
  let f := b • 𝟙 D.group
  let z : 𝟙_ _ ⟶ D.group := 0
  let N := (D.line.pull f.left).mul (D.line.pow m).inv
  have fixed : z.left ≫ f.left = z.left := by
    rw [← Over.comp_left, show z ≫ f = z by simp [f,z]]
  have src : ((D.line.pull f.left).pull z.left).IsFrame D.rigidification := by
    have eq : (D.line.pull f.left).pull z.left = D.line.pull z.left :=
      (D.line.pull_comp f.left z.left).symm.trans (congrArg D.line.pull fixed)
    rw [eq]
    exact D.rigidified
  have tgt := origin_power_frame D.line D.rigidified m
  obtain ⟨v, hv⟩ := G.similitude_of_markedIso P n i mark b norm
  obtain ⟨w, hw, origin⟩ := extend_frame_on_section (p := D.group.hom) (z := z.left)
    (Over.w z) (L := N) hv (src.mul tgt.inv)
  refine ⟨w, hw, fun j B t ht ↦ ?_⟩
  have h := origin j B t ht
  change w j B (t ≫ z.left) = D.rigidification j.1 B t * Ring.inverse (∏ a, D.rigidification (j.2 a) B t) at h
  have hj := (landsIn_inf.mp (landsIn_preimage.mp ht)).2
  rw [h, mul_assoc, Ring.inverse_mul_cancel _ (tgt.2 j.2 B t (landsIn_preimage.mpr hj)), mul_one]

open Filter Topology

/-- On the full half-ideal lattice the value of a section in a periodic
analytic frame is constant, including across the boundaries of the charts. -/
private theorem periodic_frame_reading {K : IntermediateField ℚ ℂ} [NumberField K]
    (G : IntegralCMStage P n K) {I : Type} {L : LineBundle G.principal.group.left I}
    (F : CoverFrame G.chart.point L) {s : I → PointFn G.principal.group.left} (hs : L.IsSection s)
    (per : ∀ γ ∈ idealLattice Eₙ Unit, ∀ z j, LandsIn (G.chart.point z) (L.opens j) →
      F.value (z + realImage γ) j = F.value z j) :
    ∃ c : ℂ, ∀ z j, LandsIn (G.chart.point z) (L.opens j) → F.value z j * s j (.of ℂ) (G.chart.point z) = c := by
  let C := G.chart
  choose J hJ using fun z : W ↦ L.exists_landsIn (C.point z)
  let H (z : W) := F.value z (J z) * s (J z) (.of ℂ) (C.point z)
  have val (z : W) j (hj : LandsIn (C.point z) (L.opens j)) :
      H z = F.value z j * s j (.of ℂ) (C.point z) := by
    dsimp only [H]
    rw [hs.2 _ _ _ _ (hJ z) hj, ← mul_assoc, F.transition _ _ _ (hJ z) hj]
  have hol : Differentiable ℂ H := by
    intro z
    obtain ⟨near, analytic⟩ := C.holomorphic z (hs.1 (J z)) (hJ z)
    exact ((F.analytic _ _ (hJ z)).mul analytic).differentiableAt.congr_of_eventuallyEq
      (near.mono fun w hw ↦ val w (J z) hw)
  have mem : H ∈ RealComplexForm.thetaSpace (L := realLattice Eₙ Unit) 1 0 := by
    refine ⟨hol, fun l hl z ↦ ?_⟩
    obtain ⟨γ, hγ, rfl⟩ := mem_realLattice.mp hl
    have eq : C.point (z + realImage γ) = C.point z := C.point_period γ hγ z
    have same : H (z + realImage γ) = H z := by
      rw [val _ (J z) (eq ▸ hJ z), eq, per γ hγ _ _ (hJ z)]
    simpa using same
  have hdata : IsAppellHumbert (L := realLattice Eₙ Unit) 0 1 := by simp [isAppellHumbert_iff]
  exact ⟨H 0, fun z j hj ↦ (val z j hj).symm.trans (by simpa using hdata.apply_smul_of_nonpos mem z (by simp) 1)⟩

/-- The integral rigidified frame acts on the marked analytic coordinates by
the exact norm-similitude identity, with scalar one on every occupied chart. -/
theorem IntegralCMStage.exists_markedSimilitude {K : IntermediateField ℚ ℂ} [NumberField K]
    (G : IntegralCMStage P n K)
    (i : (Over.pullback (complexBase K.val.toRingHom)).obj G.principal.group ≅ Q)
    (mark : ∀ z, G.uniformisation.expMap z ≫ i.hom = (P.cmVarietyUniformisation n).expMap z)
    (b : 𝓞 Eₙ) {m : ℕ} (norm : b * star b = (m : 𝓞 Eₙ)) :
    letI := G.action
    let D := G.principal
    let N := (D.line.pull (b • 𝟙 D.group).left).mul (D.line.pow m).inv
    let zero := (0 : 𝟙_ _ ⟶ D.group).left
    ∃ w : D.chart × (Fin m → D.chart) → PointFn D.group.left, N.IsFrame w ∧
      (∀ j (B : CommRingCat) (t : Spec B ⟶ Spec (CommRingCat.of (𝓞 K))), LandsIn t ((N.pull zero).opens j) →
        w j B (t ≫ zero) * (∏ a, D.rigidification (j.2 a) B t) = D.rigidification j.1 B t) ∧
      ∀ z j, LandsIn (G.chart.point z) (N.opens j) →
        G.chart.basis (cmActionFock Eₙ Unit b z) j.1 * w j (.of ℂ) (G.chart.point z) =
          ∏ a, G.chart.basis z (j.2 a) := by
  let := G.action
  let D := G.principal
  let C := G.chart
  let f := b • 𝟙 D.group
  let B := cmActionFock Eₙ Unit b
  let N := (D.line.pull f.left).mul (D.line.pow m).inv
  obtain ⟨w, hw, origin⟩ := G.exists_rigidifiedSimilitude P n i mark b norm
  have lift (z) : C.point z ≫ f.left = C.point (B z) := by
    let e : W →+ (Over.mk (complexBase K.val.toRingHom) ⟶ D.group) := C.expMap
    change (e z ≫ f).left = (e (B z)).left
    rw [show e (B z) = b • e z from G.cm_marked b z]
    change (e z ≫ (b • 𝟙 D.group)).left = _
    rw [ModuleObj.comp_smul, Category.comp_id]
  let F : CoverFrame C.point D.line := ⟨C.basis, C.nonzero, C.analytic, C.transition⟩
  let T := F.pull f.left B lift
  let H : AnalyticPowerFrame D.line C.point 1 :=
    ⟨F.value, F.nonzero, F.analytic, fun z j k hj hk ↦ by
      rw [pow_one]
      exact F.transition z j k hj hk⟩
  let V := H.tensorPower m
  let U : CoverFrame C.point (D.line.pow m) := ⟨V.value, V.unit, V.analytic, fun z j k hj hk ↦ by
    have eq := V.changeChart z j k hj hk
    rw [pow_one] at eq
    exact eq⟩
  obtain ⟨c, hc⟩ := periodic_frame_reading P n G (T.ratio U) hw.1 (by
    intro γ hγ z j hj
    obtain ⟨h₁,h₂⟩ := landsIn_inf.mp hj
    have src : LandsIn (C.point (B z)) (D.line.opens j.1) := lift z ▸ landsIn_preimage.mp h₁
    have tgt (a) : LandsIn (C.point z) (D.line.opens (j.2 a)) := (landsIn_iInf _).mp h₂ a
    have normE : (b : Eₙ) * star (b : Eₙ) = (m : Eₙ) := by exact_mod_cast norm
    have mult := ahMultiplier_smul_cmDiag_eq_pow normE γ z
    change ahMultiplier ((b : Eₙ) • γ) (B z) = ahMultiplier γ z ^ m at mult
    change C.basis (B (z + realImage γ)) j.1 / (∏ a, C.basis (z + realImage γ) (j.2 a)) =
      C.basis (B z) j.1 / (∏ a, C.basis z (j.2 a))
    rw [map_add, cmActionFock_realImage, C.automorphy _ (smul_mem_idealLattice (coe_mem_Ô b) hγ) _ _ src, mult]
    simp only [C.automorphy γ hγ z _ (tgt _), Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_div_mul_left _ _ (pow_ne_zero _ (mul_ne_zero (inv_ne_zero (semichar_ne_zero _)) (Complex.exp_ne_zero _))))
  have val z j (hj : LandsIn (C.point z) (N.opens j)) :
      C.basis (B z) j.1 * w j (.of ℂ) (C.point z) = c * ∏ a, C.basis z (j.2 a) := by
    have h := hc z j hj
    have hn := U.nonzero z j.2 (landsIn_inf.mp hj).2
    change (∏ a, C.basis z (j.2 a)) ≠ 0 at hn
    change C.basis (B z) j.1 / (∏ a, C.basis z (j.2 a)) * w j (.of ℂ) (C.point z) = c at h
    field_simp [hn] at h
    linear_combination h
  obtain ⟨j, hj⟩ := D.line.exists_landsIn (C.point 0)
  have lands : LandsIn (C.point 0) (N.opens (j,fun _ ↦ j)) := landsIn_inf.mpr
    ⟨landsIn_preimage.mpr (by rw [lift, map_zero]; exact hj), (landsIn_iInf _).mpr fun _ ↦ hj⟩
  have zpt : C.point 0 = complexBase K.val.toRingHom ≫ (G.principal.model G.parallelogram).origin := C.point_zero
  have val0 := val 0 (j,fun _ ↦ j) lands
  have orig := origin (j,fun _ ↦ j) (.of ℂ) (complexBase K.val.toRingHom) (landsIn_preimage.mpr (zpt ▸ lands))
  have rid := C.rigidified j (landsIn_preimage.mpr (zpt ▸ hj))
  simp only [map_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin, zpt] at val0
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at orig
  let v := C.basis 0 j
  let r := D.rigidification j (.of ℂ) (complexBase K.val.toRingHom)
  let h := w (j,fun _ ↦ j) (.of ℂ) (complexBase K.val.toRingHom ≫ (G.principal.model G.parallelogram).origin)
  change v * h = c * v ^ m at val0
  change h * r ^ m = r at orig
  change v * r = 1 at rid
  have one : c = 1 := calc
    c = c * (v * r) ^ m := by rw [rid, one_pow, mul_one]
    _ = v * r := by rw [mul_pow, ← mul_assoc, ← val0, mul_assoc, orig]
    _ = 1 := rid
  exact ⟨w, hw, origin, fun z j hj ↦ by simpa only [one, one_mul] using val z j hj⟩

end StageFrame

end ERH.VacuumDescent.CubicalFibreModel
