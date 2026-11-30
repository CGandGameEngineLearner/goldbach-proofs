import New.Derivatives.Vacuum.PhysicalCMArithmeticModel
import New.Derivatives.Vacuum.PhysicalSignedFrame
import New.Derivatives.Vacuum.PhysicalRosatiEndpoint
import New.Derivatives.Vacuum.SignedChartsTraceOneQuadratic

/-! # The trace-one square of the marked signed line -/

noncomputable section

open CategoryTheory AlgebraicGeometry New New.Variety New.Space NumberField Filter Topology
open scoped MonoidalCategory

namespace ERH.VacuumDescent.CubicalFibreModel

/-- The trace-one relation in the polarization determines the square frame, even
when the Picard group has two-torsion. The two required multiplication laws are
the zero and doubling frames of the same rigidified model. -/
theorem exists_traceOneSquare_frame_of_rosati {B : Scheme.{0}} (M : CubicalFibreModel B)
    {O : Type} [CommRing O] [StarRing O] [ModuleObj O M.group] (b : O) (trace : b + star b = 1)
    (cube : M.line.picClass.CubeLaw)
    (adj : M.line.picClass.pairing (b • 𝟙 M.group) (𝟙 M.group) =
      M.line.picClass.pairing (𝟙 M.group) (star b • 𝟙 M.group)) :
    ∃ w, (M.traceOneSquareBundle (b • 𝟙 M.group).left ((1 + b) • 𝟙 M.group).left).IsFrame w := by
  let x := 𝟙 M.group
  let l := M.line.picClass
  have mul (n : ℕ) : l.atPoint (n • x) = n ^ 2 • l := by
    have eq := LineBundle.picClass_eq_iff.mpr
      (show (M.line.pow (n ^ 2)).IsIsomorphic (M.line.pull (n • x).left) from ⟨M.frame n, M.cubical n⟩)
    simpa only [l, Pic.atPoint, Pic.pull_picClass, LineBundle.picClass_pow] using eq.symm
  have zero : l.atPoint (0 : M.group ⟶ M.group) = 0 := by simpa using mul 0
  have twice : l.atPoint (x + x) = 4 • l := by simpa only [two_smul, Nat.reducePow] using mul 2
  have idval : l.atPoint x = l := by simp [x, Pic.atPoint]
  have diag := cube.pairing_add_left (b • x) (star b • x) x
  rw [← add_smul, trace, one_smul] at diag
  have eq : l.pairing (star b • x) x = l.pairing (b • x) x :=
    (pairing_comm _ _).trans adj.symm
  change l.pairing x x = l.pairing (b • x) x + l.pairing (star b • x) x at diag
  rw [eq] at diag
  simp only [Pic.pairing, add_comm (b • x) x, zero, idval, twice, add_zero] at diag
  apply LineBundle.exists_isFrame_of_picClass_eq_zero
  change (M.line.pow 4).picClass + ((M.line.pull (b • x).left).pow 2).picClass +
    -((M.line.pull ((1 + b) • x).left).pow 2).picClass = 0
  simp only [LineBundle.picClass_pow, ← Pic.pull_picClass, add_smul, one_smul]
  change 4 • l + 2 • l.atPoint (b • x) + -(2 • l.atPoint (x + b • x)) = 0
  linear_combination (norm := module) diag

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] (P : Parameters k) (s : ℕ)

/-- The diagonal Rosati pairing depends only on the trace-one condition. If
both b and t have trace one, their difference is a minus its conjugate for
a = b * star t. The two cross terms therefore cancel integrally. -/
theorem traceOne_pairing_eq {S : Scheme.{0}} {A T : Over S} [AddObj A]
    {O : Type} [CommRing O] [StarRing O] [ModuleObj O A] {l : Pic A.left}
    (cube : l.CubeLaw) (x : T ⟶ A)
    (adj : ∀ a : O, l.pairing (a • x) x = l.pairing x (star a • x))
    {b t : O} (hb : b + star b = 1) (ht : t + star t = 1) :
    l.pairing (b • x) x = l.pairing (t • x) x := by
  let a := b * star t
  have sum : b + star a = t + a := by
    dsimp [a]
    rw [star_mul, star_star]
    linear_combination t * hb - b * ht
  have h := congrArg (fun r : O ↦ l.pairing (r • x) x) sum
  simp only [add_smul, cube.pairing_add_left] at h
  have eq := (adj a).trans (pairing_comm x _)
  rw [← eq] at h
  exact add_right_cancel h

/-- Pull a scalar diagonal of the Poincaré class back along any test point. -/
private theorem scalar_pairing_at {S : Scheme.{0}} {A T : Over S} [AddObj A]
    {O : Type} [Ring O] [ModuleObj O A] (l : Pic A.left) (b : O) (x : T ⟶ A) :
    (l.pairing (b • 𝟙 A) (𝟙 A)).pull x.left = l.pairing (b • x) x := by
  simp [Pic.atPoint, Pic.pairing, ← Pic.pull_comp, ← Over.comp_left, comp_add, ModuleObj.comp_smul]

private theorem scalar_pairing_baseChange {S S' : Scheme.{0}} {A : Over S} {X : Over S'} [AddObj A] [AddObj X]
    {O : Type} [Ring O] [ModuleObj O A] [ModuleObj O X] {f : S' ⟶ S} {π : (Over.map f).obj X ⟶ A}
    (cart : IsGroupBaseChange (R := O) f π) (l : Pic A.left) (b : O) :
    (l.pairing (b • 𝟙 A) (𝟙 A)).pull π.left = (l.pull π.left).pairing (A := X) (b • 𝟙 X) (𝟙 X) := by
  have point (x : X ⟶ X) : (l.pull π.left).atPoint (A := X) x = l.atPoint (cart.pointEquiv x) :=
    (Pic.pull_comp _ _ _).symm
  have idval : cart.pointEquiv (𝟙 X) = π := by
    apply Over.OverMorphism.ext
    simp [IsGroupBaseChange.pointEquiv_apply]
  rw [scalar_pairing_at l b π]
  simp only [Pic.pairing, point, map_add, map_smul, map_zero, idval]

/-- The normalized diagonal graph of every integral trace-one scalar is the
chosen signed line on the specified half-ideal group. -/
theorem physicalSignedLine_traceOnePairing (b : 𝓞 (P.E s)) (trace : b + star b = 1) :
    (physicalSignedLine P s).line.picClass.pairing (b • 𝟙 (P.cmVariety s)) (𝟙 _) =
      (physicalSignedLine P s).line.picClass := by
  let D := physicalSignedLine P s
  exact (traceOne_pairing_eq D.cube (𝟙 _) (fun a ↦ D.rosati P s a _ _) trace
    (show traceOneStarInt (P.E s) + star (traceOneStarInt (P.E s)) = 1 by rw [star_traceOneStarInt]; ring)).trans
    (traceOneGraphClass_eq_physicalSignedLine P s D.quotient)

/-- The diagonal identity descends to the specified arithmetic signed class. -/
theorem traceOnePairing_of_signedClass {K : IntermediateField ℚ ℂ} [NumberField K]
    (A : Over (Spec (.of K))) [IsAbelianScheme A] [ModuleObj (𝓞 (P.E s)) A]
    {π : (Over.map (specMap K.val.toRingHom)).obj (P.cmVariety s) ⟶ A}
    (cart : IsGroupBaseChange (R := 𝓞 (P.E s)) _ π) (l : Pic A.left)
    (signed : Pic.pull π.left l = (physicalSignedLine P s).line.picClass)
    (b : 𝓞 (P.E s)) (trace : b + star b = 1) : l.pairing (b • 𝟙 A) (𝟙 A) = l := by
  have : GeometricallyIntegral A.hom := IsAbelianScheme.geometricallyIntegral A
  apply sub_eq_zero.mp
  apply Pic.eq_zero_of_pull_field_eq_zero K.val.toRingHom A.hom cart.isPullback
  rw [map_sub, scalar_pairing_baseChange cart, signed, physicalSignedLine_traceOnePairing P s b trace, sub_self]

/-- Descent over the integers uses the frame at zero in addition to the
complex class. It preserves the unsquared signed characteristic. -/
theorem IntegralCMStage.traceOnePairing {K : IntermediateField ℚ ℂ} [NumberField K]
    (G : IntegralCMStage P s K)
    (j : (Over.pullback (complexBase K.val.toRingHom)).obj G.principal.group ≅ P.cmVariety s)
    (mark : ∀ z, G.uniformisation.expMap z ≫ j.hom = (P.cmVarietyUniformisation s).expMap z)
    (b : 𝓞 (P.E s)) (trace : b + star b = 1) :
    letI := G.action
    G.principal.line.picClass.pairing (b • 𝟙 G.principal.group) (𝟙 _) = G.principal.line.picClass := by
  let := G.action
  let A := G.principal.group
  let π := (Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app A
  let cart := Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := A) (complexBase K.val.toRingHom)
  let l := G.principal.line.picClass
  let d := (physicalSignedLine P s).line.picClass
  have : IsLinear (R := 𝓞 (P.E s)) j.hom := G.isLinear_of_markedExponential
    (P.cmVarietyUniformisation s) j.hom mark (P.cmVarietyUniformisation_smul s)
  obtain ⟨w, hw, _⟩ := G.exists_markedLineFrame P s j mark
  have reverse : (l.pull π.left).pull j.inv.left = d :=
    LineBundle.picClass_eq_iff.mpr (show ((G.principal.line.pull π.left).pull j.inv.left).IsIsomorphic
      (physicalSignedLine P s).line from ⟨w, hw⟩)
  have cls : d.pull j.hom.left = l.pull π.left := by
    rw [← reverse, ← Pic.pull_comp, ← Over.comp_left, j.hom_inv_id, Over.id_left, Pic.pull_id]
  let δ := l.pairing (b • 𝟙 A) (𝟙 A) - l
  have complex : δ.pull π.left = 0 := by
    change (l.pairing (b • 𝟙 A) (𝟙 A) - l).pull π.left = 0
    rw [map_sub, scalar_pairing_baseChange cart, ← cls]
    have diag := congrArg (Pic.pull j.hom.left) (physicalSignedLine_traceOnePairing P s b trace)
    change (d.pairing (b • 𝟙 _) (𝟙 _)).pull j.hom.left = d.pull j.hom.left at diag
    rw [scalar_pairing_at] at diag
    apply sub_eq_zero.mpr
    simpa only [Pic.pairing, Pic.atPoint, ← Pic.pull_comp, ← Over.comp_left,
      AddMonObj.add_comp, IsLinear.smul_comp, Category.id_comp, AddMonObj.zero_comp] using diag
  let z : 𝟙_ _ ⟶ A := 0
  have origin : l.pull z.left = 0 := by
    have unit : (LineBundle.one : LineBundle (Spec (.of (𝓞 K))) Unit).IsFrame 1 := by
      simp [LineBundle.IsFrame, LineBundle.IsSection, PointFn.IsRegularOn]
    exact (LineBundle.picClass_eq_iff.mpr ⟨_, G.principal.rigidified.mul unit.inv⟩).trans LineBundle.picClass_one
  apply sub_eq_zero.mp
  apply Pic.eq_zero_of_pull_abelian_fibre_eq_zero (K.val.toRingHom.comp (algebraMap (𝓞 K) K))
    (K.val.injective.comp (RingOfIntegers.coe_injective (K := K))) A
    (CategoryTheory.IsPullback.of_hasPullback A.hom (complexBase K.val.toRingHom)) _ complex
  change δ.pull z.left = 0
  change (l.pairing (b • 𝟙 A) (𝟙 A) - l).pull z.left = 0
  rw [map_sub, scalar_pairing_at, origin]
  simp [z, Pic.pairing]

/-- The unsquared tensor identity of a rigidified signed class. -/
theorem traceOne_isomorphism_of_diagonal {S : Scheme.{0}} {A : Over S} [AddObj A]
    {O : Type} [Ring O] [ModuleObj O A] {J : Type} (L : LineBundle A.left J) (b : O)
    (zero : L.picClass.atPoint (0 : A ⟶ A) = 0)
    (graph : L.picClass.pairing (b • 𝟙 A) (𝟙 A) = L.picClass) :
    ((L.pow 2).mul (L.pull (b • 𝟙 A).left)).IsIsomorphic (L.pull ((1 + b) • 𝟙 A).left) := by
  apply LineBundle.picClass_eq_iff.mp
  let l := L.picClass
  have eq := graph
  rw [Pic.pairing, zero, add_zero, add_comm (b • 𝟙 A),
    show L.picClass.atPoint (𝟙 A) = l by simp [l, Pic.atPoint]] at eq
  simp only [LineBundle.picClass_mul, LineBundle.picClass_pow, ← Pic.pull_picClass, add_smul, one_smul]
  change 2 • l + l.atPoint (b • 𝟙 A) = l.atPoint (𝟙 A + b • 𝟙 A)
  linear_combination (norm := module) -eq

/-- The integral frame before squaring, at any trace-one scalar and on
the same marked model as the normalized coefficient comparison. -/
theorem IntegralCMStage.traceOneFrame {K : IntermediateField ℚ ℂ} [NumberField K]
    (G : IntegralCMStage P s K)
    (j : (Over.pullback (complexBase K.val.toRingHom)).obj G.principal.group ≅ P.cmVariety s)
    (mark : ∀ z, G.uniformisation.expMap z ≫ j.hom = (P.cmVarietyUniformisation s).expMap z)
    (b : 𝓞 (P.E s)) (trace : b + star b = 1) :
    letI := G.action
    ((G.principal.line.pow 2).mul (G.principal.line.pull (b • 𝟙 G.principal.group).left)).IsIsomorphic
      (G.principal.line.pull ((1 + b) • 𝟙 G.principal.group).left) := by
  let := G.action
  apply traceOne_isomorphism_of_diagonal G.principal.line b _ (G.traceOnePairing P s j mark b trace)
  let A := G.principal.group
  let L := G.principal.line
  have base : (L.pull (0 : 𝟙_ _ ⟶ A).left).picClass = 0 := by
    have unit : (LineBundle.one : LineBundle (Spec (.of (𝓞 K))) Unit).IsFrame 1 := by
      simp [LineBundle.IsFrame, LineBundle.IsSection, PointFn.IsRegularOn]
    exact (LineBundle.picClass_eq_iff.mpr ⟨_, G.principal.rigidified.mul unit.inv⟩).trans LineBundle.picClass_one
  let π : A ⟶ Over.mk (𝟙 _) := Over.homMk A.hom
  change L.picClass.atPoint (0 : A ⟶ A) = 0
  rw [← show π ≫ (0 : 𝟙_ _ ⟶ A) = (0 : A ⟶ A) by simp, Pic.atPoint,
    Over.comp_left, Pic.pull_comp, Pic.pull_picClass, base, map_zero]

/-- The actual signed line on the named half-ideal variety has the trace-one
square frame for every integral CM integer of trace one. -/
theorem physicalSignedModel_traceOneSquare_frame (b : 𝓞 (P.E s)) (trace : b + star b = 1) :
    ∃ w, ((physicalSignedModel P s).traceOneSquareBundle
      (b • 𝟙 (P.cmVariety s)).left ((1 + b) • 𝟙 (P.cmVariety s)).left).IsFrame w := by
  let _ : ModuleObj (𝓞 (P.E s)) (physicalSignedModel P s).group := inferInstanceAs (ModuleObj _ (P.cmVariety s))
  exact exists_traceOneSquare_frame_of_rosati (M := physicalSignedModel P s)
    (O := 𝓞 (P.E s)) b trace (physicalSignedLine P s).cube ((physicalSignedLine P s).rosati P s b _ _)

/-- Descend the square frame to any number-field realization of the signed
line with its cartesian CM marking. The realization need only be given by its
class. -/
theorem exists_traceOneSquare_frame_of_signedClass
    {K : IntermediateField ℚ ℂ} [NumberField K] (A : Over (Spec (CommRingCat.of K)))
    [IsAbelianScheme A] [ModuleObj (𝓞 (P.E s)) A]
    {π : (Over.map (specMap K.val.toRingHom)).obj (P.cmVariety s) ⟶ A}
    (cart : IsGroupBaseChange (R := 𝓞 (P.E s)) _ π)
    {J : Type} (L : LineBundle A.left J)
    (signed : Pic.pull π.left L.picClass = (physicalSignedLine P s).line.picClass)
    (b : 𝓞 (P.E s)) (trace : b + star b = 1) :
    ∃ w, (((L.pow 4).mul ((L.pull (b • 𝟙 A).left).pow 2)).mul
      ((L.pull ((1 + b) • 𝟙 A).left).pow 2).inv).IsFrame w := by
  let X := P.cmVariety s
  have comm (a : 𝓞 (P.E s)) : (a • 𝟙 X).left ≫ π.left = π.left ≫ (a • 𝟙 A).left := by
    have eq : cart.pointEquiv (a • 𝟙 X) = cart.pointEquiv (𝟙 X) ≫ (a • 𝟙 A) := by
      simpa only [ModuleObj.comp_smul, Category.comp_id] using cart.pointEquiv.map_smul a (𝟙 X)
    have e := congrArg CommaMorphism.left eq
    change (a • 𝟙 X).left ≫ π.left = (𝟙 X.left ≫ π.left) ≫ (a • 𝟙 A).left at e
    simpa only [Category.id_comp] using e
  obtain ⟨w, hw⟩ := physicalSignedModel_traceOneSquare_frame P s b trace
  have one : (LineBundle.one : LineBundle X.left Unit).IsFrame 1 := by
    simp [LineBundle.IsFrame, LineBundle.IsSection, PointFn.IsRegularOn]
  have cls := (LineBundle.picClass_eq_iff.mpr ⟨_, hw.mul one.inv⟩).trans LineBundle.picClass_one
  have : GeometricallyIntegral A.hom := IsAbelianScheme.geometricallyIntegral A
  apply LineBundle.exists_isFrame_of_picClass_eq_zero
  apply Pic.eq_zero_of_pull_field_eq_zero K.val.toRingHom A.hom cart.isPullback
  let l := (physicalSignedLine P s).line
  change (l.pow 4).picClass + ((l.pull (b • 𝟙 X).left).pow 2).picClass +
    -((l.pull ((1 + b) • 𝟙 X).left).pow 2).picClass = 0 at cls
  change Pic.pull π.left ((L.pow 4).picClass + ((L.pull (b • 𝟙 A).left).pow 2).picClass +
    -((L.pull ((1 + b) • 𝟙 A).left).pow 2).picClass) = 0
  simp only [LineBundle.picClass_pow, ← Pic.pull_picClass] at cls ⊢
  rw [map_add, map_add, map_neg, map_nsmul, map_nsmul, map_nsmul,
    ← Pic.pull_comp, ← Pic.pull_comp, ← comm, ← comm, Pic.pull_comp, Pic.pull_comp, signed]
  exact cls

/-- On the cofinal arithmetic stage the normalized reading of the integral
square frame agrees with the marked analytic basis on every chart at zero. -/
theorem IntegralCMStage.exists_markedTraceOneSquare {K : IntermediateField ℚ ℂ} [NumberField K]
    (G : IntegralCMStage P s K)
    (j : (Over.pullback (complexBase K.val.toRingHom)).obj G.principal.group ≅ P.cmVariety s)
    (mark : ∀ z, G.uniformisation.expMap z ≫ j.hom = (P.cmVarietyUniformisation s).expMap z)
    (b : 𝓞 (P.E s)) (trace : b + star b = 1) :
    letI := G.action
    let M := G.principal.model G.parallelogram
    ∃ w, (M.traceOneSquareBundle (b • 𝟙 G.principal.group).left ((1 + b) • 𝟙 G.principal.group).left).IsFrame w ∧
      ∀ i, LandsIn (G.chart.point 0) (M.line.opens i) →
      ∀ᶠ z in 𝓝 0,
        let B := cmActionFock (P.E s) Unit b
        let g := fun v ↦ G.chart.basis v i / G.chart.basis 0 i
        (g z ^ 2 * g (B z) / g (z + B z)) ^ 2 =
          w ((fun _ ↦ i, fun _ ↦ i), fun _ ↦ i) (.of ℂ) (G.chart.point 0) /
          w ((fun _ ↦ i, fun _ ↦ i), fun _ ↦ i) (.of ℂ) (G.chart.point z) := by
  let := G.action
  let M := G.principal.model G.parallelogram
  let _ : ModuleObj (𝓞 (P.E s)) M.group := G.action
  obtain ⟨w, hw⟩ := exists_traceOneSquare_frame_of_rosati M b trace G.cube
    (G.rosati_of_markedIso P s j mark b _ _)
  have cm (a : 𝓞 (P.E s)) (z) : G.chart.point z ≫ (a • 𝟙 G.principal.group).left =
      G.chart.point (cmActionFock (P.E s) Unit a z) := by
    let e : (P.Φ s × Unit → ℂ) →+ (Over.mk (complexBase K.val.toRingHom) ⟶ G.principal.group) := G.chart.expMap
    change (e z ≫ (a • 𝟙 G.principal.group)).left = (e _).left
    rw [show e (cmActionFock (P.E s) Unit a z) = a • e z from G.cm_marked a z,
      ModuleObj.comp_smul, Category.comp_id]
  refine ⟨w, hw, fun i hi ↦ G.chart.traceOneSquare_normalized_eq b trace (cm b) (fun z ↦ ?_) hw hi⟩
  apply (cm (1 + b) z).trans
  congr 1
  ext q
  simp [cmActionFock_apply]

end ERH.VacuumDescent.CubicalFibreModel
