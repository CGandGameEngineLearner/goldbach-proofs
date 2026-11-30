import New.Derivatives.Vacuum.AlgebraicThetaPowers
import Lib.Shimura.AbelianScheme.GlobalGoodLineBundle
import Lib.Shimura.AbelianScheme.TotalSpaceIntegral
import New.Derivatives.Vacuum.CubicalFibreUniformisationIso
import New.Derivatives.Vacuum.MarkedGenericFibre
import New.Derivatives.Vacuum.TranslatedGraphPolarization
import New.Derivatives.Vacuum.ReferenceFrameCoordinates
import New.Derivatives.Vacuum.SignedDivisionCommutator
import New.Derivatives.Vacuum.ThetaModelFrame

/-! # Integral readings of the principal stage from a marked reference power -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits New New.Space NumberField
open scoped MonoidalCategory
open New.Variety CategoryTheory.CartesianMonoidalCategory

namespace ERH.VacuumDescent.CubicalFibreModel

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- A primitive marked integral generator together with the cube law on its
own line over its coefficient field. -/
structure IntegralCMStage (P : Parameters k) (n : ℕ) (T : IntermediateField ℚ ℂ) [NumberField T]
    extends MarkedPrincipalCMStage P n T where
  cube : principal.line.picClass.CubeLaw

/-- The stage is obtained by extension of the original integral CM group. The
Cartesian projection is linear for the full CM order on all test schemes. -/
def IntegralCMStage.IsBaseChangeOf {P : Parameters k} {n : ℕ} {K T : IntermediateField ℚ ℂ}
    [NumberField K] [NumberField T] (G : IntegralCMStage P n T)
    (A : Over (Spec (CommRingCat.of (𝓞 K)))) [IsAbelianScheme A] [ModuleObj (𝓞 (P.E n)) A] : Prop :=
  letI := G.action
  ∃ (j : K ≤ T) (π : (Over.map (specMap (ringOfIntegersIncl j))).obj G.principal.group ⟶ A),
    IsGroupBaseChange (R := 𝓞 (P.E n)) _ π

/-- Signed coordinates of the actual integral basis on its marked complex fibre. -/
abbrev MarkedPrincipalCMStage.chart {P : Parameters k} {s : ℕ} {K : IntermediateField ℚ ℂ} [NumberField K]
    (G : MarkedPrincipalCMStage P s K) :=
  signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K.val.toRingHom)
    (M := G.principal.model G.parallelogram) G.uniformisation G.lattice G.principal.isSection G.divisor

/-- Retain the particular complex fibre and exponential when the arithmetic
coefficient field is enlarged to principalize the line. -/
private theorem exists_markedFibreIso {K T : IntermediateField ℚ ℂ} (j : K ≤ T)
    {B : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    {D : CubicalFibreModel (Spec (CommRingCat.of (𝓞 T)))} {V : Type} [FinComplexSpace V]
    (proj : D.group.left ⟶ B.group.left)
    (pb : IsPullback proj D.group.hom B.group.hom (specMap (ringOfIntegersIncl j)))
    (u : Uniformisation ((Over.pullback (complexBase K.val.toRingHom)).obj B.group) V)
    (v : Uniformisation ((Over.pullback (complexBase T.val.toRingHom)).obj D.group) V)
    (mark : ∀ z, (markedExpMap (M := D) v z).left ≫ proj = (markedExpMap (M := B) u z).left) :
    ∃ i : (Over.pullback (complexBase T.val.toRingHom)).obj D.group ≅
        (Over.pullback (complexBase K.val.toRingHom)).obj B.group,
      ∀ z, v.expMap z ≫ i.hom = u.expMap z := by
  let q := pullback.fst D.group.hom (complexBase T.val.toRingHom)
  have comp : complexBase T.val.toRingHom ≫ specMap (ringOfIntegersIncl j) = complexBase K.val.toRingHom := by
    rw [complexBase, specMap, specMap, ← Spec.map_comp]
    rfl
  have sq : IsPullback (q ≫ proj) (pullback.snd D.group.hom (complexBase T.val.toRingHom))
      B.group.hom (complexBase K.val.toRingHom) := by
    rw [← comp]
    exact (IsPullback.of_hasPullback _ _).paste_horiz pb
  let i : (Over.pullback (complexBase T.val.toRingHom)).obj D.group ≅
      (Over.pullback (complexBase K.val.toRingHom)).obj B.group :=
    Over.isoMk sq.isoPullback sq.isoPullback_hom_snd
  refine ⟨i, fun z ↦ Over.OverMorphism.ext (pullback.hom_ext ?_ ?_)⟩
  · change (v.expMap z).left ≫ sq.isoPullback.hom ≫ _ = _
    rw [sq.isoPullback_hom_fst]
    let hD := Variety.isGroupBaseChange_counit (O := ℤ) (A := D.group) (complexBase T.val.toRingHom)
    let hB := Variety.isGroupBaseChange_counit (O := ℤ) (A := B.group) (complexBase K.val.toRingHom)
    have hm := mark z
    change (complexPointEquiv (M := D) hD (v.expMap z)).left ≫ proj =
      (complexPointEquiv (M := B) hB (u.expMap z)).left at hm
    rw [complexPointEquiv_left hD, complexPointEquiv_left hB, Category.assoc] at hm
    exact hm
  · exact Over.w (v.expMap z ≫ i.hom) |>.trans (Over.w (u.expMap z)).symm

/-- A complex translate of the reference can present its marked polarization. -/
theorem exists_integralCMStage_over_translatedReference
    {K : IntermediateField ℚ ℂ} [NumberField K] {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {P : Parameters k} {n : ℕ}
    (A : Over (Spec (CommRingCat.of (𝓞 K)))) [IsAbelianScheme A] [ModuleObj (𝓞 (P.E n)) A]
    {J : Type} (R : LineBundle A.left J) (cube : R.picClass.CubeLaw)
    (u : Uniformisation ((Over.pullback (complexBase K.val.toRingHom)).obj A) (P.Φ n × Unit → ℂ))
    (lat : u.lattice = realLattice (P.E n) Unit)
    (cm : ∀ (a : 𝓞 (P.E n)) z, u.expMap (cmActionFock (P.E n) Unit a z) = a • u.expMap z)
    {d : ℕ} (hd : d ≠ 0) (coeff : IntermediateField ℚ ℂ) [NumberField coeff] :
    let X := (Over.pullback (complexBase K.val.toRingHom)).obj A
    let π := ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app A).left
    ∀ (x : ComplexPoint X) {I : Type} (N : LineBundle X.left I), N.picClass =
      ((R.pull π).pull (translation x).left).picClass →
    HasPolarizedProjectivePower (E := P.E n) N (atGeneric (O := ℂ) u.expMap) d →
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F), K ≤ F ∧ coeff ≤ F ∧
      ∀ (T : IntermediateField ℚ ℂ) [NumberField T], F ≤ T → ∃ G : IntegralCMStage P n T,
        G.IsBaseChangeOf A ∧ ∃ i : (Over.pullback (complexBase T.val.toRingHom)).obj G.principal.group ≅ X,
          ∀ z, G.uniformisation.expMap z ≫ i.hom = u.expMap z := by
  intro X π x I N ref power
  obtain ⟨I', L, r, hr, par, symm, graph, mark⟩ :=
    exists_principalCMGraph_of_translatedReference (P := P) (n := n) A R cube u lat cm x N ref hd power
  let B := ofParallelogram A L r hr par
  let : ModuleObj (𝓞 (P.E n)) B.group := inferInstanceAs (ModuleObj (𝓞 (P.E n)) A)
  have cub : L.picClass.CubeLaw := graph ▸ traceOneGraphClass_cubeLaw (E := P.E n) cube
  obtain ⟨F, _, h, models⟩ := mark
  let : NumberField ↥(F ⊔ coeff) := { to_finiteDimensional := IntermediateField.finiteDimensional_sup F coeff }
  refine ⟨F ⊔ coeff, inferInstance, h.trans le_sup_left, le_sup_right, fun T _ j ↦ ?_⟩
  let jF : F ≤ T := le_sup_left.trans j
  obtain ⟨b, law, v, lat', proj, cm', div, _⟩ := models T jF
  let f := specMap (ringOfIntegersIncl (h.trans jF))
  have hg := Variety.isGroupBaseChange_counit (O := 𝓞 (P.E n)) (A := B.group) f
  have cubeT : (B.line.pull (pullback.fst B.group.hom f)).picClass.CubeLaw (A := (Over.pullback f).obj B.group) := by
    rw [← Pic.pull_picClass]
    exact hg.cubeLaw_pull B.line.picClass cub
  refine ⟨⟨⟨PrincipalThetaModel.ofBaseChange B.group B.line (h.trans jF) B.rigidification B.rigidified symm b,
    inferInstanceAs (ModuleObj (𝓞 (P.E n)) (PrincipalThetaModel.groupOver B.group (h.trans jF))),
    law, v, lat', cm', div⟩, cubeT⟩, ⟨h.trans jF, _, hg⟩, ?_⟩
  exact exists_markedFibreIso (h.trans jF) (B := B)
    (D := (PrincipalThetaModel.ofBaseChange B.group B.line (h.trans jF) B.rigidification B.rigidified symm b).model law)
    (pullback.fst B.group.hom f) (IsPullback.of_hasPullback _ _) u v proj

/-- The complex marking on the stages built from a translated reference. -/
theorem exists_integralCMStage_of_translatedReference
    {K : IntermediateField ℚ ℂ} [NumberField K] {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {P : Parameters k} {n : ℕ}
    (A : Over (Spec (CommRingCat.of (𝓞 K)))) [IsAbelianScheme A] [ModuleObj (𝓞 (P.E n)) A]
    {J : Type} (R : LineBundle A.left J) (cube : R.picClass.CubeLaw)
    (u : Uniformisation ((Over.pullback (complexBase K.val.toRingHom)).obj A) (P.Φ n × Unit → ℂ))
    (lat : u.lattice = realLattice (P.E n) Unit)
    (cm : ∀ (a : 𝓞 (P.E n)) z, u.expMap (cmActionFock (P.E n) Unit a z) = a • u.expMap z)
    {d : ℕ} (hd : d ≠ 0) (coeff : IntermediateField ℚ ℂ) [NumberField coeff] :
    let X := (Over.pullback (complexBase K.val.toRingHom)).obj A
    let π := ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app A).left
    ∀ (x : ComplexPoint X) {I : Type} (N : LineBundle X.left I), N.picClass =
      ((R.pull π).pull (translation x).left).picClass →
    HasPolarizedProjectivePower (E := P.E n) N (atGeneric (O := ℂ) u.expMap) d →
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F), K ≤ F ∧ coeff ≤ F ∧
      ∀ (T : IntermediateField ℚ ℂ) [NumberField T], F ≤ T → ∃ G : IntegralCMStage P n T,
        ∃ i : (Over.pullback (complexBase T.val.toRingHom)).obj G.principal.group ≅ X,
          ∀ z, G.uniformisation.expMap z ≫ i.hom = u.expMap z := by
  intro X π x I N ref power
  obtain ⟨F, nf, kF, cF, stages⟩ :=
    exists_integralCMStage_over_translatedReference A R cube u lat cm hd coeff x N ref power
  exact ⟨F, nf, kF, cF, fun T _ j ↦ (stages T j).imp fun _ h ↦ h.2⟩

private theorem picClass_translation_zero {S : Scheme.{0}} {A : Over S} [AddObj A]
    {J : Type} (L : LineBundle A.left J) :
    (L.pull (translation (0 : 𝟙_ _ ⟶ A)).left).picClass = L.picClass := by
  rw [show translation (0 : 𝟙_ _ ⟶ A) = 𝟙 A by simp [translation, AddMonObj.comp_zero],
    Over.id_left, ← Pic.pull_picClass, Pic.pull_id]

/-- From a marked positive power of the reference, construct the integral stage, including the cube law of the same
primitive graph line, above any finite field of auxiliary coefficients. -/
theorem exists_integralCMStage_of_referencePower
    {K : IntermediateField ℚ ℂ} [NumberField K] {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {P : Parameters k} {n : ℕ}
    (A : Over (Spec (CommRingCat.of (𝓞 K)))) [IsAbelianScheme A] [ModuleObj (𝓞 (P.E n)) A]
    {J : Type} (R : LineBundle A.left J) (cube : R.picClass.CubeLaw)
    (u : Uniformisation ((Over.pullback (complexBase K.val.toRingHom)).obj A) (P.Φ n × Unit → ℂ))
    (lat : u.lattice = realLattice (P.E n) Unit)
    (cm : ∀ (a : 𝓞 (P.E n)) z, u.expMap (cmActionFock (P.E n) Unit a z) = a • u.expMap z)
    {d : ℕ} (hd : d ≠ 0) (coeff : IntermediateField ℚ ℂ) [NumberField coeff] :
    let X := (Over.pullback (complexBase K.val.toRingHom)).obj A
    let π := ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app A).left
    HasPolarizedProjectivePower (E := P.E n) (R.pull π) (atGeneric (O := ℂ) u.expMap) d →
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F), K ≤ F ∧ coeff ≤ F ∧
      ∀ (T : IntermediateField ℚ ℂ) [NumberField T], F ≤ T → ∃ G : IntegralCMStage P n T,
        ∃ i : (Over.pullback (complexBase T.val.toRingHom)).obj G.principal.group ≅ X,
          ∀ z, G.uniformisation.expMap z ≫ i.hom = u.expMap z := by
  intro X π power
  apply exists_integralCMStage_of_translatedReference A R cube u lat cm hd coeff (0 : ComplexPoint X) (R.pull π) _ power
  exact (picClass_translation_zero (A := X) (R.pull π)).symm

/-- Principalize on the specified T7 variety. The comparison of the
arithmetic reference class is only required on its original complex fibre.
The stage above each further coefficient field retains an isomorphism to Q. -/
theorem exists_integralCMStage_over_translatedMarkedVariety
    {K : IntermediateField ℚ ℂ} [NumberField K] {P : Parameters k} {s : ℕ}
    (A : Over (Spec (CommRingCat.of (𝓞 K)))) [IsAbelianScheme A] [ModuleObj (𝓞 (P.E s)) A]
    {Q : Over (Spec (CommRingCat.of ℂ))} [IsAbelianScheme Q] [ModuleObj (𝓞 (P.E s)) Q]
    (u₀ : Uniformisation Q (P.Φ s × Unit → ℂ)) (lat : u₀.lattice = realLattice (P.E s) Unit)
    (cm : ∀ (a : 𝓞 (P.E s)) z, u₀.expMap (cmActionFock (P.E s) Unit a z) = a • u₀.expMap z)
    (e : Q ≅ (Over.pullback (complexBase K.val.toRingHom)).obj A) [IsLinear (R := 𝓞 (P.E s)) e.hom]
    {I J : Type} (L : LineBundle Q.left I) (R : LineBundle A.left J) (cube : R.picClass.CubeLaw)
    (ref : ∃ x : ComplexPoint ((Over.pullback (complexBase K.val.toRingHom)).obj A),
      (L.pull e.inv.left).picClass =
        ((R.pull ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app A).left).pull (translation x).left).picClass) {d : ℕ} (hd : d ≠ 0)
    (power : HasPolarizedProjectivePower (E := P.E s) L (atGeneric (O := ℂ) u₀.expMap) d)
    (coeff : IntermediateField ℚ ℂ) [NumberField coeff] :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F), K ≤ F ∧ coeff ≤ F ∧
      ∀ (T : IntermediateField ℚ ℂ) [NumberField T], F ≤ T → ∃ G : IntegralCMStage P s T,
        G.IsBaseChangeOf A ∧ ∃ i : (Over.pullback (complexBase T.val.toRingHom)).obj G.principal.group ≅ Q,
          ∀ z, G.uniformisation.expMap z ≫ i.hom = u₀.expMap z := by
  let u := u₀.ofIso e (fun x y ↦ add_comp x y e.hom)
  have hu (z) : u.expMap z = u₀.expMap z ≫ e.hom := rfl
  have cm' (a : 𝓞 (P.E s)) (z) : u.expMap (cmActionFock (P.E s) Unit a z) = a • u.expMap z := by
    rw [hu, cm, IsLinear.smul_comp, hu]
  have point (z) : atGeneric u.expMap z ≫ e.inv.left = atGeneric u₀.expMap z := by
    simp only [atGeneric_eq, ← Over.comp_left, hu, Category.assoc, e.hom_inv_id, Category.comp_id]
  obtain ⟨x, cls⟩ := ref
  obtain ⟨F, _, hK, hc, stage⟩ := exists_integralCMStage_over_translatedReference A R cube u lat cm' hd coeff
    x (L.pull e.inv.left) cls (power.of_markedPullback e.inv.left point rfl)
  refine ⟨F, inferInstance, hK, hc, fun T _ hT ↦ ?_⟩
  obtain ⟨G, arithmetic, i, mark⟩ := stage T hT
  refine ⟨G, arithmetic, i ≪≫ e.symm, fun z ↦ ?_⟩
  change G.uniformisation.expMap z ≫ i.hom ≫ e.inv = _
  rw [← Category.assoc, mark, hu, Category.assoc, e.hom_inv_id, Category.comp_id]

/-- Principalize on the specified T7 variety. The comparison of the
arithmetic reference class is only required on its original complex fibre.
The stage above each further coefficient field retains an isomorphism to Q. -/
theorem exists_integralCMStage_on_translatedMarkedVariety
    {K : IntermediateField ℚ ℂ} [NumberField K] {P : Parameters k} {s : ℕ}
    (A : Over (Spec (CommRingCat.of (𝓞 K)))) [IsAbelianScheme A] [ModuleObj (𝓞 (P.E s)) A]
    {Q : Over (Spec (CommRingCat.of ℂ))} [IsAbelianScheme Q] [ModuleObj (𝓞 (P.E s)) Q]
    (u₀ : Uniformisation Q (P.Φ s × Unit → ℂ)) (lat : u₀.lattice = realLattice (P.E s) Unit)
    (cm : ∀ (a : 𝓞 (P.E s)) z, u₀.expMap (cmActionFock (P.E s) Unit a z) = a • u₀.expMap z)
    (e : Q ≅ (Over.pullback (complexBase K.val.toRingHom)).obj A) [IsLinear (R := 𝓞 (P.E s)) e.hom]
    {I J : Type} (L : LineBundle Q.left I) (R : LineBundle A.left J) (cube : R.picClass.CubeLaw)
    (ref : ∃ x : ComplexPoint ((Over.pullback (complexBase K.val.toRingHom)).obj A),
      (L.pull e.inv.left).picClass =
        ((R.pull ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app A).left).pull (translation x).left).picClass) {d : ℕ} (hd : d ≠ 0)
    (power : HasPolarizedProjectivePower (E := P.E s) L (atGeneric (O := ℂ) u₀.expMap) d)
    (coeff : IntermediateField ℚ ℂ) [NumberField coeff] :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F), K ≤ F ∧ coeff ≤ F ∧
      ∀ (T : IntermediateField ℚ ℂ) [NumberField T], F ≤ T → ∃ G : IntegralCMStage P s T,
        ∃ i : (Over.pullback (complexBase T.val.toRingHom)).obj G.principal.group ≅ Q,
          ∀ z, G.uniformisation.expMap z ≫ i.hom = u₀.expMap z := by
  obtain ⟨F, nf, kF, cF, stages⟩ :=
    exists_integralCMStage_over_translatedMarkedVariety A u₀ lat cm e L R cube ref hd power coeff
  exact ⟨F, nf, kF, cF, fun T _ j ↦ (stages T j).imp fun _ h ↦ h.2⟩

/-- The exact class comparison gives translation by the origin. -/
theorem exists_integralCMStage_on_markedVariety
    {K : IntermediateField ℚ ℂ} [NumberField K] {P : Parameters k} {s : ℕ}
    (A : Over (Spec (CommRingCat.of (𝓞 K)))) [IsAbelianScheme A] [ModuleObj (𝓞 (P.E s)) A]
    {Q : Over (Spec (CommRingCat.of ℂ))} [IsAbelianScheme Q] [ModuleObj (𝓞 (P.E s)) Q]
    (u₀ : Uniformisation Q (P.Φ s × Unit → ℂ)) (lat : u₀.lattice = realLattice (P.E s) Unit)
    (cm : ∀ (a : 𝓞 (P.E s)) z, u₀.expMap (cmActionFock (P.E s) Unit a z) = a • u₀.expMap z)
    (e : Q ≅ (Over.pullback (complexBase K.val.toRingHom)).obj A) [IsLinear (R := 𝓞 (P.E s)) e.hom]
    {I J : Type} (L : LineBundle Q.left I) (R : LineBundle A.left J) (cube : R.picClass.CubeLaw)
    (cls : (R.pull ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app A).left).picClass =
      (L.pull e.inv.left).picClass) {d : ℕ} (hd : d ≠ 0)
    (power : HasPolarizedProjectivePower (E := P.E s) L (atGeneric (O := ℂ) u₀.expMap) d)
    (coeff : IntermediateField ℚ ℂ) [NumberField coeff] :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F), K ≤ F ∧ coeff ≤ F ∧
      ∀ (T : IntermediateField ℚ ℂ) [NumberField T], F ≤ T → ∃ G : IntegralCMStage P s T,
        ∃ i : (Over.pullback (complexBase T.val.toRingHom)).obj G.principal.group ≅ Q,
          ∀ z, G.uniformisation.expMap z ≫ i.hom = u₀.expMap z := by
  apply exists_integralCMStage_on_translatedMarkedVariety A u₀ lat cm e L R cube _ hd power coeff
  exact ⟨0, cls.symm.trans (picClass_translation_zero (A := (Over.pullback (complexBase K.val.toRingHom)).obj A)
    (R.pull ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app A).left)).symm⟩

/-- The specified embedding in ℂ, considered as a point of any nonempty open
of the arithmetic base through the generic point. -/
abbrev complexPointOfGoodOpen (K : IntermediateField ℚ ℂ) [NumberField K]
    (U : (Spec (CommRingCat.of (𝓞 K))).Opens) (hU : (U : Set (Spec (CommRingCat.of (𝓞 K)))).Nonempty) :=
  specMap K.val.toRingHom ≫ genericInclOfNonempty (K := K) U hU


namespace IntegralCMStage

variable {P : Parameters k} {n : ℕ} {K : IntermediateField ℚ ℂ} [NumberField K] (G : IntegralCMStage P n K)

/-- The Riemann–Roch upper bound for the square, or the cube in characteristic two,
on the actual residue fibre of the chosen integral model. -/
def HasPowerDimension : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], PrincipalPowerDimension K.val.toRingHom
    (G.principal.model G.parallelogram) (P.E n) p (if p = 2 then 3 else 2)

/-- Specialization onto the full space of sections of the selected power suffices.
The bound on liftable sections comes from the marked complex uniformisation. -/
theorem hasPowerDimension_of_lifting
    (lift : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], Function.Surjective (specializePower
      (σ := K.val.toRingHom) (M := G.principal.model G.parallelogram) (p := p) (N := if p = 2 then 3 else 2))) :
    G.HasPowerDimension := by
  intro p _ _
  let : NeZero (if p = 2 then 3 else 2 : ℕ) := ⟨by split <;> decide⟩
  exact G.chart.principalPowerDimension_of_lifting
    (Variety.isGroupBaseChange_counit (O := ℤ) (A := G.principal.group) (complexBase K.val.toRingHom))
    G.uniformisation rfl _ (lift p)

/-- The integral commutator on the marked exponential specializes to the
Weil commutator on the residue fibre. Only the dimension bound enters. -/
theorem weilComparison_of_dimension (dim : G.HasPowerDimension)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    (G.chart.torsionCharts G.principal.isSection).PrincipalWeilComparison p (if p = 2 then 3 else 2) := by
  have := (dim p).1
  apply (G.chart.torsionCharts G.principal.isSection).principalWeilComparison_of_arcSection
    G.principal.isSection G.parallelogram (by split <;> decide)
    (G.principal.reduced_ne_zero K.val.toRingHom G.parallelogram p) (dim p).2
  intro a b T U hT hU
  exact G.chart.integral_commutator_of_markedUniformisation G.principal.isSection
    (Variety.isGroupBaseChange_counit (O := ℤ) (A := G.principal.group) (complexBase K.val.toRingHom))
    G.uniformisation rfl a b hT hU _

/-- The CM action on the original marked complex fibre of the chosen graph. -/
theorem complexCM (a : 𝓞 (P.E n)) (z : P.Φ n × Unit → ℂ) :
    letI := G.action
    G.uniformisation.expMap (cmActionFock (P.E n) Unit a z) = a • G.uniformisation.expMap z := by
  let := G.action
  let g := Variety.isGroupBaseChange_counit (O := 𝓞 (P.E n)) (A := G.principal.group) (complexBase K.val.toRingHom)
  apply g.pointEquiv.injective
  apply (cancel_epi (complexBaseIso K.val.toRingHom).hom).mp
  rw [map_smul, ModuleObj.comp_smul]
  exact G.cm_marked a z

private theorem additive_of_preserves_exponential
    {A Q : Over (Spec (CommRingCat.of ℂ))} [IsAbelianScheme A] [IsAbelianScheme Q]
    {V : Type} [FinComplexSpace V] (u : Uniformisation A V) (v : Uniformisation Q V)
    (f : A ⟶ Q) (mark : ∀ z, u.expMap z ≫ f = v.expMap z) : IsAdditive f := by
  let pairs : V × V → ComplexPoint (A ⊗ A) := fun p ↦ lift (u.expMap p.1) (u.expMap p.2)
  have onto : Function.Surjective pairs := by
    intro z
    obtain ⟨x, hx⟩ := u.surjective (z ≫ fst A A)
    obtain ⟨y, hy⟩ := u.surjective (z ≫ snd A A)
    exact ⟨(x, y), by simp [pairs, hx, hy]⟩
  have : Smooth (A ⊗ A).hom := by rw [Over.tensorObj_hom]; infer_instance
  have : IsProper (A ⊗ A).hom := by rw [Over.tensorObj_hom]; infer_instance
  have both : IsSeparatingFamily (fun p ↦ (pairs p).left) :=
    isSeparatingFamily_atGeneric_of_surjective (O := ℂ) onto
  apply isAdditive_of_universal
  apply both.hom_ext
  rintro ⟨x, y⟩
  simp only [pairs, comp_add, ← Category.assoc, lift_fst, lift_snd, ← map_add, mark]

/-- An identification of the marked complex exponentials is linear for the entire
CM order as a morphism of schemes. Additivity is tested on pairs of complex
points and the action of each CM integer on single complex points. -/
theorem isLinear_of_markedExponential
    {Q : Over (Spec (CommRingCat.of ℂ))} [IsAbelianScheme Q] [ModuleObj (𝓞 (P.E n)) Q]
    (v : Uniformisation Q (P.Φ n × Unit → ℂ))
    (f : (Over.pullback (complexBase K.val.toRingHom)).obj G.principal.group ⟶ Q)
    (mark : ∀ z, G.uniformisation.expMap z ≫ f = v.expMap z)
    (cm : ∀ (a : 𝓞 (P.E n)) z, v.expMap (cmActionFock (P.E n) Unit a z) = a • v.expMap z) :
    letI := G.action
    IsLinear (R := 𝓞 (P.E n)) f := by
  let := G.action
  have points : IsSeparatingFamily (fun z ↦ (G.uniformisation.expMap z).left) :=
    isSeparatingFamily_atGeneric_of_surjective (O := ℂ) G.uniformisation.surjective
  refine { toIsAddMonHom := additive_of_preserves_exponential G.uniformisation v f mark,
           smul_id_comp := fun a ↦ points.hom_ext ?_ }
  intro z
  rw [← Category.assoc, ModuleObj.comp_smul, Category.comp_id, ModuleObj.comp_smul]
  change (_ • G.uniformisation.expMap z) ≫ f = _ • (G.uniformisation.expMap z ≫ f)
  rw [← G.complexCM, mark, mark, cm]

/-- The local group, line and marked exponential come from the chosen integral
graph. Properness carries its full CM action and period lattice to each reading. -/
theorem overPlace (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    letI := G.action
    let f := integralBase K.val.toRingHom p
    let A := (Over.pullback f).obj G.principal.group
    let π := ((Over.mapPullbackAdj f).counit.app G.principal.group).left
    ∃ U : Uniformisation A (P.Φ n × Unit → ℂ), U.lattice = realLattice (P.E n) Unit ∧
      (∀ z, atGeneric U.expMap z ≫ π =
        (markedExpMap (M := G.principal.model G.parallelogram) G.uniformisation z).left) ∧
      (∀ (a : 𝓞 (P.E n)) z, U.expMap (cmActionFock (P.E n) Unit a z) = a • U.expMap z) ∧
      (G.principal.line.pull π).picClass.CubeLaw (A := A) := by
  let := G.action
  let B := G.principal.model G.parallelogram
  let : ModuleObj (𝓞 (P.E n)) B.group := G.action
  obtain ⟨U, lat, marked, cm⟩ := exists_integralReadingUniformisation K.val.toRingHom B p
    G.uniformisation (fun a z ↦ cmActionFock (P.E n) Unit a z) G.complexCM
  refine ⟨U, lat.trans G.lattice, marked, cm, ?_⟩
  rw [← Pic.pull_picClass]
  exact (Variety.isGroupBaseChange_counit (O := 𝓞 (P.E n)) (A := G.principal.group) _).cubeLaw_pull
    G.principal.line.picClass G.cube

/-- The field of the integral model contains the signed readings on its
two-division group, including the representatives differing by a period. -/
def HasHalfReadings : Prop :=
  ∀ γ : Unit → P.E n, (2 : ℕ) • γ ∈ idealLattice (P.E n) Unit →
    ratShift γ (G.chart.sectionFunction G.principal.section) 0 ∈ K

/-- All two-division readings of this integral basis lie in one finite
extension, before or independently of choosing the residue Weil pairing. -/
theorem exists_field_of_halfReadings :
    ∃ F : IntermediateField ℚ ℂ, NumberField F ∧ K ≤ F ∧
      ∀ γ : Unit → P.E n, (2 : ℕ) • γ ∈ idealLattice (P.E n) Unit →
        ratShift γ (G.chart.sectionFunction G.principal.section) 0 ∈ F := by
  obtain ⟨a, ha⟩ := (stdSpace (P.E n) Unit).isThetaFunction_iff.mp (G.chart.isThetaFunction G.principal.isSection)
  obtain ⟨F, nf, ext, half⟩ := Parameters.exists_numberField_twoTorsion_readings P n a K (fun γ ↦
    torsion_readings P n a G.principal.isSection (G.chart.torsionCharts G.principal.isSection) ha.symm 2 γ)
  exact ⟨F, nf, ext, ha ▸ half⟩

/-- The normalized chart of the pulled generator represents exactly the same
entire theta function at the specified complex embedding. -/
private theorem sectionFunction_over {T : IntermediateField ℚ ℂ} [NumberField T] (j : K ≤ T)
    (b : Module.Basis Unit (𝓞 T) ((PrincipalThetaModel.lineOver G.principal.group G.principal.line j).H0 (𝓞 T))) :
    let D := PrincipalThetaModel.ofBaseChange G.principal.group G.principal.line j
      G.principal.rigidification G.principal.rigidified G.principal.symmetric b
    ∀ (h : D.line.picClass.ParallelogramLaw) (C : SignedCharts T.val.toRingHom (D.model h) (P.E n)),
      (∀ z, (C.expMap z).left ≫ pullback.fst G.principal.group.hom (specMap (ringOfIntegersIncl j)) =
        (G.chart.expMap z).left) →
      (∀ (i : G.principal.chart) (B : CommRingCat) (x : Spec B ⟶ D.group.left),
        D.section i B x = G.principal.section i B (x ≫ pullback.fst G.principal.group.hom (specMap (ringOfIntegersIncl j)))) →
      G.chart.sectionFunction G.principal.section = C.sectionFunction D.section := by
  intro D h C mark values
  let π : (D.model h).group.left ⟶ G.principal.group.left := pullback.fst G.principal.group.hom (specMap (ringOfIntegersIncl j))
  have comp : complexBase T.val.toRingHom ≫ specMap (ringOfIntegersIncl j) = complexBase K.val.toRingHom := by
    rw [complexBase, specMap, specMap, ← Spec.map_comp]
    rfl
  have hit {z l} : LandsIn (C.point z) (D.line.opens l) ↔ LandsIn (G.chart.point z) (G.principal.line.opens l) := by
    change LandsIn (C.point z) (π ⁻¹ᵁ _) ↔ _
    exact landsIn_preimage.trans (congrArg (fun x ↦ LandsIn x (G.principal.line.opens l)) (mark z)).to_iff
  let chart : SignedCharts T.val.toRingHom (D.model h) (P.E n) :=
    { C with
      basis := G.chart.basis
      nonzero := fun z l hl ↦ G.chart.nonzero z l (hit.mp hl)
      analytic := fun z l hl ↦ G.chart.analytic z l (hit.mp hl)
      automorphy := fun l hl z a ha ↦ G.chart.automorphy l hl z a (hit.mp ha)
      transition := fun z i l hi hl ↦ by
        change _ * G.principal.line.transition i l _ ((C.expMap z).left ≫ π) = _
        rw [show (C.expMap z).left ≫ π = _ from mark z]
        exact G.chart.transition z i l (hit.mp hi) (hit.mp hl)
      rigidified := fun l hl ↦ by
        change _ * G.principal.rigidification l _ (complexBase T.val.toRingHom ≫ specMap (ringOfIntegersIncl j)) = 1
        rw [comp]
        apply G.chart.rigidified
        have zero_point {F : Type} [Field F] {σ : F →+* ℂ}
            {B : CubicalFibreModel (Spec (CommRingCat.of (𝓞 F)))} (V : SignedCharts σ B (P.E n)) :
            V.point 0 = complexBase σ ≫ B.origin := by
          let q : Over.mk (complexBase σ) ⟶ Over.mk (𝟙 _) := Over.homMk (complexBase σ)
          change (V.expMap 0).left = (q ≫ (0 : Over.mk (𝟙 _) ⟶ B.group)).left
          rw [map_zero, AddMonObj.comp_zero]
        apply landsIn_preimage.mpr
        rw [← zero_point G.chart]
        apply hit.mp
        rw [zero_point C]
        exact landsIn_preimage.mp hl }
  rw [← chart.sectionFunction_eq_of_expMap_eq C rfl D.isSection]
  funext z
  obtain ⟨l, hl⟩ := D.line.exists_landsIn (C.point z)
  rw [G.chart.sectionFunction_eq G.principal.isSection (hit.mp hl), chart.sectionFunction_eq D.isSection hl]
  change _ = G.chart.basis z l * D.section l _ (C.expMap z).left
  apply congrArg (G.chart.basis z l * ·)
  have hz := values l (CommRingCat.of ℂ) (C.expMap z).left
  exact (hz.trans (congrArg (G.principal.section l (CommRingCat.of ℂ)) (mark z))).symm

/-- The CM-linear cartesian projection carries the actual integral line and its signed
generator. Section values and the marked exponential are compared on that projection. -/
def IsSignedPullback {T : IntermediateField ℚ ℂ} [NumberField T]
    (j : K ≤ T) (W : IntegralCMStage P n T) : Prop :=
  letI := G.action
  letI := W.action
  ∃ (π : (Over.map (specMap (ringOfIntegersIncl j))).obj W.principal.group ⟶ G.principal.group),
    IsGroupBaseChange (R := 𝓞 (P.E n)) _ π ∧
    W.principal.line.picClass = Pic.pull π.left G.principal.line.picClass ∧
    (∀ z, W.chart.point z ≫ π.left = G.chart.point z) ∧
    ∃ e : W.principal.chart ≃ G.principal.chart,
      (∀ i, W.principal.line.opens i = π.left ⁻¹ᵁ G.principal.line.opens (e i)) ∧
      (∀ i l B x, W.principal.line.transition i l B x =
        G.principal.line.transition (e i) (e l) B (x ≫ π.left)) ∧
      ∀ i B x, W.principal.section i B x = G.principal.section (e i) B (x ≫ π.left)

/-- Factor two signed pullbacks of the same stage through the intermediate
coefficient field. The comparison carries the chosen section on every test
ring, including nonreduced rings, and respects the marked exponential. -/
theorem IsSignedPullback.factor {F T : IntermediateField ℚ ℂ} [NumberField F] [NumberField T]
    {A : IntegralCMStage P n F} {B : IntegralCMStage P n T} {i : K ≤ F} (j : F ≤ T)
    (hA : G.IsSignedPullback i A) (hB : G.IsSignedPullback (i.trans j) B) :
    A.IsSignedPullback j B := by
  let := G.action
  let := A.action
  let := B.action
  obtain ⟨π, cart, line, mark, e, opens, trans, sectionA⟩ := hA
  obtain ⟨ρ, cart', line', mark', e', opens', trans', sectionB⟩ := hB
  have base : specMap (ringOfIntegersIncl j) ≫ specMap (ringOfIntegersIncl i) =
      specMap (ringOfIntegersIncl (i.trans j)) := by
    simp only [specMap, ← Spec.map_comp]
    rfl
  obtain ⟨f, hf, comp⟩ := cart.exists_factorThrough cart' base
  let matchChart := e'.trans e.symm
  have reindex (l) : e (matchChart l) = e' l := e.apply_symm_apply _
  refine ⟨f, hf, ?_, ?_, matchChart, ?_, ?_, ?_⟩
  · rw [line, ← Pic.pull_comp, comp, line']
  · intro z
    apply cart.isPullback.hom_ext
    · exact (Category.assoc (B.chart.point z) f.left π.left).trans
        ((congrArg (B.chart.point z ≫ ·) comp).trans ((mark' z).trans (mark z).symm))
    · have overBase : f.left ≫ A.principal.group.hom = B.principal.group.hom ≫ specMap (ringOfIntegersIncl j) := f.w
      have baseC : complexBase T.val.toRingHom ≫ specMap (ringOfIntegersIncl j) = complexBase F.val.toRingHom := by
        rw [complexBase, specMap, specMap, ← Spec.map_comp]
        rfl
      exact (Category.assoc (B.chart.point z) f.left A.principal.group.hom).trans
        ((congrArg (B.chart.point z ≫ ·) overBase).trans
        ((Category.assoc (B.chart.point z) B.principal.group.hom _).symm.trans
        ((congrArg (· ≫ specMap (ringOfIntegersIncl j)) (B.chart.expMap z).w).trans
          (baseC.trans (A.chart.expMap z).w.symm))))
  · intro l
    rw [opens', opens, reindex, ← comp]
    rfl
  · intro l m R x
    rw [trans', trans, reindex, reindex, Category.assoc, comp]
  · intro l R x
    rw [sectionB, sectionA, reindex, Category.assoc, comp]

open Filter Topology in
/-- On the common projection, equality of the normalized signed sections forces
the analytic bases to agree on their matching opens, including on the theta divisor. -/
theorem IsSignedPullback.chartBases {T : IntermediateField ℚ ℂ} [NumberField T]
    {W : IntegralCMStage P n T} {j : K ≤ T} (h : G.IsSignedPullback j W)
    (same : G.chart.sectionFunction G.principal.section = W.chart.sectionFunction W.principal.section)
    (nonzero : G.chart.sectionFunction G.principal.section ≠ 0) :
    letI := G.action
    letI := W.action
    ∃ (π : (Over.map (specMap (ringOfIntegersIncl j))).obj W.principal.group ⟶ G.principal.group)
      (e : W.principal.chart ≃ G.principal.chart),
      IsGroupBaseChange (R := 𝓞 (P.E n)) _ π ∧
      (∀ i, W.principal.line.opens i = π.left ⁻¹ᵁ G.principal.line.opens (e i)) ∧
      (∀ z, W.chart.point z ≫ π.left = G.chart.point z) ∧
      ∀ z i, LandsIn (W.chart.point z) (W.principal.line.opens i) →
        W.chart.basis z i = G.chart.basis z (e i) := by
  obtain ⟨π,cart,_,mark,e,opens,_,values⟩ := h
  refine ⟨π,e,cart,opens,mark,?_⟩
  intro z i hz
  have hit {w} (hw : LandsIn (W.chart.point w) (W.principal.line.opens i)) :
      LandsIn (G.chart.point w) (G.principal.line.opens (e i)) :=
    mark w ▸ landsIn_preimage.mp ((opens i) ▸ hw)
  have theta := isThetaFunction_iff_ahMultiplier.mp (G.chart.isThetaFunction G.principal.isSection)
  apply cancel_off_divisor theta.1 nonzero
    (W.chart.analytic z i hz).continuousAt (G.chart.analytic z (e i) (hit hz)).continuousAt
  filter_upwards [(W.chart.holomorphic z (W.principal.isSection.1 i) hz).1] with w hw nz
  have base := G.chart.sectionFunction_eq G.principal.isSection (hit hw)
  have ext := W.chart.sectionFunction_eq W.principal.isSection hw
  have value := (values i (CommRingCat.of ℂ) (W.chart.point w)).trans
    (congrArg (G.principal.section (e i) (CommRingCat.of ℂ)) (mark w))
  rw [value] at ext
  exact mul_right_cancel₀ (right_ne_zero_of_mul (base ▸ nz))
    (ext.symm.trans ((congrFun same w).symm.trans base))

/-- The unchanged coefficient field preserves the same signed charts pointwise. -/
theorem isSignedPullback_self : G.IsSignedPullback le_rfl G := by
  let := G.action
  have idBase : specMap (ringOfIntegersIncl (le_refl K)) = 𝟙 _ := by
    have hr : ringOfIntegersIncl (le_refl K) = RingHom.id (𝓞 K) := by ext; rfl
    rw [hr]
    exact Spec.map_id _
  unfold IsSignedPullback
  rw [idBase]
  let idMap (U : Over (Spec (CommRingCat.of (𝓞 K)))) : (Over.map (𝟙 _)).obj U ⟶ U :=
    Over.homMk (𝟙 _) (by simp)
  let π := idMap G.principal.group
  have cart : IsGroupBaseChange (R := 𝓞 (P.E n)) (𝟙 _) π := by
    constructor
    · change IsPullback (𝟙 _) _ _ (𝟙 _)
      exact IsPullback.of_horiz_isIso ⟨by simp⟩
    · intro U
      have comp (x : U ⟶ G.principal.group) : (Over.map (𝟙 _)).map x ≫ π = idMap U ≫ x := by
        ext1
        change x.left ≫ 𝟙 _ = 𝟙 _ ≫ x.left
        simp
      exact ⟨fun x y ↦ by simp only [comp, AddMonObj.comp_add],
        fun a x ↦ by simp only [comp, ModuleObj.comp_smul]⟩
  refine ⟨π, cart, ?_, fun z ↦ Category.comp_id _, Equiv.refl _, ?_, ?_, ?_⟩
  · change _ = Pic.pull (𝟙 _) _
    rw [Pic.pull_id]
  · intro i
    rfl
  · intro i l B x
    change _ = G.principal.line.transition i l B (x ≫ 𝟙 _)
    rw [Category.comp_id]
  · intro i B x
    change _ = G.principal.section i B (x ≫ 𝟙 _)
    rw [Category.comp_id]

/-- Extend the selected line, its signed basis, the exponential and its lattice to the
requested coefficient field in a single construction. -/
theorem exists_signedPullback_overfield {T : IntermediateField ℚ ℂ} [NumberField T] (j : K ≤ T) :
    letI := G.action
    ∃ W : IntegralCMStage P n T, G.IsSignedPullback j W ∧ G.chart.sectionFunction G.principal.section =
        W.chart.sectionFunction W.principal.section ∧
      ∃ i : (Over.pullback (complexBase T.val.toRingHom)).obj W.principal.group ≅
        (Over.pullback (complexBase K.val.toRingHom)).obj G.principal.group,
        ∀ z, W.uniformisation.expMap z ≫ i.hom = G.uniformisation.expMap z := by
  let := G.action
  let B := G.principal.model G.parallelogram
  let : ModuleObj (𝓞 (P.E n)) B.group := G.action
  obtain ⟨b, values⟩ := PrincipalThetaModel.exists_pulled_basis B.group B.line G.principal.basis j
  obtain ⟨law, u, lat, proj, div, -⟩ := exists_marking_of_basisOver (M := B) G.uniformisation G.lattice
    G.principal.isSection G.divisor G.parallelogram G.principal.symmetric j b
  let D := PrincipalThetaModel.ofBaseChange B.group B.line j B.rigidification B.rigidified G.principal.symmetric b
  have cm := cm_marked_of_projection (M := B) j (markedExpMap (M := B) G.uniformisation)
    (markedExpMap (M := D.model law) u) proj G.cm_marked
  let f := specMap (ringOfIntegersIncl j)
  have cube : D.line.picClass.CubeLaw (A := D.group) := by
    change (B.line.pull (pullback.fst B.group.hom f)).picClass.CubeLaw (A := (Over.pullback f).obj B.group)
    rw [← Pic.pull_picClass]
    exact (Variety.isGroupBaseChange_counit (O := 𝓞 (P.E n)) (A := B.group) f).cubeLaw_pull B.line.picClass G.cube
  let W : IntegralCMStage P n T := ⟨⟨PrincipalThetaModel.ofBaseChange B.group B.line j
    B.rigidification B.rigidified G.principal.symmetric b, inferInstanceAs (ModuleObj (𝓞 (P.E n))
    (PrincipalThetaModel.groupOver B.group j)), law, u, lat, cm, div⟩, cube⟩
  refine ⟨W, ⟨_, Variety.isGroupBaseChange_counit (O := 𝓞 (P.E n)) (A := B.group) f,
    (Pic.pull_picClass _ _).symm, proj, Equiv.refl _, fun _ ↦ rfl, fun _ _ _ _ ↦ rfl, values⟩, ?_, exists_markedFibreIso j (B := B) (D := D.model law)
    (pullback.fst B.group.hom f) (IsPullback.of_hasPullback _ _) G.uniformisation u proj⟩
  exact G.sectionFunction_over j b law W.chart proj values

/-- The underlying group base change and equality of the analytic sections. -/
theorem exists_overfield_with_same_section_over {T : IntermediateField ℚ ℂ} [NumberField T] (j : K ≤ T) :
    letI := G.action
    ∃ W : IntegralCMStage P n T, W.IsBaseChangeOf G.principal.group ∧ G.chart.sectionFunction G.principal.section =
        W.chart.sectionFunction W.principal.section ∧
      ∃ i : (Over.pullback (complexBase T.val.toRingHom)).obj W.principal.group ≅
        (Over.pullback (complexBase K.val.toRingHom)).obj G.principal.group,
        ∀ z, W.uniformisation.expMap z ≫ i.hom = G.uniformisation.expMap z := by
  let := G.action
  obtain ⟨W, ⟨π, hπ, _⟩, same, iso⟩ := G.exists_signedPullback_overfield j
  exact ⟨W, ⟨j, π, hπ⟩, same, iso⟩

/-- The signed section and complex exponential of an integral base change. -/
theorem exists_overfield_with_same_section {T : IntermediateField ℚ ℂ} [NumberField T] (j : K ≤ T) :
    ∃ W : IntegralCMStage P n T, G.chart.sectionFunction G.principal.section =
        W.chart.sectionFunction W.principal.section ∧
      ∃ i : (Over.pullback (complexBase T.val.toRingHom)).obj W.principal.group ≅
        (Over.pullback (complexBase K.val.toRingHom)).obj G.principal.group,
        ∀ z, W.uniformisation.expMap z ≫ i.hom = G.uniformisation.expMap z := by
  exact (G.exists_overfield_with_same_section_over j).imp fun _ h ↦ h.2

/-- One finite field contains the two-division readings. Every extension of
that field retains the same signed function and contains the same readings. -/
theorem exists_overfield_with_halfReadings :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F), K ≤ F ∧
      ∀ (T : IntermediateField ℚ ℂ) [NumberField T], F ≤ T → ∃ G' : IntegralCMStage P n T,
        G'.HasHalfReadings ∧
        ∃ i : (Over.pullback (complexBase T.val.toRingHom)).obj G'.principal.group ≅
          (Over.pullback (complexBase K.val.toRingHom)).obj G.principal.group,
          ∀ z, G'.uniformisation.expMap z ≫ i.hom = G.uniformisation.expMap z := by
  obtain ⟨F, nf, ext, half⟩ := G.exists_field_of_halfReadings
  refine ⟨F, nf, ext, fun T _ hT ↦ ?_⟩
  obtain ⟨W, same, i, mark⟩ := G.exists_overfield_with_same_section (ext.trans hT)
  refine ⟨W, fun γ hγ ↦ ?_, i, mark⟩
  change ratShift γ (W.chart.sectionFunction W.principal.section) 0 ∈ T
  rw [← same]
  exact hT (half γ hγ)

end IntegralCMStage

/-- Choose a cofinal family whose generators already have their two-division
readings in the field of definition, keeping the specified complex fibre. -/
theorem cofinal_halfReadings_on_markedVariety
    {P : Parameters k} {n : ℕ} {K coeff : IntermediateField ℚ ℂ}
    {Q : Over (Spec (CommRingCat.of ℂ))} [IsAbelianScheme Q]
    (u : Uniformisation Q (P.Φ n × Unit → ℂ))
    (stages : ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F), K ≤ F ∧ coeff ≤ F ∧
      ∀ (T : IntermediateField ℚ ℂ) [NumberField T], F ≤ T → ∃ G : IntegralCMStage P n T,
        ∃ i : (Over.pullback (complexBase T.val.toRingHom)).obj G.principal.group ≅ Q,
          ∀ z, G.uniformisation.expMap z ≫ i.hom = u.expMap z) :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L), K ≤ L ∧ coeff ≤ L ∧
      ∀ (T : IntermediateField ℚ ℂ) [NumberField T], L ≤ T → ∃ W : IntegralCMStage P n T,
        W.HasHalfReadings ∧ ∃ i : (Over.pullback (complexBase T.val.toRingHom)).obj W.principal.group ≅ Q,
          ∀ z, W.uniformisation.expMap z ≫ i.hom = u.expMap z := by
  obtain ⟨F, _, hK, hc, stage⟩ := stages
  obtain ⟨G, i, mark⟩ := stage F le_rfl
  obtain ⟨L, _, hF, family⟩ := G.exists_overfield_with_halfReadings
  refine ⟨L, inferInstance, hK.trans hF, hc.trans hF, fun T _ hT ↦ ?_⟩
  obtain ⟨W, half, j, he⟩ := family T hT
  refine ⟨W, half, j ≪≫ i, fun z ↦ ?_⟩
  change W.uniformisation.expMap z ≫ j.hom ≫ i.hom = _
  rw [← Category.assoc, he, mark]

/-- Enlarge the coefficient field to contain the half readings, retaining the
Cartesian projection all the way to the original integral group. -/
theorem cofinal_halfReadings_over_markedGroup {P : Parameters k} {n : ℕ}
    {K coeff : IntermediateField ℚ ℂ} [NumberField K]
    (A : Over (Spec (CommRingCat.of (𝓞 K)))) [IsAbelianScheme A] [ModuleObj (𝓞 (P.E n)) A]
    {Q : Over (Spec (CommRingCat.of ℂ))} [IsAbelianScheme Q] (u : Uniformisation Q (P.Φ n × Unit → ℂ))
    (stages : ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F), K ≤ F ∧ coeff ≤ F ∧
      ∀ (T : IntermediateField ℚ ℂ) [NumberField T], F ≤ T → ∃ G : IntegralCMStage P n T,
        G.IsBaseChangeOf A ∧ ∃ i : (Over.pullback (complexBase T.val.toRingHom)).obj G.principal.group ≅ Q,
          ∀ z, G.uniformisation.expMap z ≫ i.hom = u.expMap z) :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L), K ≤ L ∧ coeff ≤ L ∧
      ∀ (T : IntermediateField ℚ ℂ) [NumberField T], L ≤ T → ∃ W : IntegralCMStage P n T,
        W.IsBaseChangeOf A ∧ W.HasHalfReadings ∧
        ∃ i : (Over.pullback (complexBase T.val.toRingHom)).obj W.principal.group ≅ Q,
          ∀ z, W.uniformisation.expMap z ≫ i.hom = u.expMap z := by
  obtain ⟨F, _, kF, cF, stage⟩ := stages
  obtain ⟨G, hG, i, mark⟩ := stage F le_rfl
  let := G.action
  obtain ⟨j, π, hπ⟩ := hG
  obtain ⟨L, nf, hF, half⟩ := G.exists_field_of_halfReadings
  refine ⟨L, nf, kF.trans hF, cF.trans hF, fun T _ hT ↦ ?_⟩
  obtain ⟨W, hW, same, e, he⟩ := G.exists_overfield_with_same_section_over (hF.trans hT)
  let := W.action
  obtain ⟨l, ρ, hρ⟩ := hW
  have comp : specMap (ringOfIntegersIncl l) ≫ specMap (ringOfIntegersIncl j) =
      specMap (ringOfIntegersIncl (j.trans l)) := by
    rw [specMap, specMap, ← Spec.map_comp]
    rfl
  obtain ⟨σ, hσ, _⟩ := hπ.exists_composite hρ comp
  refine ⟨W, ⟨j.trans l, σ, hσ⟩, fun γ hγ ↦ ?_, e ≪≫ i, fun z ↦ ?_⟩
  · change ratShift γ (W.chart.sectionFunction W.principal.section) 0 ∈ T
    rw [← same]
    exact hT (half γ hγ)
  · change W.uniformisation.expMap z ≫ e.hom ≫ i.hom = _
    rw [← Category.assoc, he, mark]

/-- Map of the marked complex fibre to the number-field fibre in the same integral model. -/
def complexToNumberFieldFibre {T : IntermediateField ℚ ℂ} [NumberField T]
    (B : Over (Spec (CommRingCat.of (𝓞 T)))) :
    ((Over.pullback (complexBase T.val.toRingHom)).obj B).left ⟶
      ((Over.pullback (specMap (algebraMap (𝓞 T) T))).obj B).left :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ specMap T.val.toRingHom) (by
    rw [Category.assoc, show specMap T.val.toRingHom ≫ specMap (algebraMap (𝓞 T) T) =
      complexBase T.val.toRingHom from (Spec.map_comp _ _).symm, pullback.condition])

/-- A class on the number-field fibre has a rigidified integral representative.
Its class on the specified complex fibre is the pullback of the original class. -/
theorem exists_integralReference_of_numberFieldClass {T : IntermediateField ℚ ℂ} [NumberField T]
    (B : Over (Spec (CommRingCat.of (𝓞 T)))) [IsAbelianScheme B]
    (c : Pic ((Over.pullback (specMap (algebraMap (𝓞 T) T))).obj B).left) :
    ∃ (I : Type) (R : LineBundle B.left I),
      Pic.pull (pullback.fst B.hom (specMap (algebraMap (𝓞 T) T))) R.picClass = c ∧
      R.picClass.atPoint (0 : 𝟙_ _ ⟶ B) = 0 ∧
      (R.pull (pullback.fst B.hom (complexBase T.val.toRingHom))).picClass =
        Pic.pull (complexToNumberFieldFibre B) c := by
  obtain ⟨d, hd, zero⟩ := exists_pic_pull_eq_atPoint_zero_of_isPullback_dedekind B _ _
    (IsPullback.of_hasPullback B.hom (specMap (algebraMap (𝓞 T) T))) c
  obtain ⟨I, R, rfl⟩ := d.exists_picClass_eq
  refine ⟨I, R, hd, zero, ?_⟩
  rw [← hd, ← Pic.pull_comp, ← Pic.pull_picClass]
  exact congrArg (fun f ↦ Pic.pull f R.picClass) (pullback.lift_fst ..).symm

/-- A good arithmetic open above one prime over each bad place, with a CM-linear
identification with the central model on a nonempty overlap. -/
abbrev HasGaloisGoodOpens {K : Type} [Field K] [NumberField K] (L : Type) [Field L] [NumberField L]
    [Algebra K L] (O : Type) [Ring O] (U₀ : (Spec (CommRingCat.of (𝓞 K))).Opens)
    (A₀ : Over (U₀ : Scheme.{0})) [IsAbelianScheme A₀] [ModuleObj O A₀] : Prop :=
  ∀ v : {x : Spec (CommRingCat.of (𝓞 K)) // x ∉ U₀},
      ∃ (w₀ : Spec (CommRingCat.of (𝓞 L)))
        (_ : (specMap (algebraMap (𝓞 K) (𝓞 L))) w₀ = v.1)
        (U_w : (Spec (CommRingCat.of (𝓞 L))).Opens) (_ : w₀ ∈ U_w)
        (A_w : Over (U_w : Scheme.{0})) (_ : IsAbelianScheme A_w) (_ : ModuleObj O A_w)
        (W_w : (Spec (CommRingCat.of (𝓞 L))).Opens)
        (_ : (W_w : Set (Spec (CommRingCat.of (𝓞 L)))).Nonempty)
        (hW_U : W_w ≤ U_w)
        (hW_0 : W_w ≤ (specMap (algebraMap (𝓞 K) (𝓞 L))) ⁻¹ᵁ U₀),
        let π_U₀ : (((specMap (algebraMap (𝓞 K) (𝓞 L))) ⁻¹ᵁ U₀ :
            (Spec (CommRingCat.of (𝓞 L))).Opens) : Scheme.{0}) ⟶
            (U₀ : Scheme.{0}) :=
          IsOpenImmersion.lift U₀.ι
            (((specMap (algebraMap (𝓞 K) (𝓞 L))) ⁻¹ᵁ U₀).ι ≫
              specMap (algebraMap (𝓞 K) (𝓞 L)))
            (by rintro _ ⟨x, rfl⟩; exact ⟨⟨_, x.2⟩, rfl⟩)
        ∃ (ψ : overRestrict A_w hW_U ≅ overRestrict ((Over.pullback π_U₀).obj A₀) hW_0),
          IsLinear (R := O) ψ.hom

/-- Keep the specified complex group and its full CM action after gluing over a
Galois extension. A single integral neighbourhood above each bad base prime suffices. -/
theorem exists_markedGroup_of_galoisGoodOpens
    {K : Type} [Field K] [NumberField K] {T : IntermediateField ℚ ℂ} [NumberField T] [Algebra K T] [IsGalois K T]
    {P : Parameters k} {s : ℕ}
    (U₀ : (Spec (CommRingCat.of (𝓞 K))).Opens)
    (hU₀ : (U₀ : Set (Spec (CommRingCat.of (𝓞 K)))).Nonempty)
    (A₀ : Over (U₀ : Scheme.{0})) [IsAbelianScheme A₀] [ModuleObj (𝓞 (P.E s)) A₀]
    (models : HasGaloisGoodOpens T (𝓞 (P.E s)) U₀ A₀)
    {Q : Over (Spec (CommRingCat.of ℂ))} [IsAbelianScheme Q] [ModuleObj (𝓞 (P.E s)) Q]
    (π : (Over.map (specMap (T.val.toRingHom.comp (algebraMap K T)) ≫ genericInclOfNonempty (K := K) U₀ hU₀)).obj Q ⟶ A₀)
    (hQ : IsGroupBaseChange (R := 𝓞 (P.E s)) _ π) :
    ∃ (B : Over (Spec (CommRingCat.of (𝓞 T)))) (_ : IsAbelianScheme B) (_ : ModuleObj (𝓞 (P.E s)) B)
      (e : Q ≅ (Over.pullback (complexBase T.val.toRingHom)).obj B), IsLinear (R := 𝓞 (P.E s)) e.hom := by
  obtain ⟨B, ab, act, iso, lin⟩ :=
    exists_global_abelianScheme_of_galois_local_models_genericFibre (L := T) U₀ hU₀ A₀ models
  let g := genericInclOfNonempty (K := K) U₀ hU₀
  let l := specMap (algebraMap K T)
  let t := specMap T.val.toRingHom
  let b := specMap (algebraMap (𝓞 T) T)
  obtain ⟨_, hK, _⟩ := IsGroupBaseChange.exists_factorThrough
    (isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := A₀) g) hQ (g := t ≫ l) (by
      rw [Category.assoc, ← Category.assoc t l, show t ≫ l = specMap (T.val.toRingHom.comp (algebraMap K T)) from
        (Spec.map_comp _ _).symm])
  obtain ⟨_, hT, _⟩ := IsGroupBaseChange.exists_factorThrough
    (isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := (Over.pullback g).obj A₀) l) hK (g := t) rfl
  obtain ⟨_, hB, _⟩ := IsGroupBaseChange.exists_factorThrough
    (isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := B) b)
    (isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := B) (complexBase T.val.toRingHom))
    (g := t) (by exact (Spec.map_comp _ _).symm)
  obtain ⟨j, _, hj⟩ := hB.exists_linearIso hT iso
  exact ⟨B, ab, act, j.symm, hj⟩

/-- Glue the supplied arithmetic opens and identify the complex fibre with its marked CM group. -/
theorem exists_markedGroup_of_goodOpens
    {K : IntermediateField ℚ ℂ} [NumberField K] {P : Parameters k} {s : ℕ}
    (U₀ : (Spec (CommRingCat.of (𝓞 K))).Opens)
    (hU₀ : (U₀ : Set (Spec (CommRingCat.of (𝓞 K)))).Nonempty) (A₀ : Over (U₀ : Scheme.{0})) [IsAbelianScheme A₀] [ModuleObj (𝓞 (P.E s)) A₀]
    (U : {x : Spec (CommRingCat.of (𝓞 K)) // x ∉ U₀} → (Spec (CommRingCat.of (𝓞 K))).Opens)
    (mem : ∀ w, w.1 ∈ U w) (A : ∀ w, Over (U w : Scheme.{0}))
    [∀ w, IsAbelianScheme (A w)] [∀ w, ModuleObj (𝓞 (P.E s)) (A w)]
    (W : {x : Spec (CommRingCat.of (𝓞 K)) // x ∉ U₀} → (Spec (CommRingCat.of (𝓞 K))).Opens)
    (ne : ∀ w, (W w : Set (Spec (CommRingCat.of (𝓞 K)))).Nonempty)
    (loc : ∀ w, W w ≤ U w) (ini : ∀ w, W w ≤ U₀)
    (ψ : ∀ w, overRestrict (A w) (loc w) ≅ overRestrict A₀ (ini w))
    (lin : ∀ w, IsLinear (R := 𝓞 (P.E s)) (ψ w).hom)
    {Q : Over (Spec (CommRingCat.of ℂ))} [IsAbelianScheme Q] [ModuleObj (𝓞 (P.E s)) Q]
    (π : (Over.map (complexPointOfGoodOpen K U₀ hU₀)).obj Q ⟶ A₀)
    (hQ : IsGroupBaseChange (R := 𝓞 (P.E s)) _ π) :
    ∃ (B : Over (Spec (CommRingCat.of (𝓞 K)))) (_ : IsAbelianScheme B) (_ : ModuleObj (𝓞 (P.E s)) B)
      (e : Q ≅ (Over.pullback (complexBase K.val.toRingHom)).obj B), IsLinear (R := 𝓞 (P.E s)) e.hom := by
  obtain ⟨B, ab, act, e₀, he₀⟩ := exists_global_abelianScheme_of_local_models U₀ A₀ U mem A W ne loc ini ψ lin
  have hg : complexPointOfGoodOpen K U₀ hU₀ ≫ U₀.ι = complexBase K.val.toRingHom := by
    rw [complexPointOfGoodOpen, Category.assoc, genericInclOfNonempty_comp]
    exact (Spec.map_comp _ _).symm
  obtain ⟨p, hp, -⟩ := IsGroupBaseChange.exists_factorThrough
    (isGroupBaseChange_counit (A := B) (O := 𝓞 (P.E s)) U₀.ι)
    (isGroupBaseChange_counit (A := B) (O := 𝓞 (P.E s)) (complexBase K.val.toRingHom)) hg
  obtain ⟨j, -, h⟩ := hp.exists_linearIso hQ e₀
  exact ⟨B, ab, act, j.symm, h⟩

/-- Glue the open CM groups and identify the resulting complex group with the
specified marked fibre of the original good open. An auxiliary projective embedding of that fibre constructs its signed complex
line and degree-two theta system. An integral cubical representative of this
class up to translation then gives a primitive stage with all half readings. -/
theorem exists_integralCMStage_of_goodOpens
    {K : IntermediateField ℚ ℂ} [NumberField K] {P : Parameters k} {s : ℕ}
    (U₀ : (Spec (CommRingCat.of (𝓞 K))).Opens)
    (hU₀ : (U₀ : Set (Spec (CommRingCat.of (𝓞 K)))).Nonempty) (A₀ : Over (U₀ : Scheme.{0})) [IsAbelianScheme A₀] [ModuleObj (𝓞 (P.E s)) A₀]
    (U : {x : Spec (CommRingCat.of (𝓞 K)) // x ∉ U₀} → (Spec (CommRingCat.of (𝓞 K))).Opens)
    (mem : ∀ w, w.1 ∈ U w) (A : ∀ w, Over (U w : Scheme.{0}))
    [∀ w, IsAbelianScheme (A w)] [∀ w, ModuleObj (𝓞 (P.E s)) (A w)]
    (W : {x : Spec (CommRingCat.of (𝓞 K)) // x ∉ U₀} → (Spec (CommRingCat.of (𝓞 K))).Opens)
    (ne : ∀ w, (W w : Set (Spec (CommRingCat.of (𝓞 K)))).Nonempty)
    (loc : ∀ w, W w ≤ U w) (ini : ∀ w, W w ≤ U₀)
    (ψ : ∀ w, overRestrict (A w) (loc w) ≅ overRestrict A₀ (ini w))
    (lin : ∀ w, IsLinear (R := 𝓞 (P.E s)) (ψ w).hom)
    {Q : Over (Spec (CommRingCat.of ℂ))} [IsAbelianScheme Q] [ModuleObj (𝓞 (P.E s)) Q]
    (π : (Over.map (complexPointOfGoodOpen K U₀ hU₀)).obj Q ⟶ A₀)
    (hQ : IsGroupBaseChange (R := 𝓞 (P.E s)) _ π)
    (u : Uniformisation Q (P.Φ s × Unit → ℂ)) (lat : u.lattice = realLattice (P.E s) Unit)
    (cm : ∀ (a : 𝓞 (P.E s)) z, u.expMap (cmActionFock (P.E s) Unit a z) = a • u.expMap z)
    {J₀ : Type} [Finite J₀] {N : LineBundle Q.left J₀} (emb : N.IsProjEmbedding Q.hom)
    (par : N.picClass.ParallelogramLaw) (coeff : IntermediateField ℚ ℂ) [NumberField coeff] :
    ∃ (I : Type) (_ : Fintype I) (L : LineBundle Q.left I),
      HasPolarizedProjectivePower (E := P.E s) L (atGeneric (O := ℂ) u.expMap) 2 ∧
      (L.pull (-𝟙 Q).left).IsIsomorphic L ∧
      ∃ (B : Over (Spec (CommRingCat.of (𝓞 K)))) (_ : IsAbelianScheme B) (_ : ModuleObj (𝓞 (P.E s)) B)
        (e : Q ≅ (Over.pullback (complexBase K.val.toRingHom)).obj B), IsLinear (R := 𝓞 (P.E s)) e.hom ∧
        ∀ {J : Type} (R : LineBundle B.left J), R.picClass.CubeLaw →
          (∃ x : ComplexPoint ((Over.pullback (complexBase K.val.toRingHom)).obj B),
            (L.pull e.inv.left).picClass =
              ((R.pull ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app B).left).pull (translation x).left).picClass) →
          ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F), K ≤ F ∧ coeff ≤ F ∧
            ∀ (T : IntermediateField ℚ ℂ) [NumberField T], F ≤ T → ∃ G : IntegralCMStage P s T,
              G.HasHalfReadings ∧ ∃ i : (Over.pullback (complexBase T.val.toRingHom)).obj G.principal.group ≅ Q,
                ∀ z, G.uniformisation.expMap z ≫ i.hom = u.expMap z := by
  obtain ⟨I, fin, L, _, _, power, symm, _⟩ := exists_signedVacuum_on_projective_halfIdeal u lat emb par
  obtain ⟨B, ab, act, e, lin⟩ := exists_markedGroup_of_goodOpens (P := P) (s := s)
    U₀ hU₀ A₀ U mem A W ne loc ini ψ lin π hQ
  let : IsLinear (R := 𝓞 (P.E s)) e.hom := lin
  refine ⟨I, fin, L, power, symm, B, ab, act, e, lin, fun R cube ref ↦ ?_⟩
  exact cofinal_halfReadings_on_markedVariety u
    (exists_integralCMStage_on_translatedMarkedVariety B u lat cm e L R cube ref two_ne_zero power coeff)

end ERH.VacuumDescent.CubicalFibreModel
