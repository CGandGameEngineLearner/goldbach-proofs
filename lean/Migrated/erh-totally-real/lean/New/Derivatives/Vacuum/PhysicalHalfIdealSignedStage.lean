import Lib.Shimura.AbelianScheme.LinearModelCoefficients
import Lib.Shimura.Uniformisation.DivisionPointDescent
import Lib.Shimura.AbelianScheme.CubeDedekindUniqueness
import New.Derivatives.Vacuum.PhysicalHalfIdealSignedVacuum
import New.Derivatives.Vacuum.IntegralCMStage

/-!
# Principalization of the signed line on the marked ideal quotient

The quotient by the stage denominator carries the geometric signed section before
one chooses a coefficient field. A good arithmetic lift and a cubical reference in
its translation class give integral stages with rational two-division readings.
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

open CategoryTheory.Limits in
/-- A marked division point of the complex fibre is rational over a finite
extension of the specified coefficient field. Conjugation preserves the
finite geometric division group and hence the orbit on the generic fibre. -/
theorem exists_numberField_divisionPoint {K : IntermediateField ℚ ℂ} [NumberField K]
    (B : Over (Spec (.of (𝓞 K)))) [IsAbelianScheme B] [ModuleObj (𝓞 Eₙ) B]
    (e : P.cmVariety n ≅ (Over.pullback (complexBase K.val.toRingHom)).obj B)
    [IsLinear (R := 𝓞 Eₙ) e.hom] {m : ℕ} (hm : m ≠ 0)
    (q : ComplexPoint ((Over.pullback (complexBase K.val.toRingHom)).obj B)) (hq : m • q = 0) :
    let X := (Over.pullback (specMap (algebraMap (𝓞 K) K))).obj B
    ∃ (T : IntermediateField ℚ ℂ) (h : K ≤ T) (_ : NumberField T) (r : Spec (.of T) ⟶ X.left),
      r ≫ X.hom = specMap (IntermediateField.inclusion h).toRingHom ∧
      specMap T.val.toRingHom ≫ r = q.left ≫ complexToNumberFieldFibre B := by
  intro X
  let a := specMap K.val.toRingHom
  let g := specMap (algebraMap (𝓞 K) K)
  let b := complexBase K.val.toRingHom
  let Y := (Over.pullback b).obj B
  obtain ⟨p, hp, fst⟩ := ModelDescent.factor_linear_base_change a g
    (d := b) (Spec.map_comp _ _).symm (isGroupBaseChange_counit (A := B) (O := 𝓞 Eₙ) b)
  have proj : p.left = complexToNumberFieldFibre B := by
    apply pullback.hom_ext
    · exact fst.trans (pullback.lift_fst ..).symm
    · exact (Over.w p).trans (pullback.lift_snd ..).symm
  let u := (P.cmVarietyUniformisation n).ofIso e (fun x y ↦ add_comp x y e.hom)
  obtain ⟨T, h, nf, r, base, eqn⟩ := Uniformisation.exists_numberField_point_of_division hp u hm q hq
  exact ⟨T, h, nf, r, base, eqn.trans (congrArg (q.left ≫ ·) proj)⟩

open CategoryTheory.Limits in
/-- Correct the generic reference itself over a finite number field. Translation
by the descended two-division section has the exact signed class on the named
complex fibre. The point is also labelled in the physical half-ideal. -/
theorem exists_numberField_signedLine_of_markedFibrePairing {K : IntermediateField ℚ ℂ} [NumberField K]
    (X : Over (Spec (.of K))) [IsAbelianScheme X] [ModuleObj (𝓞 Eₙ) X]
    {p : (Over.map (specMap K.val.toRingHom)).obj (P.cmVariety n) ⟶ X}
    (hp : IsGroupBaseChange (R := 𝓞 Eₙ) _ p) {J : Type} (N : LineBundle X.left J)
    (par : Pic.ParallelogramLaw (A := P.cmVariety n) (N.pull p.left).picClass)
    (mark : HasMarkedFibrePairing (P.cmVarietyUniformisation n) (N.pull p.left))
    (s : LineBundle.H0 (X := (P.cmVariety n).left) (N.pull p.left) ℂ) (hs : s ≠ 0) :
    ∃ (γ : Unit → P.E n), (2 : ℕ) • γ ∈ idealLattice (P.E n) Unit ∧
      let x := (P.cmVarietyUniformisation n).expMap (realImage γ)
      ((N.pull p.left).pull (translation x).left).picClass = (physicalSignedLine P n).line.picClass ∧
      ∃ (T : IntermediateField ℚ ℂ) (h : K ≤ T) (_ : NumberField T),
        let f := specMap (IntermediateField.inclusion h).toRingHom
        let Z := (Over.pullback f).obj X
        ∃ (π : (Over.map (specMap T.val.toRingHom)).obj (P.cmVariety n) ⟶ Z)
          (cart : IsGroupBaseChange (R := 𝓞 Eₙ) _ π) (z : 𝟙_ _ ⟶ Z),
          (2 : ℕ) • z = 0 ∧ cart.pullSection z = x ∧
          (((N.pull (pullback.fst X.hom f)).pull (translation z).left).pull π.left).picClass =
            (physicalSignedLine P n).line.picClass := by
  let u := P.cmVarietyUniformisation n
  obtain ⟨x, ⟨half, cls⟩, _⟩ := existsUnique_halfTranslate_of_markedFibrePairing P n (N.pull p.left) par mark s hs
  obtain ⟨γ, per, label⟩ := exists_divisionLabel_of_nsmul_eq_zero P n two_ne_zero x half
  refine ⟨γ, per, ?_⟩
  dsimp only
  rw [label]
  refine ⟨cls, ?_⟩
  obtain ⟨T, h, nf, r, hr, eqn⟩ := Uniformisation.exists_numberField_point_of_division hp u two_ne_zero x half
  let f := specMap (IntermediateField.inclusion h).toRingHom
  let b := specMap T.val.toRingHom
  let Z := (Over.pullback f).obj X
  obtain ⟨π, cart, proj⟩ := ModelDescent.factor_linear_base_change b f (ModelDescent.spMap_comp_eq rfl) hp
  let z : 𝟙_ _ ⟶ Z := Over.homMk (pullback.lift r (𝟙 _) (hr.trans (Category.id_comp f).symm))
    (pullback.lift_snd ..)
  have point : cart.pullSection z = x := by
    apply cart.pointEquiv.injective
    apply Over.OverMorphism.ext
    change (cart.pullSection z).left ≫ π.left = x.left ≫ π.left
    rw [cart.pullSection_comp]
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, proj]
      exact (congrArg (b ≫ ·) (pullback.lift_fst ..)).trans eqn
    · change b ≫ z.left ≫ Z.hom = x.left ≫ π.left ≫ Z.hom
      have w : π.left ≫ Z.hom = (P.cmVariety n).hom ≫ b := Over.w π
      rw [Over.w z, w, ← Category.assoc, Over.w x]
      simp
  have hz : (2 : ℕ) • z = 0 := by
    apply Uniformisation.pullSection_injective cart
    rw [map_nsmul, point, half, map_zero]
  refine ⟨T, h, nf, π, cart, z, hz, point, ?_⟩
  have comm := cart.translation_comp z
  rw [point] at comm
  rw [← cls]
  simp only [← LineBundle.pull_comp, ← Category.assoc]
  rw [← comm, Category.assoc, proj]

section Compare

variable {K : IntermediateField ℚ ℂ} [NumberField K]
local notation "Q" => P.cmVariety n
local notation "u" => P.cmVarietyUniformisation n

/-- Base change of the actual integral basis vector along the chosen complex embedding. -/
def MarkedPrincipalCMStage.complexGenerator (G : MarkedPrincipalCMStage P n K) :
    let X := (Over.pullback (complexBase K.val.toRingHom)).obj G.principal.group
    let π : X.left ⟶ G.principal.group.left := ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app G.principal.group).left
    (G.principal.line.pull π).H0 ℂ :=
  pullSections (X := G.principal.group) (X' := (Over.pullback (complexBase K.val.toRingHom)).obj G.principal.group)
    (K.val.toRingHom.comp (algebraMap (𝓞 K) K)) Limits.pullback.condition rfl (G.principal.basis ())

/-- The primitive basis vector stays nonzero on the marked complex fibre. -/
theorem MarkedPrincipalCMStage.complexGenerator_ne_zero (G : MarkedPrincipalCMStage P n K) : G.complexGenerator P n ≠ 0 := by
  let X := (Over.pullback (complexBase K.val.toRingHom)).obj G.principal.group
  let π : X.left ⟶ G.principal.group.left := ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app G.principal.group).left
  let L := G.principal.line.pull π
  let C := G.chart
  let base := Variety.isGroupBaseChange_counit (O := ℤ) (complexBase K.val.toRingHom) (A := G.principal.group)
  have onto : Function.Surjective C.expMap :=
    (complexPointEquiv (M := G.principal.model G.parallelogram) base).surjective.comp G.uniformisation.surjective
  obtain ⟨z,j,_,ne⟩ := G.principal.exists_nonzero_complex_reading C.expMap onto
  intro zero
  apply ne
  have ev := congrArg (fun s : L.H0 ℂ ↦ s.val j (.of ℂ) (G.uniformisation.expMap z).left) zero
  change G.principal.section j (.of ℂ) ((G.uniformisation.expMap z).left ≫ π) = 0 at ev
  exact (complexPointEquiv_left (M := G.principal.model G.parallelogram) base (G.uniformisation.expMap z)) ▸ ev

/-- The signed arithmetic chart supplies the Fock frame on the complex fibre
of its own line. The multiplier is asserted on every occupied chart. -/
theorem MarkedPrincipalCMStage.exists_fockFrame (G : MarkedPrincipalCMStage P n K) :
    let X := (Over.pullback (complexBase K.val.toRingHom)).obj G.principal.group
    let π : X.left ⟶ G.principal.group.left := ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app G.principal.group).left
    let L := G.principal.line.pull π
    let H := fockForm (InfinitePlace Eₙ × Unit)
    let χ := canonicalMultiplier H (cmActionFock Eₙ Unit (traceOneStarInt Eₙ))
    ∃ D : AnalyticPowerFrame L (atGeneric (O := ℂ) G.uniformisation.expMap) 1,
      ∀ l ∈ G.uniformisation.lattice, ∀ z j, LandsIn (G.uniformisation.expMap z).left (L.opens j) →
        D.value (z+l) j = χ l * Complex.exp (H l z + H l l / 2) * D.value z j := by
  let σ := K.val.toRingHom
  let X := (Over.pullback (complexBase σ)).obj G.principal.group
  let π : X.left ⟶ G.principal.group.left := ((Over.mapPullbackAdj (complexBase σ)).counit.app G.principal.group).left
  let L : LineBundle X.left G.principal.chart := G.principal.line.pull π
  let v := G.uniformisation
  let e := atGeneric (O := ℂ) v.expMap
  let C := G.chart
  let base := Variety.isGroupBaseChange_counit (O := ℤ) (complexBase σ) (A := G.principal.group)
  have pt (z) : C.point z = e z ≫ π :=
    complexPointEquiv_left (M := G.principal.model G.parallelogram) base (v.expMap z)
  have hit {z j} (h : LandsIn (e z) (L.opens j)) : LandsIn (C.point z) (G.principal.line.opens j) :=
    pt z ▸ landsIn_preimage.mp h
  let F : AnalyticPowerFrame L e 1 :=
    { value := C.basis
      unit := fun _ _ h ↦ C.nonzero _ _ (hit h)
      analytic := fun _ _ h ↦ C.analytic _ _ (hit h)
      changeChart := fun z j k hj hk ↦ by
        rw [pow_one]
        change C.basis z j * G.principal.line.transition j k (.of ℂ) (e z ≫ π) = C.basis z k
        rw [← pt z]
        exact C.transition z j k (hit hj) (hit hk) }
  let H := fockForm (InfinitePlace Eₙ × Unit)
  let χ := canonicalMultiplier H (cmActionFock Eₙ Unit (traceOneStarInt Eₙ))
  have shift {l} (hl : l ∈ v.lattice) (z j) (hj : LandsIn (e z) (L.opens j)) :
      F.value (z+l) j = χ l * Complex.exp (H l z + H l l / 2) * F.value z j := by
    obtain ⟨b,hb,rfl⟩ := mem_realLattice.mp (G.lattice ▸ hl)
    simpa only [F, χ, H, canonicalMultiplier_realImage (cmActionFock_traceOneStarInt Eₙ Unit), ahMultiplier]
      using C.automorphy b hb z j (hit hj)
  exact ⟨F, fun _ hl ↦ shift hl⟩

/-- The signed divisor yields a positive theta system of each degree at least
two directly on the complex fibre of the marked arithmetic group. -/
theorem MarkedPrincipalCMStage.complexPowerSystem (G : MarkedPrincipalCMStage P n K) {m : ℕ} (hm : m ≠ 0) :
    let X := (Over.pullback (complexBase K.val.toRingHom)).obj G.principal.group
    let π := ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app G.principal.group).left
    let H := fockForm (InfinitePlace Eₙ × Unit)
    let χ := canonicalMultiplier H (cmActionFock Eₙ Unit (traceOneStarInt Eₙ))
    ∃ (T : Type) (_ : Finite T) (D : LineBundle X.left T) (a : W → T → ℂ),
      D.picClass = (m + 1) • (G.principal.line.pull π).picClass ∧ Nonempty (HasThetaCoords G.uniformisation.lattice
        (atGeneric (O := ℂ) G.uniformisation.expMap) D ((m + 1) • H) (χ ^ (m + 1)) a) := by
  obtain ⟨F, shift⟩ := G.exists_fockFrame P n
  exact exists_powerSystem_of_frame G.uniformisation
    (G.lattice ▸ isAppellHumbert_realLattice (cmActionFock_traceOneStarInt Eₙ Unit)) F shift
    (parallelogram_baseChange (complexBase K.val.toRingHom) G.principal.line G.parallelogram)
    (G.complexGenerator P n) (G.complexGenerator_ne_zero P n) hm

/-- The algebraic commutator on the complex fibre of the primitive integral
line, at every positive division level and on the original marked periods. -/
theorem MarkedPrincipalCMStage.fibreCommutator (G : MarkedPrincipalCMStage P n K)
    {m : ℕ} (hm : 0 < m) {a b : Unit → Eₙ} (ha : a ∈ idealLattice Eₙ Unit) (hb : b ∈ idealLattice Eₙ Unit) :
    let X := (Over.pullback (complexBase K.val.toRingHom)).obj G.principal.group
    let π : X.left ⟶ G.principal.group.left := ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app G.principal.group).left
    HasFibreCommutator ((G.principal.line.pull π).pow m)
      (G.uniformisation.expMap ((m : ℝ)⁻¹ • realImage a)) (G.uniformisation.expMap ((m : ℝ)⁻¹ • realImage b))
      (Real.fourierChar (ratRiemannForm a b / (m : ℝ)) : ℂ) := by
  obtain ⟨F, shift⟩ := G.exists_fockFrame P n
  exact fibreCommutator_of_fockFrame G.uniformisation G.lattice
    (parallelogram_baseChange (complexBase K.val.toRingHom) G.principal.line G.parallelogram) F shift hm ha hb

/-- The primitive arithmetic line induces perfect division duality on the
complex fibre of the stage, with its original CM marking. -/
theorem MarkedPrincipalCMStage.perfectDivisionPairing (G : MarkedPrincipalCMStage P n K)
    {m : ℕ} (hm : m ≠ 0) :
    let π := ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app G.principal.group).left
    HasPerfectDivisionPairing (G.principal.line.pull π) m := by
  obtain ⟨F, shift⟩ := G.exists_fockFrame P n
  let data := isAppellHumbert_realLattice (cmActionFock_traceOneStarInt Eₙ Unit)
  let : IsPosRiemann (fockForm (InfinitePlace Eₙ × Unit)) := isPosRiemann_fockForm
  exact divisionDuality_of_frame _ G.uniformisation
    (parallelogram_baseChange (complexBase K.val.toRingHom) G.principal.line G.parallelogram)
    F (G.lattice ▸ data) shift (G.lattice ▸ dualLattice_fockForm_le_realLattice data) hm

/-- Every marked principal stage has a unique CM-linear isomorphism to the named
physical variety respecting its exponential. The quadratic theta system on the
stage suffices to construct the algebraic comparison. -/
theorem MarkedPrincipalCMStage.existsUnique_cmVarietyIso (G : MarkedPrincipalCMStage P n K) :
    letI := G.action
    ∃! i : (Over.pullback (complexBase K.val.toRingHom)).obj G.principal.group ≅ Q,
      IsLinear (R := 𝓞 Eₙ) i.hom ∧ ∀ z, G.uniformisation.expMap z ≫ i.hom = (P.cmVarietyUniformisation n).expMap z := by
  let := G.action
  let X := (Over.pullback (complexBase K.val.toRingHom)).obj G.principal.group
  let π := ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app G.principal.group).left
  let H := fockForm (InfinitePlace Eₙ × Unit)
  obtain ⟨T, _, D, a, cls, ⟨theta⟩⟩ := G.complexPowerSystem P n (m := 1) one_ne_zero
  have : IsPosRiemann ((1 + 1 : ℕ) • H) := IsPosRiemann.nsmul isPosRiemann_fockForm two_ne_zero
  have law : Pic.ParallelogramLaw (A := X) (G.principal.line.pull π).picClass :=
    parallelogram_baseChange (complexBase K.val.toRingHom) G.principal.line G.parallelogram
  have par : Pic.ParallelogramLaw (A := X) D.picClass := by
    rw [cls]
    intro Z x y
    simpa only [Pic.atPoint, map_nsmul, smul_add] using
      congrArg ((1 + 1 : ℕ) • ·) (law x y)
  obtain ⟨i, ⟨add, mark⟩, uniq⟩ := existsUnique_iso_of_thetaSystem G.uniformisation u
    (G.lattice.trans (P.lattice_cmVarietyUniformisation n).symm) theta par
    (P.isProjEmbedding_cmVarietyBundle n) (P.parallelogramLaw_cmVarietyBundle n)
  have cm (b : 𝓞 Eₙ) (z : W) :
      G.uniformisation.expMap (cmActionFock Eₙ Unit b z) = b • G.uniformisation.expMap z := by
    let g := Variety.isGroupBaseChange_counit (O := 𝓞 Eₙ) (A := G.principal.group) (complexBase K.val.toRingHom)
    apply g.pointEquiv.injective
    apply (cancel_epi (complexBaseIso K.val.toRingHom).hom).mp
    rw [map_smul, ModuleObj.comp_smul]
    exact G.cm_marked b z
  have sep := isSeparatingFamily_atGeneric_of_surjective G.uniformisation.surjective
  rw [atGeneric_eq] at sep
  refine ⟨i, ⟨⟨fun b ↦ sep.hom_ext (fun z ↦ ?_)⟩, mark⟩, fun j hj ↦ uniq j ⟨hj.1.toIsAddMonHom, hj.2⟩⟩
  rw [← Category.assoc, ModuleObj.comp_smul, Category.comp_id, ModuleObj.comp_smul, ← cm, mark, mark]
  exact P.cmVarietyUniformisation_smul n b z

private theorem MarkedPrincipalCMStage.power_on_cmVariety (G : MarkedPrincipalCMStage P n K) {m : ℕ} (hm : m ≠ 0)
    (i : (Over.pullback (complexBase K.val.toRingHom)).obj G.principal.group ≅ Q)
    (mark : ∀ z, G.uniformisation.expMap z ≫ i.hom = (P.cmVarietyUniformisation n).expMap z) :
    let π := ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app G.principal.group).left
    (m + 1) • (G.principal.line.pull (i.inv.left ≫ π)).picClass = (m + 1) • (physicalSignedLine P n).line.picClass := by
  let v := G.uniformisation
  let e := atGeneric (O := ℂ) v.expMap
  let H := fockForm (InfinitePlace Eₙ × Unit)
  let χ := canonicalMultiplier H (cmActionFock Eₙ Unit (traceOneStarInt Eₙ))
  obtain ⟨T, _, D, a, cls, ⟨coords⟩⟩ := G.complexPowerSystem P n hm
  have points (z) : atGeneric (O := ℂ) (P.cmVarietyUniformisation n).expMap z ≫ i.inv.left = e z := by
    change (((P.cmVarietyUniformisation n).expMap z) ≫ i.inv).left = _
    rw [← mark, Category.assoc, i.hom_inv_id, Category.comp_id]
    rfl
  have target : HasThetaCoords (P.cmVarietyUniformisation n).lattice
      (atGeneric (O := ℂ) (P.cmVarietyUniformisation n).expMap) (D.pull i.inv.left) ((m + 1) • H) (χ ^ (m + 1)) a :=
    { isLinearSystem := coords.isLinearSystem.pull _
      isAppellHumbert := (P.lattice_cmVarietyUniformisation n) ▸ G.lattice ▸ coords.isAppellHumbert
      mem_thetaSpace := fun j ↦ (P.lattice_cmVarietyUniformisation n) ▸ G.lattice ▸ coords.mem_thetaSpace j
      hasFieldCoords := fun z ↦ LineBundle.IsHomogeneousCoords.pull_iff.mpr ((points z).symm ▸ coords.hasFieldCoords z) }
  have result := (physicalSignedLine P n).quotient.class_of_power u (P.isProjEmbedding_cmVarietyBundle n)
    (P.parallelogramLaw_cmVarietyBundle n) (m + 1) target
  rw [← Pic.pull_picClass, cls, map_nsmul, ← Pic.pull_picClass, ← Pic.pull_comp] at result
  exact result

/-- On a marked arithmetic stage the complex line of the primitive generator has
the physical signed Picard class. Subtracting the square identity from the cubic
identity retains any possible torsion information. -/
theorem MarkedPrincipalCMStage.line_on_cmVariety (G : MarkedPrincipalCMStage P n K)
    (i : (Over.pullback (complexBase K.val.toRingHom)).obj G.principal.group ≅ Q)
    (mark : ∀ z, G.uniformisation.expMap z ≫ i.hom = (P.cmVarietyUniformisation n).expMap z) :
    let π := ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app G.principal.group).left
    (G.principal.line.pull (i.inv.left ≫ π)).picClass = (physicalSignedLine P n).line.picClass := by
  have square := G.power_on_cmVariety P n (m := 1) one_ne_zero i mark
  have cubic := G.power_on_cmVariety P n (m := 2) two_ne_zero i mark
  linear_combination (norm := module) cubic - square

/-- Normalize an algebraic line isomorphism at a point with chosen fibre
frames. The condition is independent of both line-bundle charts. -/
private theorem existsUnique_scalar_at_fibre {Y : Scheme.{0}} {I J : Type}
    {L : LineBundle Y I} {M : LineBundle Y J} (x : Spec (.of ℂ) ⟶ Y)
    {r : I → PointFn (Spec (.of ℂ))} {s : J → PointFn (Spec (.of ℂ))}
    (hr : (L.pull x).IsFrame r) (hs : (M.pull x).IsFrame s)
    {w : I × J → PointFn Y} (hw : (L.mul M.inv).IsFrame w) :
    ∃! c : ℂˣ, ∀ i j, LandsIn x (L.opens i) → LandsIn x (M.opens j) →
      (c : ℂ) * w (i,j) (.of ℂ) x * s j (.of ℂ) (𝟙 _) = r i (.of ℂ) (𝟙 _) := by
  classical
  obtain ⟨a, ha⟩ := L.exists_landsIn x
  obtain ⟨b, hb⟩ := M.exists_landsIn x
  have left {i} (hi : LandsIn x (L.opens i)) : LandsIn (𝟙 _) ((L.pull x).opens i) :=
    landsIn_preimage.mpr (by simpa using hi)
  have right {j} (hj : LandsIn x (M.opens j)) : LandsIn (𝟙 _) ((M.pull x).opens j) :=
    landsIn_preimage.mpr (by simpa using hj)
  let value := w (a,b) (.of ℂ) x * s b (.of ℂ) (𝟙 _)
  have nu : value ≠ 0 := mul_ne_zero (hw.2 (a,b) _ x (landsIn_inf.mpr ⟨ha,hb⟩)).ne_zero (hs.2 _ _ _ (right hb)).ne_zero
  let c := Units.mk0 (r a (.of ℂ) (𝟙 _) / value) (div_ne_zero (hr.2 _ _ _ (left ha)).ne_zero nu)
  have atab : (c : ℂ) * value = r a (.of ℂ) (𝟙 _) := div_mul_cancel₀ _ nu
  refine ⟨c, fun i j hi hj ↦ ?_, fun d hd ↦ ?_⟩
  · have rr := hr.1.2 i a _ _ (left hi) (left ha)
    have ss := hs.1.2 b j _ _ (right hb) (right hj)
    simp only [LineBundle.pull_transition, PointFn.pull, Category.id_comp] at rr ss
    have ww := hw.1.2 (i,j) (a,b) _ x (landsIn_inf.mpr ⟨hi,hj⟩) (landsIn_inf.mpr ⟨ha,hb⟩)
    change w (i,j) _ x = L.transition i a _ x * M.transition b j _ x * w (a,b) _ x at ww
    calc
      _ = L.transition i a _ x * ((c : ℂ) * (w (a,b) _ x * (M.transition b j _ x * s j _ (𝟙 _)))) := by rw [ww]; ring
      _ = _ := by rw [← ss, atab, ← rr]
  · apply Units.ext
    apply mul_right_cancel₀ nu
    exact ((mul_assoc ..).symm.trans (hd a b ha hb)).trans atab.symm

private theorem scale_pullback_frame {R : Type} [Field R] {A B : Over (Spec (CommRingCat.of R))}
    {I J : Type} {L : LineBundle A.left I} {M : LineBundle B.left J} {f : A.left ⟶ B.left}
    {Φ : M.H0 R → L.H0 R} {w : I × J → PointFn A.left}
    (hw : IsPullbackVia L M f Φ w) (c : R) (hc : c ≠ 0) :
    IsPullbackVia L M f (fun s ↦ c • Φ s) (fun j B x ↦ (Spec.preimage (x ≫ A.hom)).hom c * w j B x) := by
  obtain ⟨⟨⟨reg, transition⟩, unit⟩, read⟩ := hw
  refine ⟨⟨⟨fun j B C f x hx ↦ ?_, fun j k B x hj hk ↦ ?_⟩, fun j B x hx ↦ ?_⟩, ?_⟩
  · simp [reg j f x hx]
  · change _ * w j B x = (L.mul (M.pull f).inv).transition j k B x * (_ * w k B x)
    rw [transition j k B x hj hk, mul_left_comm]
  · exact ((isUnit_iff_ne_zero.mpr hc).map _).mul (unit j B x hx)
  · intro t j k B x hj hk
    rw [H0_smul, read t j k B x hj hk, mul_assoc]

/-- A nonzero section of a line whose pullback along an isomorphism has a
specified basis of rank one uniquely normalizes the algebraic section map. -/
theorem existsUnique_normalizedSectionLift {A B : Over (Spec (.of ℂ))}
    {I J : Type} (L : LineBundle A.left I) (M : LineBundle B.left J) (e : A ≅ B)
    (cls : M.picClass = L.picClass.pull e.inv.left) (b₀ : Module.Basis Unit ℂ (M.H0 ℂ))
    (v : L.H0 ℂ) (hv : v ≠ 0) :
    ∃! Φ : L.H0 ℂ ≃ₗ[ℂ] M.H0 ℂ, IsSectionLift M L e.inv.left Φ ∧ Φ v = b₀ () := by
  classical
  obtain ⟨T, lift⟩ := exists_isSectionLift e.inv cls
  let c := b₀.repr (T v) ()
  have hc : c • b₀ () = T v := by simpa [c] using b₀.sum_repr (T v)
  have nz : c ≠ 0 := by
    intro h
    apply hv
    apply lift.injective
    change T v = T 0
    rw [map_zero, ← hc, h, zero_smul]
  let T' : L.H0 ℂ →ₗ[ℂ] M.H0 ℂ := c⁻¹ • T
  have value : T' v = b₀ () := by
    change c⁻¹ • T v = _
    rw [← hc, inv_smul_smul₀ nz]
  have inj : Function.Injective T' := by
    intro x y h
    apply lift.injective
    change c⁻¹ • T x = c⁻¹ • T y at h
    exact (smul_inv_smul₀ nz (T x)).symm.trans
      ((congrArg (fun t : M.H0 ℂ ↦ c • t) h).trans (smul_inv_smul₀ nz (T y)))
  have onto (t : M.H0 ℂ) : ∃ x, T' x = t := by
    refine ⟨b₀.repr t () • v, ?_⟩
    rw [map_smul, value]
    simpa using b₀.sum_repr t
  let Φ := LinearEquiv.ofBijective T' ⟨inj, onto⟩
  refine ⟨Φ, ⟨?_, value⟩, ?_⟩
  · obtain ⟨w, hw⟩ := lift
    exact ⟨_, scale_pullback_frame hw c⁻¹ (inv_ne_zero nz)⟩
  · rintro Ψ ⟨_, hΨ⟩
    apply LinearEquiv.ext
    intro t
    let b := b₀.repr (Φ t) ()
    have coord : b • b₀ () = Φ t := by simpa [b] using b₀.sum_repr (Φ t)
    have pre : b • v = t := Φ.injective (by rw [map_smul, show Φ v = _ from value, coord])
    calc
      Ψ t = Ψ (b • v) := congrArg Ψ pre.symm
      _ = b • b₀ () := by rw [map_smul, show Ψ v = _ from hΨ]
      _ = Φ t := coord

/-- There is a unique linear equivalence on sections induced by a line-bundle
isomorphism above the marked fibre that sends the actual integral basis vector
to the normalized Weil basis vector. The comparison unit is chosen over ℂ. -/
theorem MarkedPrincipalCMStage.existsUnique_normalizedSectionIso (G : MarkedPrincipalCMStage P n K)
    (i : (Over.pullback (complexBase K.val.toRingHom)).obj G.principal.group ≅ Q)
    (mark : ∀ z, G.uniformisation.expMap z ≫ i.hom = (P.cmVarietyUniformisation n).expMap z) :
    let X := (Over.pullback (complexBase K.val.toRingHom)).obj G.principal.group
    let π : X.left ⟶ G.principal.group.left := ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app G.principal.group).left
    let L := G.principal.line.pull π
    let S := physicalSignedLine P n
    ∃! Φ : L.H0 ℂ ≃ₗ[ℂ] S.line.H0 ℂ, IsSectionLift S.line L i.inv.left Φ ∧
      Φ (G.complexGenerator P n) = S.basis () := by
  classical
  let X := (Over.pullback (complexBase K.val.toRingHom)).obj G.principal.group
  let π : X.left ⟶ G.principal.group.left := ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app G.principal.group).left
  let L := G.principal.line.pull π
  let S := physicalSignedLine P n
  have cls : S.line.picClass = L.picClass.pull i.inv.left := by
    change S.line.picClass = (G.principal.line.pull π).picClass.pull i.inv.left
    rw [Pic.pull_picClass, ← LineBundle.pull_comp]
    exact (G.line_on_cmVariety P n i mark).symm
  exact existsUnique_normalizedSectionLift L S.line i cls S.basis (G.complexGenerator P n)
    (G.complexGenerator_ne_zero P n)

open scoped TensorProduct in
/-- On a number-field model carrying the physical signed Picard class, a
basis over that same field has a unique algebraic comparison over ℂ sending
its scalar extension to the normalized physical Weil section. -/
theorem exists_numberField_normalizedSection {K : IntermediateField ℚ ℂ} [NumberField K]
    (X : Over (Spec (.of K))) [IsAbelianScheme X] [ModuleObj (𝓞 Eₙ) X]
    {p : (Over.map (specMap K.val.toRingHom)).obj Q ⟶ X}
    (hp : IsGroupBaseChange (R := 𝓞 Eₙ) _ p) {J : Type} (N : LineBundle X.left J)
    (cls : Pic.pull p.left N.picClass = (physicalSignedLine P n).line.picClass) :
    let L := ThetaPushforward.lineOver (S := ℂ) X N
    let S := physicalSignedLine P n
    ∃ b : Module.Basis Unit K (N.H0 K), ∃! Φ : L.H0 ℂ ≃ₗ[ℂ] S.line.H0 ℂ,
      IsSectionLift S.line L hp.isPullback.isoPullback.hom Φ ∧
        Φ (ThetaPushforward.extend ℂ X N (1 ⊗ₜ[K] b ())) = S.basis () := by
  classical
  let L := ThetaPushforward.lineOver (S := ℂ) X N
  let S := physicalSignedLine P n
  let e : Q ≅ ThetaPushforward.schemeOver (S := ℂ) X :=
    Over.isoMk hp.isPullback.isoPullback hp.isPullback.isoPullback_hom_snd
  have h : S.line.picClass = L.picClass.pull e.hom.left := by
    change S.line.picClass = Pic.pull hp.isPullback.isoPullback.hom
      (N.pull (CategoryTheory.Limits.pullback.fst _ _)).picClass
    rw [← Pic.pull_picClass, ← Pic.pull_comp, hp.isPullback.isoPullback_hom_fst]
    exact cls.symm
  have back : L.picClass = S.line.picClass.pull e.inv.left := by
    rw [h, ← Pic.pull_comp, ← Over.comp_left, e.inv_hom_id, Over.id_left, Pic.pull_id]
  obtain ⟨T, lift⟩ := exists_isSectionLift e.inv back
  have hv : T (S.basis ()) ≠ 0 := fun z ↦ S.basis.ne_zero () (lift.injective (z.trans T.map_zero.symm))
  obtain ⟨Φ, _, _⟩ := existsUnique_normalizedSectionLift L S.line e.symm h S.basis _ hv
  obtain ⟨b, a, ha⟩ := ThetaPushforward.exists_basis_of_geometric_line X N (S.basis.map Φ.symm)
  have ne : ThetaPushforward.extend ℂ X N (1 ⊗ₜ[K] b ()) ≠ 0 := by
    rw [ha]
    intro hz
    apply (S.basis.map Φ.symm).ne_zero ()
    rw [← inv_smul_smul₀ a.ne_zero ((S.basis.map Φ.symm) ()), hz, smul_zero]
  exact ⟨b, existsUnique_normalizedSectionLift L S.line e.symm h S.basis _ ne⟩

/-- The archimedean height coefficient of the integral generator is nonzero. It
is detected on a chart where the generator has nonzero value. -/
theorem MarkedPrincipalCMStage.vacuumCoefficient_spec (G : MarkedPrincipalCMStage P n K) :
    let c := G.chart.vacuumCoefficient (G.principal.basis ())
    c ≠ 0 ∧ c • entireTheta (stdSpace Eₙ Unit).vacElem = G.chart.sectionFunction G.principal.section := by
  let C := G.chart
  have h := ((stdSpace Eₙ Unit).isThetaFunction_iff.mp (C.isThetaFunction (G.principal.basis ()).property.1)).choose_spec
  refine ⟨?_, h⟩
  let base := Variety.isGroupBaseChange_counit (O := ℤ) (complexBase K.val.toRingHom) (A := G.principal.group)
  have onto : Function.Surjective C.expMap :=
    (complexPointEquiv (M := G.principal.model G.parallelogram) base).surjective.comp G.uniformisation.surjective
  obtain ⟨z, j, hj, hj'⟩ := G.principal.exists_nonzero_complex_reading C.expMap onto
  intro zero
  have hz := congrFun h z
  change C.vacuumCoefficient (G.principal.basis ()) * entireTheta (stdSpace Eₙ Unit).vacElem z =
    C.sectionFunction G.principal.section z at hz
  rw [zero, zero_mul, C.sectionFunction_eq G.principal.isSection hj] at hz
  exact mul_ne_zero (C.nonzero _ _ hj) hj' hz.symm

/-- In a generator-normalized algebraic comparison, the scalar carrying the
physical analytic frame to the integral one is the height coefficient of the
primitive generator. The formula holds on every occupied chart, including the
theta divisor. -/
theorem MarkedPrincipalCMStage.frame_of_normalizedSectionIso (G : MarkedPrincipalCMStage P n K)
    (i : (Over.pullback (complexBase K.val.toRingHom)).obj G.principal.group ≅ Q)
    (mark : ∀ z, G.uniformisation.expMap z ≫ i.hom = (P.cmVarietyUniformisation n).expMap z) :
    let X := (Over.pullback (complexBase K.val.toRingHom)).obj G.principal.group
    let π : X.left ⟶ G.principal.group.left := ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app G.principal.group).left
    let L := G.principal.line.pull π
    let S := physicalSignedLine P n
    ∀ (Φ : L.H0 ℂ ≃ₗ[ℂ] S.line.H0 ℂ) (w : S.chart × G.principal.chart → PointFn (P.cmVariety n).left),
      IsPullbackVia S.line L i.inv.left Φ w → Φ (G.complexGenerator P n) = S.basis () →
      ∀ z j a, LandsIn ((P.cmVarietyUniformisation n).expMap z).left (S.line.opens j) →
        LandsIn (G.chart.point z) (G.principal.line.opens a) →
        G.chart.vacuumCoefficient (G.principal.basis ()) * S.frame.value z j * w (j,a) (.of ℂ) ((P.cmVarietyUniformisation n).expMap z).left =
          G.chart.basis z a := by
  intro X π L S Φ w hw normalized z j a hj ha
  let C := G.chart
  let c := C.vacuumCoefficient (G.principal.basis ())
  let p (t : W) := ((P.cmVarietyUniformisation n).expMap t).left
  have compare (t) : p t ≫ i.inv.left = (G.uniformisation.expMap t).left := by
    change ((P.cmVarietyUniformisation n).expMap t ≫ i.inv).left = _
    rw [← mark, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  let base := Variety.isGroupBaseChange_counit (O := ℤ) (complexBase K.val.toRingHom) (A := G.principal.group)
  have point (t) : C.point t = (p t ≫ i.inv.left) ≫ π := by
    rw [compare]
    exact complexPointEquiv_left (M := G.principal.model G.parallelogram) base (G.uniformisation.expMap t)
  have hit {t} (ht : LandsIn (C.point t) (G.principal.line.opens a)) :
      LandsIn (p t ≫ i.inv.left) (L.opens a) := landsIn_preimage.mpr (point t ▸ ht)
  have hloc := (P.cmVarietyUniformisation n).holomorphicAt z (hw.1.1.1 (j,a))
    (landsIn_inf.mpr ⟨hj, landsIn_preimage.mpr (hit ha)⟩)
  have hv := isThetaFunction_iff_ahMultiplier.mp (stdSpace Eₙ Unit).isThetaFunction_vacElem
  apply cancel_off_divisor hv.1 (stdSpace Eₙ Unit).entireTheta_vacElem_ne_zero
    (((continuousAt_const.mul (S.frame.analytic z j hj).continuousAt).mul hloc.2.continuousAt) :
      ContinuousAt (fun t ↦ c * S.frame.value t j * w (j,a) (.of ℂ) (p t)) z)
    (C.analytic z a ha).continuousAt
  filter_upwards [hloc.1] with t ht nz
  obtain ⟨hj', ha'⟩ := landsIn_inf.mp ht
  have ha'' : LandsIn (C.point t) (G.principal.line.opens a) :=
    (point t).symm ▸ landsIn_preimage.mp (landsIn_preimage.mp ha')
  have value := hw.2 (G.complexGenerator P n) j a (.of ℂ) (p t) hj' (landsIn_preimage.mp ha')
  rw [normalized] at value
  change (S.basis ()).val j (.of ℂ) (p t) =
    w (j,a) (.of ℂ) (p t) * G.principal.section a (.of ℂ) ((p t ≫ i.inv.left) ≫ π) at value
  rw [← point] at value
  have read := S.reading t j hj'
  change S.frame.value t j * (S.basis ()).val j (.of ℂ) (p t) = _ at read
  rw [value, ← mul_assoc] at read
  have sread := (congrFun (G.vacuumCoefficient_spec P n).2 t).trans (C.sectionFunction_eq G.principal.isSection ha'')
  change c * entireTheta (stdSpace Eₙ Unit).vacElem t = C.basis t a * G.principal.section a (.of ℂ) (C.point t) at sread
  apply mul_right_cancel₀ (right_ne_zero_of_mul (read ▸ nz))
  change c * S.frame.value t j * w (j,a) (.of ℂ) (p t) * G.principal.section a (.of ℂ) (C.point t) = _
  linear_combination c * read + sread

/-- The algebraic line isomorphism intertwines the two analytic trivialisations
on every common chart of the marked complex fibre. -/
def MarkedPrincipalCMStage.IsFrameLift (G : MarkedPrincipalCMStage P n K)
    (i : (Over.pullback (complexBase K.val.toRingHom)).obj G.principal.group ≅ Q) :
    let π : ((Over.pullback (complexBase K.val.toRingHom)).obj G.principal.group).left ⟶ G.principal.group.left := ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app G.principal.group).left
    ((G.principal.line.pull π).H0 ℂ ≃ₗ[ℂ] (physicalSignedLine P n).line.H0 ℂ) → Prop :=
  fun Φ ↦ ∃ w, IsPullbackVia (physicalSignedLine P n).line _ i.inv.left Φ w ∧
    ∀ z j a, LandsIn ((P.cmVarietyUniformisation n).expMap z).left ((physicalSignedLine P n).line.opens j) →
      LandsIn (G.chart.point z) (G.principal.line.opens a) →
      (physicalSignedLine P n).frame.value z j * w (j,a) (.of ℂ) ((P.cmVarietyUniformisation n).expMap z).left = G.chart.basis z a

/-- Matching both analytic frames determines the map on the entire algebraic
section space. This comparison uses the nowhere-vanishing local frames at all
complex points. -/
theorem MarkedPrincipalCMStage.IsFrameLift.eq {G : MarkedPrincipalCMStage P n K}
    {i : (Over.pullback (complexBase K.val.toRingHom)).obj G.principal.group ≅ Q}
    (mark : ∀ z, G.uniformisation.expMap z ≫ i.hom = (P.cmVarietyUniformisation n).expMap z)
    {Φ Ψ} (hΦ : G.IsFrameLift P n i Φ) (hΨ : G.IsFrameLift P n i Ψ) : Φ = Ψ := by
  obtain ⟨w, hw, frame⟩ := hΦ
  obtain ⟨v, hv, frame'⟩ := hΨ
  let S := physicalSignedLine P n
  let p (z : W) := ((P.cmVarietyUniformisation n).expMap z).left
  let π := ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app G.principal.group).left
  let base := Variety.isGroupBaseChange_counit (O := ℤ) (complexBase K.val.toRingHom) (A := G.principal.group)
  apply LinearEquiv.ext
  intro s
  apply Variety.H0_ext
  intro j reg reg'
  apply (isSeparatingFamily_atGeneric_of_surjective (O := ℂ) (P.cmVarietyUniformisation n).surjective).pointFn_ext reg reg'
  intro z hj
  obtain ⟨a, ha⟩ := G.principal.line.exists_landsIn (G.chart.point z)
  have compare : p z ≫ i.inv.left = (G.uniformisation.expMap z).left := by
    change ((P.cmVarietyUniformisation n).expMap z ≫ i.inv).left = _
    rw [← mark, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have point : G.chart.point z = (p z ≫ i.inv.left) ≫ π := by
    rw [compare]
    exact complexPointEquiv_left (M := G.principal.model G.parallelogram) base (G.uniformisation.expMap z)
  have hit := landsIn_preimage.mpr (point ▸ ha)
  have equal := mul_left_cancel₀ (S.frame.nonzero z j hj) ((frame z j a hj ha).trans (frame' z j a hj ha).symm)
  exact (hw.2 s j a _ (p z) hj hit).trans ((congrArg (· * _) equal).trans (hv.2 s j a _ (p z) hj hit).symm)

/-- On the zero fibre a frame-preserving algebraic lift also carries the actual
integral rigidification to the rigidification of the signed line. -/
theorem MarkedPrincipalCMStage.IsFrameLift.atOrigin {G : MarkedPrincipalCMStage P n K}
    {i : (Over.pullback (complexBase K.val.toRingHom)).obj G.principal.group ≅ Q}
    {Φ} (h : G.IsFrameLift P n i Φ) :
    let S := physicalSignedLine P n
    let π : ((Over.pullback (complexBase K.val.toRingHom)).obj G.principal.group).left ⟶ G.principal.group.left :=
      ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app G.principal.group).left
    ∃ w, IsPullbackVia S.line (G.principal.line.pull π) i.inv.left Φ w ∧ ∀ j a,
      LandsIn (0 : ComplexPoint Q).left (S.line.opens j) →
      LandsIn (complexBase K.val.toRingHom) ((G.principal.line.pull (G.principal.model G.parallelogram).origin).opens a) →
      w (j,a) (.of ℂ) (0 : ComplexPoint Q).left * G.principal.rigidification a (.of ℂ) (complexBase K.val.toRingHom) =
        S.rigidification j (.of ℂ) (𝟙 _) := by
  intro S π
  obtain ⟨w, hw, frame⟩ := h
  refine ⟨w, hw, fun j a hj ha ↦ ?_⟩
  let C := G.chart
  have point : C.point 0 = complexBase K.val.toRingHom ≫ (G.principal.model G.parallelogram).origin := by
    simpa only [SignedCharts.torsionCharts, realImage_zero] using
      (C.torsionCharts G.principal.isSection).period_point 0 (zero_mem _)
  have hj' : LandsIn (((P.cmVarietyUniformisation n).expMap 0).left) (S.line.opens j) := by simpa using hj
  have h := frame 0 j a hj' (point ▸ landsIn_preimage.mp ha)
  rw [map_zero] at h
  apply mul_left_cancel₀ (S.frame.nonzero 0 j hj')
  rw [← mul_assoc, h, S.atOrigin j hj]
  exact C.rigidified a ha

/-- There is a unique frame-preserving comparison on sections sending the
integral generator to its archimedean height coefficient times the Weil basis.
The algebraic isomorphism producing the comparison respects the frames even
where that basis section vanishes. -/
theorem MarkedPrincipalCMStage.existsUnique_frameLift (G : MarkedPrincipalCMStage P n K)
    (i : (Over.pullback (complexBase K.val.toRingHom)).obj G.principal.group ≅ Q)
    (mark : ∀ z, G.uniformisation.expMap z ≫ i.hom = (P.cmVarietyUniformisation n).expMap z) :
    let π : ((Over.pullback (complexBase K.val.toRingHom)).obj G.principal.group).left ⟶ G.principal.group.left := ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app G.principal.group).left
    let S := physicalSignedLine P n
    let c := G.chart.vacuumCoefficient (G.principal.basis ())
    ∃! Φ : (G.principal.line.pull π).H0 ℂ ≃ₗ[ℂ] S.line.H0 ℂ,
      G.IsFrameLift P n i Φ ∧ Φ (G.complexGenerator P n) = c • S.basis () := by
  intro π S c
  obtain ⟨T, ⟨⟨w, hw⟩, normalized⟩, _⟩ := G.existsUnique_normalizedSectionIso P n i mark
  have hc := (G.vacuumCoefficient_spec P n).1
  let Φ := T.trans (LinearEquiv.smulOfUnit (M := S.line.H0 ℂ) (Units.mk0 c hc))
  have val (t) : Φ t = c • T t := rfl
  have lifted : G.IsFrameLift P n i Φ := by
    refine ⟨_, scale_pullback_frame hw c hc, ?_⟩
    intro z j a hj ha
    have frame := G.frame_of_normalizedSectionIso P n i mark T w hw normalized z j a hj ha
    change S.frame.value z j * ((Spec.preimage (((P.cmVarietyUniformisation n).expMap z).left ≫ (P.cmVariety n).hom)).hom c * _) = _
    rw [Over.w, show (Spec.preimage (𝟙_ (Over (Spec (CommRingCat.of ℂ)))).hom).hom c = c by simp]
    exact (mul_left_comm ..).trans ((mul_assoc ..).symm.trans frame)
  exact ⟨Φ, ⟨lifted, by rw [val, normalized]⟩, fun Ψ hΨ ↦ hΨ.1.eq P n mark lifted⟩

/-- The actual integral generator's line has a projectively embedding power
on its complex fibre, even though its chart cover need not itself be a
projective presentation. -/
theorem MarkedPrincipalCMStage.complexFibre_projectivePower (G : MarkedPrincipalCMStage P n K)
    (i : (Over.pullback (complexBase K.val.toRingHom)).obj G.principal.group ≅ Q)
    (mark : ∀ z, G.uniformisation.expMap z ≫ i.hom = (P.cmVarietyUniformisation n).expMap z) :
    let X := (Over.pullback (complexBase K.val.toRingHom)).obj G.principal.group
    let π := ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app G.principal.group).left
    ∃ (d : ℕ) (_ : 0 < d) (S : Type) (_ : Finite S) (B : LineBundle X.left S),
      B.picClass = d • (G.principal.line.pull π).picClass ∧ B.IsProjEmbedding X.hom := by
  let X := (Over.pullback (complexBase K.val.toRingHom)).obj G.principal.group
  let π : X.left ⟶ G.principal.group.left :=
    ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app G.principal.group).left
  obtain ⟨d, hd, S, _, B, cls, emb⟩ := physicalSignedLine_projectivePower P n
  rw [← G.line_on_cmVariety P n i mark] at cls
  have maps : i.hom.left ≫ i.inv.left ≫ π = π := by
    rw [← Category.assoc, ← Over.comp_left, i.hom_inv_id, Over.id_left, Category.id_comp]
  refine ⟨d, hd, _, inferInstance, B.pull i.hom.left, ?_, ?_⟩
  · rw [← Pic.pull_picClass, cls, map_nsmul, Pic.pull_picClass,
      ← LineBundle.pull_comp, maps]
  · exact Over.w i.hom ▸ emb.comp i.hom.left

/-- The normalized comparison and a projective power of the complex fibre come
from the marked arithmetic stage alone. The same isomorphism identifies the
primitive Picard class and carries its integral generator to the Weil section. -/
theorem MarkedPrincipalCMStage.exists_normalizedComparison (G : MarkedPrincipalCMStage P n K) :
    letI := G.action
    let X := (Over.pullback (complexBase K.val.toRingHom)).obj G.principal.group
    let π : X.left ⟶ G.principal.group.left := ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app G.principal.group).left
    let L := G.principal.line.pull π
    let S := physicalSignedLine P n
    ∃ i : X ≅ Q, IsLinear (R := 𝓞 Eₙ) i.hom ∧
      (∀ z, G.uniformisation.expMap z ≫ i.hom = (P.cmVarietyUniformisation n).expMap z) ∧
      (G.principal.line.pull (i.inv.left ≫ π)).picClass = S.line.picClass ∧
      (∃! Φ : L.H0 ℂ ≃ₗ[ℂ] S.line.H0 ℂ,
        IsSectionLift S.line L i.inv.left Φ ∧ Φ (G.complexGenerator P n) = S.basis ()) ∧
      ∃ (d : ℕ) (_ : 0 < d) (T : Type) (_ : Finite T) (D : LineBundle X.left T),
        D.picClass = d • L.picClass ∧ D.IsProjEmbedding X.hom := by
  obtain ⟨i, ⟨lin, mark⟩, _⟩ := G.existsUnique_cmVarietyIso P n
  exact ⟨i, lin, mark, G.line_on_cmVariety P n i mark, G.existsUnique_normalizedSectionIso P n i mark,
    G.complexFibre_projectivePower P n i mark⟩

/-- The powers of the actual primitive integral line of degree at least two give
basepoint-free projective coordinates over each marked valuation ring. The
coefficients in these coordinates are sections over that ring. -/
theorem MarkedPrincipalCMStage.valuationPowerCoordinates (G : MarkedPrincipalCMStage P n K)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] {d : ℕ} (hd : 2 ≤ d) :
    let M := G.principal.model G.parallelogram
    let A := arcGroup K.val.toRingHom M p
    let L := arcPower K.val.toRingHom M p d
    ∃ (T : Type) (_ : Finite T) (f : A.left ⟶ ProjSpace T) (s : T → L.H0 (embValRing (p := p))),
      L.picClass = ((ProjSpace.hyperplaneBundle T).pull f).picClass ∧
      ∀ i (B : CommRingCat) (t : Spec B ⟶ A.left), LandsIn t (L.opens i) →
        ((ProjSpace.hyperplaneBundle T).pull f).IsHomogeneousCoords t (fun j ↦ (s j).val i B t) := by
  let M := G.principal.model G.parallelogram
  let A := arcGroup K.val.toRingHom M p
  let L := arcPower K.val.toRingHom M p d
  obtain ⟨T, _, s, gen⟩ := exists_generators_arcPower G.principal.isSection G.parallelogram hd
    (G.principal.reduced_ne_zero K.val.toRingHom G.parallelogram p)
  obtain ⟨f, cls, coords⟩ := L.exists_picClass_eq_pull_hyperplane (𝟙 A.left)
    (fun j ↦ (s j).property.1) (fun i k _ t h ↦ gen i k (t ≫ 𝟙 A.left) h)
  exact ⟨T, inferInstance, f, s, cls, coords⟩

open scoped TensorProduct in
/-- On the marked complex points, the section of the number-field line has
the Weil reading in every common chart. The comparison functions are units
even on the theta divisor. -/
theorem normalizedSection_chartReadings {K : IntermediateField ℚ ℂ} [NumberField K]
    (X : Over (Spec (.of K))) [IsAbelianScheme X] [ModuleObj (𝓞 Eₙ) X]
    {p : (Over.map (specMap K.val.toRingHom)).obj Q ⟶ X}
    (hp : IsGroupBaseChange (R := 𝓞 Eₙ) _ p) {J : Type} (N : LineBundle X.left J)
    (v : N.H0 K)
    (Φ : (ThetaPushforward.lineOver (S := ℂ) X N).H0 ℂ ≃ₗ[ℂ] (physicalSignedLine P n).line.H0 ℂ)
    (lift : IsSectionLift (physicalSignedLine P n).line (ThetaPushforward.lineOver (S := ℂ) X N) hp.isPullback.isoPullback.hom Φ)
    (norm : Φ (ThetaPushforward.extend ℂ X N (1 ⊗ₜ[K] v)) = (physicalSignedLine P n).basis ()) :
    let S := physicalSignedLine P n
    let L := ThetaPushforward.lineOver (S := ℂ) X N
    ∃ w, IsPullbackVia S.line L hp.isPullback.isoPullback.hom Φ w ∧
      ∀ z i j, let x := ((P.cmVarietyUniformisation n).expMap z).left
        LandsIn x (S.line.opens i) → LandsIn (x ≫ p.left) (N.opens j) →
          S.frame.value z i * w (i,j) (.of ℂ) x * v.val j (.of ℂ) (x ≫ p.left) =
            entireTheta (stdSpace Eₙ Unit).vacElem z := by
  intro S L
  obtain ⟨w, hw⟩ := lift
  refine ⟨w, hw, fun z i j hi hj ↦ ?_⟩
  let x := ((P.cmVarietyUniformisation n).expMap z).left
  let e : (P.cmVariety n).left ⟶ (ThetaPushforward.schemeOver (S := ℂ) X).left := hp.isPullback.isoPullback.hom
  let V := ThetaPushforward.extend ℂ X N (1 ⊗ₜ[K] v)
  have point : (x ≫ e) ≫ ThetaPushforward.projection (S := ℂ) X = x ≫ p.left := by
    exact (Category.assoc x e _).trans (congrArg (x ≫ ·) hp.isPullback.isoPullback_hom_fst)
  have val : V.val j (.of ℂ) (x ≫ e) = v.val j (.of ℂ) (x ≫ p.left) := by
    change (Spec.preimage ((x ≫ e) ≫ (ThetaPushforward.schemeOver (S := ℂ) X).hom)).hom 1 *
      v.val j (.of ℂ) ((x ≫ e) ≫ ThetaPushforward.projection (S := ℂ) X) = _
    rw [map_one, one_mul, point]
  have h := hw.2 V i j (.of ℂ) x hi (landsIn_preimage.mpr (point.symm ▸ hj))
  rw [show Φ V = S.basis () from norm, val] at h
  rw [mul_assoc, ← h]
  exact S.reading z i hi

/-- Algebraic lifts between the same two complex lines agree if their
fibre isomorphisms agree at the origin on one pair of occupied charts. -/
private theorem eq_sectionLifts_of_origin {A B : Over (Spec (.of ℂ))} [IsAbelianScheme A]
    {I J : Type} {L : LineBundle A.left I} {M : LineBundle B.left J} {f : A.left ⟶ B.left}
    {Φ Ψ : M.H0 ℂ ≃ₗ[ℂ] L.H0 ℂ} {w v : I × J → PointFn A.left}
    (hw : IsPullbackVia L M f Φ w) (hv : IsPullbackVia L M f Ψ v)
    (i : I) (j : J) (hi : LandsIn (0 : ComplexPoint A).left (L.opens i))
    (hj : LandsIn ((0 : ComplexPoint A).left ≫ f) (M.opens j))
    (origin : w (i,j) (.of ℂ) (0 : ComplexPoint A).left = v (i,j) (.of ℂ) (0 : ComplexPoint A).left) :
    Φ = Ψ := by
  let o := (0 : ComplexPoint A).left
  obtain ⟨c, hc⟩ := hv.1.exists_eq_mul hw.1.1
  have hit : LandsIn o ((L.mul (M.pull f).inv).opens (i,j)) := landsIn_inf.mpr ⟨hi, landsIn_preimage.mpr hj⟩
  have one : PointFn.ofSection c (.of ℂ) o = 1 := by
    apply mul_right_cancel₀ (hv.1.2 _ _ _ hit).ne_zero
    exact (hc _ _ o hit).symm.trans (origin.trans (one_mul _).symm)
  have hX := Variety.hasConstFunctions_of_isPullback (A := A) (IsPullback.id_horiz A.hom)
  apply LinearEquiv.ext
  intro t
  apply Variety.H0_ext
  intro a reg reg'
  apply reg.ext_of_dominant (𝟙 _) reg' (M.pull f)
  intro b R x ha hb
  rw [Category.comp_id] at ha ⊢
  have val : (Spec.preimage (x ≫ A.hom)).hom (PointFn.ofSection c _ o) = PointFn.ofSection c R x := by
    simp [o, ← PointFn.isRegularOn_ofSection _ _, hX c _ _ x]
  rw [one, map_one] at val
  have chart : LandsIn x ((L.mul (M.pull f).inv).opens (a,b)) := landsIn_inf.mpr ⟨ha,hb⟩
  rw [hw.2 t a b R x ha (landsIn_preimage.mp hb), hv.2 t a b R x ha (landsIn_preimage.mp hb), hc _ _ x chart]
  change (PointFn.ofSection c R x * _) * _ = _
  rw [← val, one_mul]

open scoped TensorProduct in
/-- Fix a rigidification of the original line over its number field. There
is a complex algebraic lift matching its value on the zero fibre with the
physical rigidification. In this lift the field generator gives an explicit
nonzero complex multiple of the normalized Weil section. -/
theorem exists_rigidified_numberField_sectionLift {K : IntermediateField ℚ ℂ} [NumberField K]
    (X : Over (Spec (.of K))) [IsAbelianScheme X] [ModuleObj (𝓞 Eₙ) X]
    {p : (Over.map (specMap K.val.toRingHom)).obj Q ⟶ X}
    (hp : IsGroupBaseChange (R := 𝓞 Eₙ) _ p) {J : Type} (N : LineBundle X.left J)
    (r : J → PointFn (Spec (.of K))) (hr : (N.pull (0 : 𝟙_ _ ⟶ X).left).IsFrame r)
    (v : N.H0 K)
    (Φ : (ThetaPushforward.lineOver (S := ℂ) X N).H0 ℂ ≃ₗ[ℂ] (physicalSignedLine P n).line.H0 ℂ)
    (lift : IsSectionLift (physicalSignedLine P n).line (ThetaPushforward.lineOver (S := ℂ) X N)
      hp.isPullback.isoPullback.hom Φ)
    (norm : Φ (ThetaPushforward.extend ℂ X N (1 ⊗ₜ[K] v)) = (physicalSignedLine P n).basis ()) :
    let S := physicalSignedLine P n
    let L := ThetaPushforward.lineOver (S := ℂ) X N
    let o := (0 : ComplexPoint (P.cmVariety n)).left
    let e := hp.isPullback.isoPullback.hom
    ∃ (c : ℂˣ) (Ψ : L.H0 ℂ ≃ₗ[ℂ] S.line.H0 ℂ) (w : S.chart × J → PointFn (P.cmVariety n).left),
      IsPullbackVia S.line L e Ψ w ∧
      Ψ (ThetaPushforward.extend ℂ X N (1 ⊗ₜ[K] v)) = (c : ℂ) • S.basis () ∧
      ∀ i j, LandsIn o (S.line.opens i) → LandsIn (o ≫ e) (L.opens j) →
        w (i,j) (.of ℂ) o * r j (.of ℂ) (specMap K.val.toRingHom) = S.rigidification i (.of ℂ) (𝟙 _) := by
  intro S L o e
  let a := specMap K.val.toRingHom
  let π := ThetaPushforward.projection (S := ℂ) X
  let zero := (0 : 𝟙_ _ ⟶ X).left
  have base : o ≫ p.left = a ≫ zero := by
    simpa only [map_zero] using hp.pullSection_comp (0 : 𝟙_ _ ⟶ X)
  have comp : o ≫ e ≫ π = a ≫ zero := (congrArg (o ≫ ·) hp.isPullback.isoPullback_hom_fst).trans base
  let rr (j : J) := (r j).pull a
  have hr' : ((L.pull e).pull o).IsFrame rr := by
    change (N.pull (o ≫ e ≫ π)).IsFrame rr
    rw [comp]
    exact hr.pull a
  obtain ⟨w, hw⟩ := lift
  obtain ⟨c, hc, _⟩ := existsUnique_scalar_at_fibre o S.rigidified hr' hw.1
  let Ψ := Φ.trans (LinearEquiv.smulOfUnit (M := S.line.H0 ℂ) c)
  refine ⟨c, Ψ, _, scale_pullback_frame hw c c.ne_zero, ?_, ?_⟩
  · change (c : ℂ) • Φ _ = _
    rw [norm]
  · intro i j hi hj
    have h := hc i j hi (landsIn_preimage.mpr hj)
    have val : rr j (.of ℂ) (𝟙 _) = r j (.of ℂ) a := by simp [rr, PointFn.pull]
    rw [val] at h
    change (Spec.preimage (o ≫ (P.cmVariety n).hom)).hom (c : ℂ) * _ * _ = _
    have id : o ≫ (P.cmVariety n).hom = 𝟙 _ := Over.w (0 : ComplexPoint (P.cmVariety n))
    rw [id]
    change (Spec.preimage (𝟙 (Spec (.of ℂ)))).hom (c : ℂ) * w (i,j) (.of ℂ) o * r j (.of ℂ) a = _
    simpa using h

open scoped TensorProduct in
/-- The coefficient comparing the rational generator to the normalized Weil
section is intrinsic after the rational zero-fibre frame is fixed. The
argument compares algebraic fibre isomorphisms at zero, even when the
theta section itself vanishes there. -/
theorem existsUnique_rigidified_numberField_coefficient {K : IntermediateField ℚ ℂ} [NumberField K]
    (X : Over (Spec (.of K))) [IsAbelianScheme X] [ModuleObj (𝓞 Eₙ) X]
    {p : (Over.map (specMap K.val.toRingHom)).obj Q ⟶ X}
    (hp : IsGroupBaseChange (R := 𝓞 Eₙ) _ p) {J : Type} (N : LineBundle X.left J)
    (r : J → PointFn (Spec (.of K))) (hr : (N.pull (0 : 𝟙_ _ ⟶ X).left).IsFrame r)
    (v : N.H0 K)
    (Φ : (ThetaPushforward.lineOver (S := ℂ) X N).H0 ℂ ≃ₗ[ℂ] (physicalSignedLine P n).line.H0 ℂ)
    (lift : IsSectionLift (physicalSignedLine P n).line (ThetaPushforward.lineOver (S := ℂ) X N)
      hp.isPullback.isoPullback.hom Φ)
    (norm : Φ (ThetaPushforward.extend ℂ X N (1 ⊗ₜ[K] v)) = (physicalSignedLine P n).basis ()) :
    let S := physicalSignedLine P n
    let L := ThetaPushforward.lineOver (S := ℂ) X N
    let o := (0 : ComplexPoint (P.cmVariety n)).left
    let e := hp.isPullback.isoPullback.hom
    ∃! c : ℂˣ, ∃ (Ψ : L.H0 ℂ ≃ₗ[ℂ] S.line.H0 ℂ) (w : S.chart × J → PointFn (P.cmVariety n).left),
      IsPullbackVia S.line L e Ψ w ∧
      Ψ (ThetaPushforward.extend ℂ X N (1 ⊗ₜ[K] v)) = (c : ℂ) • S.basis () ∧
      ∀ i j, LandsIn o (S.line.opens i) → LandsIn (o ≫ e) (L.opens j) →
        w (i,j) (.of ℂ) o * r j (.of ℂ) (specMap K.val.toRingHom) = S.rigidification i (.of ℂ) (𝟙 _) := by
  intro S L o e
  obtain ⟨c, Ψ, w, hw, val, rigid⟩ := exists_rigidified_numberField_sectionLift P n X hp N r hr v Φ lift norm
  refine ⟨c, ⟨Ψ, w, hw, val, rigid⟩, ?_⟩
  rintro d ⟨T, g, hg, other, rigid'⟩
  obtain ⟨i, hi⟩ := S.line.exists_landsIn o
  obtain ⟨j, hj⟩ := L.exists_landsIn (o ≫ e)
  have a := rigid i j hi hj
  have b := rigid' i j hi hj
  have nz := (S.rigidified.2 i (.of ℂ) (𝟙 _) (landsIn_preimage.mpr (by simpa using hi))).ne_zero
  have equal := eq_sectionLifts_of_origin hg hw i j hi hj
    (mul_right_cancel₀ (right_ne_zero_of_mul (a ▸ nz)) (b.trans a.symm))
  rw [equal, val] at other
  apply Units.ext
  simpa [S] using (congrArg (fun v ↦ S.basis.repr v ()) other.symm)

end Compare

section Named

local notation "Q" => P.cmVariety n
local notation "u" => P.cmVarietyUniformisation n

/-- Principalization above the named complex CM group. The reference is compared
with the chosen signed line, and every output exponential is compared pointwise
with the named physical uniformisation. -/
theorem exists_integralCMStage_over_physicalSignedLine
    {K : IntermediateField ℚ ℂ} [NumberField K]
    (A : Over (Spec (CommRingCat.of (𝓞 K)))) [IsAbelianScheme A] [ModuleObj (𝓞 Eₙ) A]
    (e : Q ≅ (Over.pullback (complexBase K.val.toRingHom)).obj A) [IsLinear (R := 𝓞 Eₙ) e.hom]
    {J : Type} (R : LineBundle A.left J)
    (ref : ∃ q : ComplexPoint ((Over.pullback (complexBase K.val.toRingHom)).obj A),
      ((physicalSignedModel P n).line.pull e.inv.left).picClass =
        ((R.pull ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app A).left).pull
          (translation q).left).picClass)
    (coeff : IntermediateField ℚ ℂ) [NumberField coeff] :
    ∃ (B : IntermediateField ℚ ℂ) (_ : NumberField B), K ≤ B ∧ coeff ≤ B ∧
      ∀ (U : IntermediateField ℚ ℂ) [NumberField U], B ≤ U → ∃ G : IntegralCMStage P n U,
        G.IsBaseChangeOf A ∧ G.HasHalfReadings ∧ ∃ i : (Over.pullback (complexBase U.val.toRingHom)).obj G.principal.group ≅ Q,
          ∀ z, G.uniformisation.expMap z ≫ i.hom = (P.cmVarietyUniformisation n).expMap z := by
  have cube : R.picClass.CubeLaw :=
    Pic.CubeLaw.of_pull_fibre (K.val.toRingHom.comp (algebraMap (𝓞 K) K))
      (K.val.injective.comp (IsFractionRing.injective (𝓞 K) K))
      (cubeLaw_on_fibre_of_translatedClass e (physicalSignedModel P n).line R (physicalSignedLine P n).cube ref)
  exact cofinal_halfReadings_over_markedGroup A u
    (exists_integralCMStage_over_translatedMarkedVariety A u (P.lattice_cmVarietyUniformisation n)
      (P.cmVarietyUniformisation_smul n) e (physicalSignedModel P n).line R cube ref two_ne_zero
      (physicalSignedLine P n).power coeff)

/-- Principalization above the named complex CM group. The reference is compared
with the chosen signed line, and every output exponential is compared pointwise
with the named physical uniformisation. -/
theorem exists_integralCMStage_on_physicalSignedLine
    {K : IntermediateField ℚ ℂ} [NumberField K]
    (A : Over (Spec (CommRingCat.of (𝓞 K)))) [IsAbelianScheme A] [ModuleObj (𝓞 Eₙ) A]
    (e : Q ≅ (Over.pullback (complexBase K.val.toRingHom)).obj A) [IsLinear (R := 𝓞 Eₙ) e.hom]
    {J : Type} (R : LineBundle A.left J)
    (ref : ∃ q : ComplexPoint ((Over.pullback (complexBase K.val.toRingHom)).obj A),
      ((physicalSignedModel P n).line.pull e.inv.left).picClass =
        ((R.pull ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app A).left).pull
          (translation q).left).picClass)
    (coeff : IntermediateField ℚ ℂ) [NumberField coeff] :
    ∃ (B : IntermediateField ℚ ℂ) (_ : NumberField B), K ≤ B ∧ coeff ≤ B ∧
      ∀ (U : IntermediateField ℚ ℂ) [NumberField U], B ≤ U → ∃ G : IntegralCMStage P n U,
        G.HasHalfReadings ∧ ∃ i : (Over.pullback (complexBase U.val.toRingHom)).obj G.principal.group ≅ Q,
          ∀ z, G.uniformisation.expMap z ≫ i.hom = (P.cmVarietyUniformisation n).expMap z := by
  obtain ⟨F, nf, kF, cF, stages⟩ := exists_integralCMStage_over_physicalSignedLine P n A e R ref coeff
  exact ⟨F, nf, kF, cF, fun T _ hT ↦ (stages T hT).imp fun _ h ↦ h.2⟩

/-- At each cofinal stage the marked exponential identifies the complex line and
its primitive section with the physical signed line and normalized Weil section.
A positive power of the integral generator’s line embeds its complex fibre. -/
theorem exists_integralCMStage_with_geometricEmbedding
    {K : IntermediateField ℚ ℂ} [NumberField K]
    (A : Over (Spec (CommRingCat.of (𝓞 K)))) [IsAbelianScheme A] [ModuleObj (𝓞 Eₙ) A]
    (e : Q ≅ (Over.pullback (complexBase K.val.toRingHom)).obj A) [IsLinear (R := 𝓞 Eₙ) e.hom]
    {J : Type} (R : LineBundle A.left J)
    (ref : ∃ q : ComplexPoint ((Over.pullback (complexBase K.val.toRingHom)).obj A),
      ((physicalSignedModel P n).line.pull e.inv.left).picClass =
        ((R.pull ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app A).left).pull
          (translation q).left).picClass)
    (coeff : IntermediateField ℚ ℂ) [NumberField coeff] :
    ∃ (B : IntermediateField ℚ ℂ) (_ : NumberField B), K ≤ B ∧ coeff ≤ B ∧
      ∀ (U : IntermediateField ℚ ℂ) [NumberField U], B ≤ U → ∃ G : IntegralCMStage P n U,
        G.HasHalfReadings ∧ ∃ i : (Over.pullback (complexBase U.val.toRingHom)).obj G.principal.group ≅ Q,
          (∀ z, G.uniformisation.expMap z ≫ i.hom = (P.cmVarietyUniformisation n).expMap z) ∧
          let X := (Over.pullback (complexBase U.val.toRingHom)).obj G.principal.group
          let π : X.left ⟶ G.principal.group.left := ((Over.mapPullbackAdj (complexBase U.val.toRingHom)).counit.app G.principal.group).left
          (G.principal.line.pull (i.inv.left ≫ π)).picClass = (physicalSignedLine P n).line.picClass ∧
          (∃! Φ : (G.principal.line.pull π).H0 ℂ ≃ₗ[ℂ] (physicalSignedLine P n).line.H0 ℂ,
            IsSectionLift (physicalSignedLine P n).line (G.principal.line.pull π) i.inv.left Φ ∧
              Φ (G.toMarkedPrincipalCMStage.complexGenerator P n) = (physicalSignedLine P n).basis ()) ∧
            ∃ (d : ℕ) (_ : 0 < d) (T : Type) (_ : Finite T) (D : LineBundle X.left T),
              D.picClass = d • (G.principal.line.pull π).picClass ∧ D.IsProjEmbedding X.hom := by
  obtain ⟨B, _, hK, hc, stages⟩ := exists_integralCMStage_on_physicalSignedLine P n A e R ref coeff
  refine ⟨B, inferInstance, hK, hc, fun U _ hU ↦ ?_⟩
  obtain ⟨G, half, _⟩ := stages U hU
  obtain ⟨i, _, mark, cls, norm, emb⟩ := G.toMarkedPrincipalCMStage.exists_normalizedComparison P n
  exact ⟨G, half, i, mark, cls, norm, emb⟩

end Named

/-- Use the signed quadratic system on the ideal quotient in the translated-reference
stage theorem. The cofinal stages retain both the exponential and the half readings. -/
theorem exists_physicalHalfIdeal_signedStage :
    ∃ (Q : Over (Spec (CommRingCat.of ℂ))) (_ : IsAbelianScheme Q) (_ : ModuleObj (𝓞 Eₙ) Q)
      (u : Uniformisation Q W), u.lattice = realLattice Eₙ Unit ∧
      (∀ (a : 𝓞 Eₙ) z, u.expMap (cmActionFock Eₙ Unit a z) = a • u.expMap z) ∧
      ∃ (J : Type) (_ : Fintype J) (L : LineBundle Q.left J)
        (F : CoverFrame (atGeneric u.expMap) L) (s : L.H0 ℂ),
        HasPolarizedProjectivePower (E := Eₙ) L (atGeneric (O := ℂ) u.expMap) 2 ∧ s ≠ 0 ∧
        (∀ l ∈ idealLattice Eₙ Unit, ∀ z j,
          F.value (z + realImage l) j = ahMultiplier l z * F.value z j) ∧
        (∀ z j, LandsIn (u.expMap z).left (L.opens j) →
          F.value z j * s.val j (.of ℂ) (u.expMap z).left = entireTheta (stdSpace Eₙ Unit).vacElem z) ∧
        ∀ {K : IntermediateField ℚ ℂ} [NumberField K]
          (A : Over (Spec (CommRingCat.of (𝓞 K)))) [IsAbelianScheme A] [ModuleObj (𝓞 Eₙ) A]
          (e : Q ≅ (Over.pullback (complexBase K.val.toRingHom)).obj A) [IsLinear (R := 𝓞 Eₙ) e.hom]
          {J' : Type} (R : LineBundle A.left J'),
          (∃ q : ComplexPoint ((Over.pullback (complexBase K.val.toRingHom)).obj A),
            (L.pull e.inv.left).picClass =
              ((R.pull ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app A).left).pull
                (translation q).left).picClass) →
          ∀ (coeff : IntermediateField ℚ ℂ) [NumberField coeff],
            ∃ (B : IntermediateField ℚ ℂ) (_ : NumberField B), K ≤ B ∧ coeff ≤ B ∧
              ∀ (U : IntermediateField ℚ ℂ) [NumberField U], B ≤ U → ∃ G : IntegralCMStage P n U,
                G.HasHalfReadings ∧ ∃ i : (Over.pullback (complexBase U.val.toRingHom)).obj G.principal.group ≅ Q,
                  ∀ z, G.uniformisation.expMap z ≫ i.hom = u.expMap z := by
  let D := physicalSignedLine P n
  refine ⟨P.cmVariety n, inferInstance, inferInstance, P.cmVarietyUniformisation n,
    P.lattice_cmVarietyUniformisation n, P.cmVarietyUniformisation_smul n, D.chart, inferInstance,
    D.line, D.frame, D.basis (), D.power, D.basis.ne_zero (), D.automorphy, D.reading, ?_⟩
  intro K _ A _ _ e _ J R ref coeff _
  exact exists_integralCMStage_on_physicalSignedLine P n A e R ref coeff

end ERH.VacuumDescent.CubicalFibreModel
