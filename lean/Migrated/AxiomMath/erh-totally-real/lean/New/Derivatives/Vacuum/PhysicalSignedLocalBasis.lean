import New.Derivatives.Vacuum.PhysicalHalfIdealSignedStage
import New.Derivatives.Vacuum.DivisionPairingSpecialization
import Lib.Shimura.AbelianScheme.CMGoodArithmeticNeighbourhood

/-! # The normalized integral Weil section on every valuative fibre of a marked principal stage -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits New New.Space NumberField
open New.Variety
open scoped MonoidalCategory
namespace ERH.VacuumDescent.CubicalFibreModel

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

open New.Variety in
/-- Reduction of a section on the specified local model along its residue map. -/
def HasNonzeroSpecialFibre {R : Type} [CommRing R] [IsLocalRing R] (A : Over (Spec (.of R)))
    {I : Type} {L : LineBundle A.left I} (u : L.H0 R) : Prop :=
  let f := IsLocalRing.residue R
  let Y := (Over.pullback (specMap f)).obj A
  let π := pullback.fst A.hom (specMap f)
  pullSections (X := A) (X' := Y) f pullback.condition (M := L.pull π) rfl u ≠ 0

/-- A section which survives reduction and spans a line after extension is
already a basis over the valuation ring. -/
private theorem basis_of_nonzero_reduction {C : Type} [Field C] (O : ValuationSubring C)
    {M V : Type*} [AddCommGroup M] [Module O M] [AddCommGroup V] [Module (IsLocalRing.ResidueField O) V]
    (coeff : M →ₛₗ[O.subtype] C) (inj : Function.Injective coeff)
    (red : M →ₛₗ[IsLocalRing.residue O] V) (u : M) (hu : red u ≠ 0) :
    ∃ b : Module.Basis Unit O M, b () = u := by
  have un : u ≠ 0 := fun h ↦ hu (h ▸ map_zero red)
  have c0 : coeff u ≠ 0 := (map_ne_zero_iff coeff inj).mpr un
  have span (v : M) : ∃ a : O, a • u = v := by
    let c := coeff v / coeff u
    have eqn : c * coeff u = coeff v := div_mul_cancel₀ _ c0
    have mem : c ∈ O := by
      by_contra bad
      have hn : c ≠ 0 := fun h ↦ bad (h ▸ O.zero_mem)
      let b : O := ⟨c⁻¹, (O.mem_or_inv_mem c).resolve_left bad⟩
      have nonunit : ¬ IsUnit b := by
        rintro ⟨e, he⟩
        apply bad
        have ev : ((e : O) : C) = c⁻¹ := congrArg O.subtype he
        have prod := congrArg O.subtype e.inv_val
        change ((↑e⁻¹ : O) : C) * ((↑e : O) : C) = 1 at prod
        rw [ev, ← div_eq_mul_inv, div_eq_one_iff_eq hn] at prod
        exact prod ▸ (↑e⁻¹ : O).property
      have mul : b • v = u := inj (by
        rw [map_smulₛₗ, ← eqn]
        exact inv_mul_cancel_left₀ hn _)
      apply hu
      rw [← mul, map_smulₛₗ, (IsLocalRing.residue_eq_zero_iff _).mpr ((IsLocalRing.mem_maximalIdeal _).mpr nonunit),
        zero_smul]
    exact ⟨⟨c, mem⟩, inj (by rw [map_smulₛₗ]; exact eqn)⟩
  let F : O →ₗ[O] M := LinearMap.toSpanSingleton O M u
  have finj : Function.Injective F := by
    intro a b h
    apply Subtype.ext
    change O.subtype a = O.subtype b
    apply mul_right_cancel₀ c0
    simpa only [F, LinearMap.toSpanSingleton_apply, map_smulₛₗ, smul_eq_mul] using congrArg coeff h
  let e := LinearEquiv.ofBijective F ⟨finj, span⟩
  refine ⟨(Module.Basis.singleton Unit O).map e, ?_⟩
  rw [Module.Basis.map_apply, Module.Basis.singleton_apply]
  exact one_smul O u

open New.Variety in
/-- On the marked complex generic fibre a section is a scalar times the
unique Weil vector. Nonzero reduction forces that scalar to be integral
relative to the prescribed local vacuum. -/
theorem physicalVacuumBasis_of_nonzero_reduction (P : Parameters k) (s : ℕ)
    {ℓ : ℕ} [Fact ℓ.Prime] [PadicPlace ℓ] (A : Over (Spec (.of (embValRing (p := ℓ)))))
    [IsAbelianScheme A] (t : (P.cmVariety s).left ⟶ A.left)
    (cart : IsPullback t (P.cmVariety s).hom A.hom (specMap embValRing.subtype))
    {I : Type} (L : LineBundle A.left I)
    (signed : Pic.pull t L.picClass = (physicalSignedLine P s).line.picClass)
    (u : L.H0 (embValRing (p := ℓ))) (red : HasNonzeroSpecialFibre A u) :
    ∃ b : Module.Basis Unit (embValRing (p := ℓ)) (L.H0 (embValRing (p := ℓ))), b () = u := by
  let O := embValRing (p := ℓ)
  let Q := P.cmVariety s
  let S := physicalSignedLine P s
  let f := specMap O.subtype
  have : IsDominant f := ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr (by
    change RingHom.ker O.subtype ≤ _
    rw [(RingHom.injective_iff_ker_eq_bot _).mp Subtype.val_injective]
    exact bot_le)⟩
  have : IsSchemeTheoreticallyDominant f := .of_isDominant _
  have : IsSchemeTheoreticallyDominant t := by rw [← cart.isoPullback_hom_fst]; infer_instance
  have : QuasiCompact t := MorphismProperty.of_isPullback cart.flip inferInstance
  let G := pullSections (X := A) (X' := Q) O.subtype cart.w (M := L.pull t) rfl
  have gInj := (isSectionLift_pullSections (X := A) (X' := Q) (L := L) O.subtype cart.w rfl).injective
  obtain ⟨T, lift⟩ := exists_isSectionLift (L := L.pull t) (N := S.line) (𝟙 Q)
    (by simpa [Q, S] using signed.symm)
  have coord : Function.Injective (S.basis.coord ()) := by
    intro a b h
    exact S.basis.repr.injective (Finsupp.ext fun j ↦ by cases j; exact h)
  let c := (S.basis.coord ()).comp (T.comp G)
  let h := IsLocalRing.residue O
  let B := (Over.pullback (specMap h)).obj A
  let π := pullback.fst A.hom (specMap h)
  let reduction := pullSections (X := A) (X' := B) h pullback.condition (M := L.pull π) rfl
  exact basis_of_nonzero_reduction O c (coord.comp (lift.injective.comp gInj)) reduction u red

/-- The pullback of the specified principal section survives on the residue
fibre of the chosen valuation ring. The residue point can lie on any chart. -/
theorem PrincipalThetaModel.nonzero_arcReduction {K : Type} [Field K] [NumberField K]
    (D : PrincipalThetaModel K) (σ : K →+* ℂ) (par : D.line.picClass.ParallelogramLaw)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    let O := embValRing (p := p)
    let M := D.model par
    let A := arcGroup σ M p
    let π := arcProjection σ M p
    let g := (σ.comp (algebraMap (𝓞 K) K)).codRestrict O.toSubring (norm_ringOfIntegers_le (ιₚ.comp σ))
    HasNonzeroSpecialFibre A (pullSections (X := D.group) (X' := A) g pullback.condition (M := D.line.pull π) rfl (D.basis ())) := by
  intro O M A π g
  let ρ := specMap (IsLocalRing.residue O)
  let Z := specialFibre σ M p
  let Y := (Over.pullback ρ).obj A
  let f := fibreMap σ M p
  let a : Z.left ⟶ A.left := pullback.lift f (Z.hom ≫ ρ) (by
    rw [Category.assoc]
    exact (Over.w ((Over.mapPullbackAdj (residueBase σ p)).counit.app M.group)))
  let b : Z.left ⟶ Y.left := pullback.lift a Z.hom (pullback.lift_snd ..)
  have back : b ≫ pullback.fst A.hom ρ ≫ π = f := by
    rw [← Category.assoc, show b ≫ pullback.fst A.hom ρ = a from pullback.lift_fst ..]
    exact pullback.lift_fst ..
  obtain ⟨x, i, _, hx⟩ := (fibre_tests_of_nonzero_reduction (N := 2) D.isSection par (by decide)
    (D.reduced_ne_zero σ par p)).1
  intro zero
  have hz := congrArg (fun w : ((D.line.pull π).pull (pullback.fst A.hom ρ)).H0
    (X := Y.left) (IsLocalRing.ResidueField O) ↦ w.val i (.of _) (x ≫ b)) zero
  change D.section i _ (((x ≫ b) ≫ pullback.fst A.hom ρ) ≫ π) = 0 at hz
  have eqp : ((x ≫ b) ≫ pullback.fst A.hom ρ) ≫ π = x ≫ f :=
    (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans (congrArg (x ≫ ·) back))
  exact hx (eqp ▸ hz)

/-- On each valuation ring, the pullback of the selected integral generator
freely generates all sections. The projection of the physical torus respects
the prescribed action and its original exponential at every complex argument. -/
theorem MarkedPrincipalCMStage.placeVacuumBasis {P : Parameters k} {s : ℕ}
    {K : IntermediateField ℚ ℂ} [NumberField K] (G : MarkedPrincipalCMStage P s K)
    (i : (Over.pullback (complexBase K.val.toRingHom)).obj G.principal.group ≅ P.cmVariety s)
    (mark : ∀ z, G.uniformisation.expMap z ≫ i.hom = (P.cmVarietyUniformisation s).expMap z)
    (cm : letI := G.action; IsLinear (R := 𝓞 (P.E s)) i.hom)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    letI := G.action
    let O := embValRing (p := p)
    let A := (Over.pullback (integralBase K.val.toRingHom p)).obj G.principal.group
    let π := pullback.fst G.principal.group.hom (integralBase K.val.toRingHom p)
    let L := G.principal.line.pull π
    ∃ (t : (Over.map (specMap O.subtype)).obj (P.cmVariety s) ⟶ A)
      (b : Module.Basis Unit O (L.H0 (X := A.left) O)),
      IsGroupBaseChange (R := 𝓞 (P.E s)) _ t ∧
      Pic.pull t.left L.picClass = (physicalSignedLine P s).line.picClass ∧
      HasNonzeroSpecialFibre A (b ()) ∧
      (∀ j B y, (b ()).val j B y = G.principal.section j B (y ≫ π)) ∧
      ∀ z, ((P.cmVarietyUniformisation s).expMap z).left ≫ t.left ≫ π = G.chart.point z := by
  have point (z) : G.chart.point z = (G.uniformisation.expMap z).left ≫
      ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app G.principal.group).left := by
    let base := Variety.isGroupBaseChange_counit (O := ℤ)
      (A := (G.principal.model G.parallelogram).group) (complexBase K.val.toRingHom)
    exact complexPointEquiv_left (M := G.principal.model G.parallelogram) base (G.uniformisation.expMap z)
  let := G.action
  intro O A π L
  let σ := K.val.toRingHom
  let D := G.principal
  let : ModuleObj (𝓞 (P.E s)) D.group := G.action
  let g := (σ.comp (algebraMap (𝓞 K) K)).codRestrict O.toSubring (norm_ringOfIntegers_le (ιₚ.comp σ))
  let u := pullSections (X := D.group) (X' := A) g pullback.condition (M := L) rfl (D.basis ())
  have red := PrincipalThetaModel.nonzero_arcReduction D σ G.parallelogram p
  let bK := complexBase σ
  let πK := ((Over.mapPullbackAdj bK).counit.app D.group).left
  let base := Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := D.group) bK
  have : IsLinear (R := 𝓞 (P.E s)) i.hom := cm
  have : IsLinear (R := 𝓞 (P.E s)) i.symm.hom := by
    change IsLinear (R := 𝓞 (P.E s)) i.inv
    refine { toIsAddMonHom := inferInstance, smul_id_comp := fun a ↦ ?_ }
    rw [← cancel_mono i.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      IsLinear.smul_comp, Iso.inv_hom_id]
  have cart := ModelDescent.change_source_by_iso base i.symm
  obtain ⟨t, ht, fst⟩ := ModelDescent.factor_linear_base_change (specMap O.subtype) (integralBase σ p)
    ((Spec.map_comp _ _).symm : specMap O.subtype ≫ integralBase σ p = bK) cart
  change t.left ≫ π = i.inv.left ≫ πK at fst
  have signed : Pic.pull t.left L.picClass = (physicalSignedLine P s).line.picClass := by
    change Pic.pull t.left (Pic.pull π D.line.picClass) = _
    exact (Pic.pull_comp (q := t.left) (p := π) D.line.picClass).symm.trans
      ((congrArg (fun v ↦ Pic.pull v D.line.picClass) fst).trans (G.line_on_cmVariety P s i mark))
  obtain ⟨b, hb⟩ := physicalVacuumBasis_of_nonzero_reduction P s A t.left ht.isPullback L signed u red
  refine ⟨t, b, ht, signed, hb ▸ red, ?_, ?_⟩
  · rw [hb]
    exact fun _ _ _ ↦ rfl
  · intro z
    rw [fst, ← mark, Over.comp_left, Category.assoc, ← Category.assoc i.hom.left,
      ← Over.comp_left, i.hom_inv_id, Over.id_left, Category.id_comp]
    exact (point z).symm

open scoped Topology in
/-- Every valuative pullback of this same marked stage carries the primitive
integral basis with the signed commutator, the literal normalized reading,
and hence equality of analytic Cartier divisors, with multiplicity. -/
def MarkedPrincipalCMStage.HasPrimitivePlaceVacua {P : Parameters k} {s : ℕ}
    {K : IntermediateField ℚ ℂ} [NumberField K] (G : MarkedPrincipalCMStage P s K) (c : ℂ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
    letI := G.action
    let O := embValRing (p := p)
    let A := (Over.pullback (integralBase K.val.toRingHom p)).obj G.principal.group
    let π := pullback.fst G.principal.group.hom (integralBase K.val.toRingHom p)
    let L := G.principal.line.pull π
    ∃ (t : (Over.map (specMap O.subtype)).obj (P.cmVariety s) ⟶ A)
      (b : Module.Basis Unit O (L.H0 (X := A.left) O)),
      IsGroupBaseChange (R := 𝓞 (P.E s)) _ t ∧ Pic.pull t.left L.picClass = (physicalSignedLine P s).line.picClass ∧
      (∀ m : ℕ, m ≠ 0 → HasPhysicalDivisionPairing P s (L.pull t.left) m) ∧ HasNonzeroSpecialFibre A (b ()) ∧
      (∀ j B y, (b ()).val j B y = G.principal.section j B (y ≫ π)) ∧
      let x := fun z ↦ ((P.cmVarietyUniformisation s).expMap z).left ≫ t.left
      (∀ z, x z ≫ π = G.chart.point z) ∧
      ∀ z j, LandsIn (x z) (L.opens j) →
        G.chart.basis z j * (b ()).val j (.of ℂ) (x z) = c * entireTheta (stdSpace (P.E s) Unit).vacElem z ∧
        (∃ f : (P.Φ s × Unit → ℂ) → ℂ, AnalyticAt ℂ f z ∧ f z ≠ 0 ∧
          ∀ᶠ w in 𝓝 z, (b ()).val j (.of ℂ) (x w) = f w * entireTheta (stdSpace (P.E s) Unit).vacElem w) ∧
        ∀ f : (P.Φ s × Unit → ℂ) → ℂ, ContinuousAt f z →
          (∀ᶠ w in 𝓝 z, f w * (b ()).val j (.of ℂ) (x w) = c * entireTheta (stdSpace (P.E s) Unit).vacElem w) →
          f z = G.chart.basis z j

open scoped Topology in
theorem MarkedPrincipalCMStage.hasPrimitivePlaceVacua {P : Parameters k} {s : ℕ}
    {K : IntermediateField ℚ ℂ} [NumberField K] (G : MarkedPrincipalCMStage P s K)
    (i : (Over.pullback (complexBase K.val.toRingHom)).obj G.principal.group ≅ P.cmVariety s)
    (mark : ∀ z, G.uniformisation.expMap z ≫ i.hom = (P.cmVarietyUniformisation s).expMap z)
    (cm : letI := G.action; IsLinear (R := 𝓞 (P.E s)) i.hom) {c : ℂ} (hc : c ≠ 0)
    (read : c • entireTheta (stdSpace (P.E s) Unit).vacElem = G.chart.sectionFunction G.principal.section) :
    G.HasPrimitivePlaceVacua c := by
  let := G.action
  intro p _ _ O A π L
  obtain ⟨t, b, cart, signed, red, values, points⟩ := G.placeVacuumBasis i mark cm p
  refine ⟨t, b, cart, signed, fun m hm ↦ physicalDivisionPairing_of_signedClass P s _ signed hm, red, values, ?_⟩
  intro x
  have pt z : x z ≫ π = G.chart.point z := (Category.assoc ..).trans (points z)
  refine ⟨pt, ?_⟩
  intro z j hj
  have hz : LandsIn (G.chart.point z) (G.principal.line.opens j) := pt z ▸ landsIn_preimage.mp hj
  have eqn (w) (hw : LandsIn (G.chart.point w) (G.principal.line.opens j)) :
      G.chart.basis w j * (b ()).val j (.of ℂ) (x w) = c * entireTheta (stdSpace (P.E s) Unit).vacElem w := by
    have val := (values j (.of ℂ) (x w)).trans (congrArg (G.principal.section j (.of ℂ)) (pt w))
    exact (congrArg (G.chart.basis w j * ·) val).trans
      ((congrFun read w).trans (G.chart.sectionFunction_eq G.principal.isSection hw)).symm
  have occupied := (G.chart.holomorphic z (G.principal.isSection.1 j) hz).1
  refine ⟨eqn z hz, ⟨fun w ↦ c / G.chart.basis w j, analyticAt_const.div (G.chart.analytic z j hz)
    (G.chart.nonzero z j hz), div_ne_zero hc (G.chart.nonzero z j hz), ?_⟩, ?_⟩
  · filter_upwards [occupied] with w hw
    have nz := G.chart.nonzero w j hw
    exact ((eq_div_iff nz).mpr ((mul_comm _ _).trans (eqn w hw))).trans
      (div_mul_eq_mul_div c (G.chart.basis w j) (entireTheta (stdSpace (P.E s) Unit).vacElem w)).symm
  · intro f cont other
    have theta := isThetaFunction_iff_ahMultiplier.mp (stdSpace (P.E s) Unit).isThetaFunction_vacElem
    apply cancel_off_divisor theta.1 (stdSpace (P.E s) Unit).entireTheta_vacElem_ne_zero cont
      (G.chart.analytic z j hz).continuousAt
    filter_upwards [occupied, other] with w hw he nw
    have eq := eqn w hw
    exact mul_right_cancel₀ (right_ne_zero_of_mul (eq ▸ mul_ne_zero hc nw)) (he.trans eq.symm)

end ERH.VacuumDescent.CubicalFibreModel
