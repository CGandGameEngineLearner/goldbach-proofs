import New.Derivatives.Sharpness.TameCubicalPullback
import New.Derivatives.Vacuum.MarkedGenericFibre
import New.Derivatives.Vacuum.MarkedStageRosati
import New.Derivatives.Vacuum.MarkedThetaPowersCube
import New.Derivatives.Vacuum.MarkedStageIdealKernel
import New.Derivatives.Sharpness.CubicalLevelSections
import New.Derivatives.Sharpness.PrincipalSectionLowerWitness

/-! # The CM level isogeny on the integral principal line -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry New New.Variety NumberField
open scoped MonoidalCategory

namespace ERH.VacuumDescent.CubicalFibreModel

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
  {P : Parameters k} {s : ℕ} {F : IntermediateField ℚ ℂ} [NumberField F]
  (G : MarkedPrincipalCMStage P s F)

/-- Multiplication by the CM level scalar pulls the principal line to the norm power.
The integral section map specializes over the indicated isogeny on the residue fibre.
In particular, the actual principal generator survives this pullback at every place. -/
theorem MarkedPrincipalCMStage.integralLevelIsogeny
    (b : 𝓞 (P.E s)) (hb : b ≠ 0) {n : ℕ} (hn : b * star b = (n : 𝓞 (P.E s)))
    (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    let D := G.principal
    let σ := F.val.toRingHom
    let host := D.model G.parallelogram
    let R := embValRing (p := p)
    letI : ModuleObj (𝓞 (P.E s)) D.group := G.action
    let m := b • 𝟙 D.group
    let A := placeModel σ host p
    let L : LineBundle A.left _ := placeLine σ host p n
    let A₀ := specialFibre σ host p
    let g := pullback.fst D.group.hom (integralBase σ p) ≫ m.left
    letI : ModuleObj (𝓞 (P.E s)) A₀ := New.instModuleObjObjOverSchemePullback (A := D.group) (residueBase σ p)
    let f := b • 𝟙 A₀
    let incl := fibreToPlace σ host p
    let red := pullSections (X := A) (X' := A₀) (L := L) (IsLocalRing.residue R)
      (fibreToPlace_isPullback σ host p).w rfl
    IsIsogeny m ∧ IsIsogeny f ∧ QuasiCompact f.left ∧ IsSchemeTheoreticallyDominant f.left ∧
      incl ≫ g = f.left ≫ fibreMap σ host p ∧
      ∃ pull : D.line.H0 (𝓞 F) → L.H0 (X := A.left) R,
        IsSectionLift (X := D.group) (X' := A) L D.line g pull ∧ red (pull (D.basis ())) ≠ 0 := by
  intro D σ host R
  let : ModuleObj (𝓞 (P.E s)) D.group := G.action
  intro m A L A₀ g
  let : ModuleObj (𝓞 (P.E s)) A₀ := New.instModuleObjObjOverSchemePullback (A := D.group) (residueBase σ p)
  intro f incl red
  have globalIsog : IsIsogeny m := isIsogeny_globalOrderScalar D.group b hb
  have residueIsog : IsIsogeny f := isIsogeny_globalOrderScalar A₀ b hb
  have square : incl ≫ g = f.left ≫ fibreMap σ host p := by
    have nat := (isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := D.group) (residueBase σ p)).smul_id_comp b
    exact (pullback.lift_fst_assoc ..).trans nat.symm
  have cls := G.pull_cm_eq_nsmul P s b hn
  obtain ⟨T, hT⟩ := exists_isSectionLift (L := D.line) (N := D.line.pow n) m
    ((LineBundle.picClass_pow n).trans cls.symm)
  let a := (σ.comp (algebraMap (𝓞 F) F)).codRestrict embValRing.toSubring (norm_ringOfIntegers_le (ιₚ.comp σ))
  have pullBase := isSectionLift_pullSections (X := D.group) (X' := A) (L := D.line.pow n)
    a pullback.condition (rfl : L = _)
  let pull := pullSections (X := D.group) (X' := A) (L := D.line.pow n) a pullback.condition (rfl : L = _) ∘ T
  have integral : IsSectionLift (X := D.group) (X' := A) L D.line g pull := pullBase.comp hT
  refine ⟨globalIsog, residueIsog, inferInstance, inferInstance, square, pull, integral, ?_⟩
  exact D.pullBasis_reduction_ne_zero σ G.parallelogram p (fibreToPlace_isPullback σ host p).w
    integral f.left square

open New.Space New.LevelPrimeJetImage CartesianMonoidalCategory in
/-- Integral translations over the prescribed signed Weil shifts. Multiplication
by the level scalar sends each source point to its adjoint-cleared target.
The actual norm power admits a geometric translation lift at every such point. -/
theorem MarkedPrincipalCMStage.normLevelTranslationLifts (β : 𝓞 (P.E s)) (hne : β ≠ 0)
    {n : ℕ} (norm : β * star β = (n : 𝓞 (P.E s))) (𝔪 : Modulus (P.E s))
    (level : 𝔪.ideal = Ideal.span {β}) (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    let σ := F.val.toRingHom
    let M := G.principal.model G.parallelogram
    let A := placeModel σ M p
    let L := placeLine σ M p n
    letI : ModuleObj (𝓞 (P.E s)) M.group := G.action
    letI : ModuleObj (𝓞 (P.E s)) A := instModuleObjObjOverSchemePullback (A := M.group) (integralBase σ p)
    ∃ U : Uniformisation A (P.Φ s × Unit → ℂ), U.lattice = realLattice (P.E s) Unit ∧
      (∀ z, atGeneric U.expMap z ≫ pullback.fst M.group.hom (integralBase σ p) =
        (markedExpMap (M := M) G.uniformisation z).left) ∧
      ∀ e : 𝔪.ResidueRing,
        let γ : Unit → P.E s := fun _ ↦
          -(tameRepresentative (stdSpace (P.E s) Unit) (stdSpace (P.E s) Unit) 𝔪 (fun _ ↦ e) ((),()))
        let w := realImage ((β : P.E s)⁻¹ • γ)
        n • w ∈ U.lattice ∧ β • U.expMap w = U.expMap (realImage γ) ∧
          ∃ ψ : Module.End (embValRing (p := p)) (L.H0 (X := A.left) (embValRing (p := p))),
            IsTranslationLift L (U.expMap w) ψ := by
  let σ := F.val.toRingHom
  let M := G.principal.model G.parallelogram
  let A := placeModel σ M p
  let v := integralBase σ p
  let := G.action
  let : ModuleObj (𝓞 (P.E s)) M.group := G.action
  obtain ⟨U, lattice, generic, cm⟩ := exists_integralReadingUniformisation σ M p G.uniformisation
    (fun a z ↦ cmActionFock (P.E s) Unit a z) G.uniformisation_cm
  have lat : U.lattice = realLattice (P.E s) Unit := lattice.trans G.lattice
  refine ⟨U, lat, generic, fun e ↦ ?_⟩
  let T := tameRepresentative (stdSpace (P.E s) Unit) (stdSpace (P.E s) Unit) 𝔪 (fun _ ↦ e)
  let γ : Unit → P.E s := fun _ ↦ -T ((),())
  let w := realImage ((β : P.E s)⁻¹ • γ)
  have nz : (β : P.E s) ≠ 0 := by exact_mod_cast hne
  have norm' : (β : P.E s) * (star β : 𝓞 (P.E s)) = (n : P.E s) := by exact_mod_cast norm
  have clear := tameRepresentative_cleared (stdSpace (P.E s) Unit) (stdSpace (P.E s) Unit) 𝔪 β level (fun _ ↦ e)
  have mem : (star β : P.E s) • γ ∈ idealLattice (P.E s) Unit := by
    have same : (star β : P.E s) • γ = -(fun _ : Unit ↦ ((star β : P.E s) • T) ((),())) := by
      ext j
      simp [γ]
    rw [same]
    exact (idealLattice (P.E s) Unit).neg_mem (fun _ ↦ clear ((),()))
  have tors : n • w ∈ U.lattice := by
    rw [lat]
    apply mem_realLattice.mpr
    refine ⟨(star β : P.E s) • γ, mem, ?_⟩
    change realImageHom ((star β : P.E s) • γ) = n • realImageHom ((β : P.E s)⁻¹ • γ)
    rw [← map_nsmul]
    apply congrArg realImageHom
    ext j
    change (star β : P.E s) * γ j = n • ((β : P.E s)⁻¹ * γ j)
    rw [nsmul_eq_mul, ← norm']
    field_simp
    exact mul_comm _ _
  have target : cmActionFock (P.E s) Unit β w = realImage γ := by
    change cmActionFock (P.E s) Unit β (realImage ((β : P.E s)⁻¹ • γ)) = _
    rw [cmActionFock_realImage, smul_inv_smul₀ nz]
  have killed : n • U.expMap w = 0 := by rw [← map_nsmul]; exact (U.eq_zero_iff _).mp tors
  refine ⟨tors, (cm β w).symm.trans (congrArg U.expMap target), exists_isTranslationLift_iff.mpr ?_⟩
  have par := parallelogram_baseChange v M.line G.parallelogram
  let π := pullback.fst M.group.hom v
  have power : (placeLine σ M p n).picClass = n • (M.line.pull π).picClass := by
    rw [placeLine, ← Pic.pull_picClass, LineBundle.picClass_pow, map_nsmul, Pic.pull_picClass]
  rw [power, par.nsmul_pairing_eq_pairing_nsmul, ← comp_nsmul, killed]
  have cz : toUnit A ≫ (0 : 𝟙_ _ ⟶ A) = (0 : A ⟶ A) := AddMonObj.comp_zero _
  change (M.line.pull π).picClass.pairing (toUnit A ≫ (0 : 𝟙_ _ ⟶ A)) (𝟙 A) = 0
  rw [cz, Pic.pairing, zero_add]
  abel

end ERH.VacuumDescent.CubicalFibreModel
