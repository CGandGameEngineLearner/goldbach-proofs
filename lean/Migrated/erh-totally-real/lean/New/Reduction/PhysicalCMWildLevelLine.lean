import New.Derivatives.Vacuum.MarkedIntegralLevelIsogeny
import New.Derivatives.Vacuum.IntegralIdealTorsion
import New.Reduction.PhysicalCMSplitIdealSpecialization
import New.Reduction.PhysicalCMIntegralTangents
import New.Reduction.PhysicalMarkedThetaPowers
import New.Derivatives.Vacuum.MarkedLieReading
import New.Derivatives.Sharpness.CubicQuotientJets
import New.Derivatives.Sharpness.PrincipalLevelAnalyticReading
import Lib.Shimura.AbelianScheme.NumberRingDimension

/-! # The level line from the actual split kernel of the physical isogeny -/

noncomputable section
open CategoryTheory AlgebraicGeometry New NumberField
open New.GeneralLevelSurj New.LevelPrimeJetImage
open scoped MonoidalCategory
namespace ERH.VacuumDescent.CubicalFibreModel

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] (P : Parameters k) (s : ℕ)
variable {p : ℕ} [Fact p.Prime] [PadicPlace p]

open IsLocalRing (ResidueField)
open CategoryTheory.CartesianMonoidalCategory New.Variety Classical in
private theorem primitiveWildPullback (P : Parameters k) (s : ℕ)
    {L_K : Type} [Field L_K] (σ : L_K →+* ℂ)
    (host : CubicalFibreModel (Spec (CommRingCat.of (𝓞 L_K))))
    (par : host.line.picClass.ParallelogramLaw)
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    {β : 𝓞 P.F} {p₀ p₁ : ℕ} (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (hne : p₀ ≠ p₁)
    (hp_lvl : p = p₀ ∨ p = p₁)
    (hspl₀ : SplitsCompletely (P.E s) p₀) (hspl₁ : SplitsCompletely (P.E s) p₁)
    (hβ_norm : β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F))
    (hβ_cop : Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤)
    [Fintype (𝓞 (P.E s) ⧸ levelWildIdeal P s (p := p) β)]
    (Q : Over (Spec (CommRingCat.of (ResidueField (embValRing (p := p))))))
    [AddObj Q]
    (q_iso : specialFibre σ host p ⟶ Q)
    [IsAdditive q_iso] [Etale q_iso.left] [Surjective q_iso.left] [QuasiCompact q_iso.left]
    (project : ∃ b : ℕ, ∀ d ≥ b, ∃ (I : Type) (_ : Finite I) (V : LineBundle (specialFibre σ host p).left I),
      V.IsProjEmbedding (specialFibre σ host p).hom ∧
        V.picClass = d • ((host.line.pull (fibreMap σ host p)).pow p).picClass)
    (hL_nontriv : Nontrivial (((placeLine σ host p (p * (if p = p₀ then p₁ else p₀))).pull
      (fibreToPlace σ host p)).H0 (ResidueField (embValRing (p := p)))))
    (z_ker : Additive (Multiplicative (𝓞 (P.E s) ⧸ levelWildIdeal P s (p := p) β)) →+
      (𝟙_ (Over (Spec (CommRingCat.of (ResidueField (embValRing (p := p)))))) ⟶ specialFibre σ host p))
    (hz_inj : Function.Injective z_ker)
    (hz_killed : ∀ x, z_ker x ≫ q_iso = 0)
    (hz_kerPoints : ∀ (κ' : Type) [Field κ'] [IsAlgClosed κ']
      (b : Spec (CommRingCat.of κ') ⟶ Spec (CommRingCat.of (ResidueField (embValRing (p := p)))))
      (x : Over.mk b ⟶ specialFibre σ host p),
      x ≫ q_iso = 0 → ∃ y, x = toUnit _ ≫ z_ker y) :
    let S := descendedLevelLineOfEtaleQuotientPowers P s σ host par hp₀ hp₁ hne hp_lvl hspl₀ hspl₁
      hβ_norm hβ_cop Q q_iso project hL_nontriv z_ker hz_inj hz_killed hz_kerPoints
    ((host.line.pull (fibreMap σ host p)).pow p).picClass = (S.M.pull S.q.left).picClass := by
  let : CharP (ResidueField (embValRing (p := p))) p := charP_placeResidue p
  let : IsAlgClosed (ResidueField (embValRing (p := p))) :=
    ((New.Variety.IsAbsIntegrallyClosed.of_isIntegrallyClosedIn ℂ).of_surjective
      (IsLocalRing.residue_surjective (R := embValRing (p := p)))).isAlgClosed
  let : ExpChar (ResidueField (embValRing (p := p))) p := ExpChar.prime hp.out
  let : PerfectRing (ResidueField (embValRing (p := p))) p :=
    ⟨⟨fun _ _ h ↦ (frobenius _ p).injective h, fun x ↦ IsAlgClosed.exists_pow_nat_eq x hp.out.pos⟩⟩
  have := hL_nontriv
  have hfac := mixedRow_level_factorization P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop
  have hpar_fib : (host.line.pull (fibreMap σ host p)).picClass.ParallelogramLaw (A := specialFibre σ host p) := by
    have h := Variety.isGroupBaseChange_counit (O := ℤ) (A := host.group) (residueBase σ p)
    change Pic.ParallelogramLaw (A := specialFibre σ host p)
      (host.line.pull ((Over.mapPullbackAdj (residueBase σ p)).counit.app host.group).left).picClass
    simp [Pic.ParallelogramLaw, ↓h.atPoint_picClass_pull, par _]
  refine (congrArg (fun d : ℕ ↦ ((host.line.pull (fibreMap σ host p)).pow d).picClass) (pow_one p).symm).trans ?_
  exact DescendedLevelLine.ofEtaleKernelPowers_primitive (fibreToPlace σ host p)
    (fibreToPlace_isPullback σ host p) q_iso
    (placeLine σ host p (p * (if p = p₀ then p₁ else p₀)))
    (host.line.pull (fibreMap σ host p)) z_ker p 1 (if p = p₀ then p₁ else p₀)
    (hasConstFunctions_of_isPullback (A := specialFibre σ host p) (IsPullback.id_horiz _))
    hpar_fib (by simpa [pow_one] using project)
    (by rw [placeLine_specialFibre, fibrePower, pow_one])
    (fun x ↦ by
      rw [pow_one]
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, toAdd_one]
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (Multiplicative.toAdd x)
      rw [← hr, ← map_nsmul, Ideal.Quotient.eq_zero_iff_mem, nsmul_eq_mul]
      exact Ideal.mul_mem_right r _ hfac.2.2.2.2.2.2.2.2.1)
    hz_inj hz_killed hz_kerPoints

/-- Every sufficiently high multiple of the wild power on the marked residue
fibre embeds it. This bound concerns the tensor exponent, at a fixed place. -/
theorem MarkedPrincipalCMStage.projectiveWildPowers {F : IntermediateField ℚ ℂ} [NumberField F]
    (G : MarkedPrincipalCMStage P s F)
    (powers : HasMarkedThetaPowers (E := P.E s) G.principal G.uniformisation) (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    let σ := F.val.toRingHom
    let host := G.principal.model G.parallelogram
    ∃ b : ℕ, ∀ d ≥ b, ∃ (I : Type) (_ : Finite I) (V : LineBundle (specialFibre σ host p).left I),
      V.IsProjEmbedding (specialFibre σ host p).hom ∧
      V.picClass = d • ((host.line.pull (fibreMap σ host p)).pow p).picClass := by
  let A := G.principal.group
  let σ := F.val.toRingHom
  let host := G.principal.model G.parallelogram
  let b := integralBase σ p
  let π := CategoryTheory.Limits.pullback.fst A.hom b
  let L := G.principal.line.pull π
  let := G.action
  obtain ⟨q, _, _, J, _, H, embed, cls⟩ := G.projectiveAtPlace (G.hasProjectiveGenericFibre_of_markedPowers powers) σ p
  have seed : H.picClass = q^2 • L.picClass := cls.trans (by
    rw [← Pic.pull_picClass, New.Variety.pull_nsmul_eq_sq_smul (parallelogram_baseChange b G.principal.line G.parallelogram)])
  have cube := G.principal.cubeLaw_of_markedThetaPowers P s G.uniformisation G.lattice powers
  obtain ⟨⟨_, V₂, c₂, two⟩, ⟨_, V₃, c₃, three⟩⟩ :=
    ERH.GeometricSuppliers.exists_linearSystem_two_and_three_of_principal G.principal cube G.parallelogram p
  have one : (placeLine σ host p 1).picClass = L.picClass := by
    change ((G.principal.line.pow 1).pull π).picClass = (G.principal.line.pull π).picClass
    rw [← Pic.pull_picClass, LineBundle.picClass_pow, one_smul, Pic.pull_picClass]
  refine ⟨q^2 + 2, fun d hd ↦ ?_⟩
  have hdp : q^2 + 2 ≤ d*p := hd.trans (Nat.le_mul_of_pos_right d (Fact.out : p.Prime).pos)
  obtain ⟨I, fin, V, emb, same⟩ := PrincipalThetaModel.exists_projectiveSystem_of_two_three
    embed seed two (c₂.trans (congrArg (2 • ·) one)) three (c₃.trans (congrArg (3 • ·) one)) hdp
  let j := fibreToPlace σ host p
  let π' := CategoryTheory.Limits.pullback.fst host.group.hom (integralBase σ p)
  let V' : LineBundle (placeModel σ host p).left I := V
  have cls' : V'.picClass = (d*p) • (host.line.pull π').picClass := same
  have comp : j ≫ π' = fibreMap σ host p := CategoryTheory.Limits.pullback.lift_fst _ _ _
  have pull : Pic.pull j (host.line.pull π').picClass = (host.line.pull (fibreMap σ host p)).picClass := by
    change Pic.pull j (Pic.pull π' host.line.picClass) = _
    rw [← Pic.pull_comp, comp, Pic.pull_picClass]
  have emb' : V'.IsProjEmbedding (placeModel σ host p).hom := emb
  refine ⟨I, fin, V'.pull j, emb'.of_isPullback (fibreToPlace_isPullback σ host p), ?_⟩
  calc
    (V'.pull j).picClass = Pic.pull j V'.picClass := rfl
    _ = Pic.pull j ((d*p) • (host.line.pull π').picClass) := congrArg (Pic.pull j) cls'
    _ = (d*p) • (host.line.pull (fibreMap σ host p)).picClass := by rw [map_nsmul, pull]
    _ = d • ((host.line.pull (fibreMap σ host p)).pow p).picClass := by rw [LineBundle.picClass_pow, smul_smul]

/-- High wild powers on the selected physical group at the given place. -/
theorem physicalIntegralModel_projectiveWildPowers (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    let M := physicalIntegralModel P s
    let σ := M.F.val.toRingHom
    let host := M.stage.principal.model M.stage.parallelogram
    ∃ b : ℕ, ∀ d ≥ b, ∃ (I : Type) (_ : Finite I) (V : LineBundle (specialFibre σ host p).left I),
      V.IsProjEmbedding (specialFibre σ host p).hom ∧
      V.picClass = d • ((host.line.pull (fibreMap σ host p)).pow p).picClass :=
  (physicalIntegralModel P s).stage.toMarkedPrincipalCMStage.projectiveWildPowers P s (physicalIntegralModel_markedThetaPowers P s) p

/-- The integral period lattice supplies the labels of the conjugate wild
kernel. The primitive section stays nonzero on the special fibre. An embedding of
the prescribed power then supplies the descended level line. -/
theorem physicalIntegralModel_descendedLevelLine {β : 𝓞 P.F} {p₀ p₁ : ℕ}
    (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (hne : p₀ ≠ p₁) (hp_lvl : p = p₀ ∨ p = p₁)
    (hspl₀ : SplitsCompletely (P.E s) p₀) (hspl₁ : SplitsCompletely (P.E s) p₁)
    (hβ_norm : β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F))
    (hβ_cop : Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤) :
    let M := physicalIntegralModel P s
    let σ := M.F.val.toRingHom
    let host := M.stage.principal.model M.stage.parallelogram
    let A₀ := specialFibre σ host p
    letI : ModuleObj (𝓞 (P.E s)) host.group := M.stage.action
    letI : ModuleObj (𝓞 (P.E s)) A₀ := New.instModuleObjObjOverSchemePullback (A := host.group) (residueBase σ p)
    ∀ {J : Type} [Finite J] (V : LineBundle A₀.left J), V.IsProjEmbedding A₀.hom →
      V.picClass = ((host.line.pull (fibreMap σ host p)).pow p).picClass →
      Nonempty (DescendedLevelLine (embValRing (p := p)) (Multiplicative (𝓞 (P.E s) ⧸ levelWildIdeal P s (p := p) β))
          (if p = p₀ then p₁ else p₀)) := by
  let M := physicalIntegralModel P s
  let I := levelWildIdeal P s (p := p) β
  have ne : I ≠ ⊥ := Finset.prod_ne_zero_iff.mpr fun τ _ ↦ (placeOfEmb (ιₚ.comp (Φ τ))).ne_bot
  obtain ⟨e⟩ := M.stage.toMarkedPrincipalCMStage.integralIdealTorsionEquiv p (starIdeal I) (starIdeal_ne_bot ne)
  let conj : (𝓞 (P.E s) ⧸ I) ≃+* (𝓞 (P.E s) ⧸ starIdeal I) :=
    Ideal.quotientEquiv I (starIdeal I) (starRingAut (R := 𝓞 (P.E s))) rfl
  dsimp only
  intro J _ V embed power
  let G := M.stage
  let σ := M.F.val.toRingHom
  let host := G.principal.model G.parallelogram
  let N := p * (if p = p₀ then p₁ else p₀)
  have nonzero : Nontrivial (((placeLine σ host p N).pull (fibreToPlace σ host p)).H0
      (IsLocalRing.ResidueField (embValRing (p := p)))) := by
    rw [placeLine_specialFibre]
    obtain ⟨_, _, hi, val⟩ := (fibre_tests_of_nonzero_reduction G.principal.isSection
      G.parallelogram (by decide : 2 ≤ 2) (G.principal.reduced_ne_zero σ G.parallelogram p)).1
    exact ⟨⟨_, _, reducedPowerSection_ne_zero (N := N) G.principal.isSection hi val⟩⟩
  exact physicalIntegralModel_descendedLevelLine_of_integralLabels P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop
    V embed power nonzero (e.symm.toAddMonoidHom.comp conj.toAddMonoidHom) (e.symm.injective.comp conj.injective)

/-- The quotient used by the descended line is the residue of a global ideal
isogeny with the completed universal property. Its kernel is tested with the
group law on that quotient. -/
def MarkedPrincipalCMStage.IsSplitLevelQuotient {F : IntermediateField ℚ ℂ} [NumberField F]
    (G : MarkedPrincipalCMStage P s F) (β : 𝓞 P.F)
    {B Q : Over (Spec (.of (IsLocalRing.ResidueField (embValRing (p := p)))))}
    (q₀ : B ⟶ Q) : Prop :=
    let σ := F.val.toRingHom
    let host := G.principal.model G.parallelogram
    let κ := IsLocalRing.ResidueField (embValRing (p := p))
    let I := levelWildIdeal P s (p := p) β
    let A₀ := specialFibre σ host p
    letI : ModuleObj (𝓞 (P.E s)) host.group := G.action
    letI : ModuleObj (𝓞 (P.E s)) A₀ := New.instModuleObjObjOverSchemePullback (A := host.group) (residueBase σ p)
    ∃ (_ : IsAbelianScheme Q) (q : A₀ ⟶ Q), HEq q₀ q ∧
        (∀ {T : Over (Spec (.of κ))} (x : T ⟶ A₀), x ≫ q = 0 ↔
          x ∈ Submodule.torsionBySet (𝓞 (P.E s)) _ (starIdeal I)) ∧
        ∃ (Y : Over (Spec (.of (𝓞 F)))) (_ : IsAbelianScheme Y) (_ : ModuleObj (𝓞 (P.E s)) Y)
          (f : host.group ⟶ Y) (r : Y ⟶ host.group),
          G.IsIntegralIdealQuotient (starIdeal I) f r ∧
          Etale ((Over.pullback (integralBase σ p)).map f).left ∧
          Q = (Over.pullback (residueBase σ p)).obj Y ∧ HEq q₀ ((Over.pullback (residueBase σ p)).map f)

open New.Variety in
/-- The principal line maps into this very level line by the CM scalar. The
pullback of its chosen integral generator survives reduction. -/
def MarkedPrincipalCMStage.HasPrincipalLevelPullback {F : IntermediateField ℚ ℂ} [NumberField F]
    (G : MarkedPrincipalCMStage P s F) (β : 𝓞 P.F) {n : ℕ}
    (S : DescendedLevelLine (embValRing (p := p)) (Multiplicative (𝓞 (P.E s) ⧸ levelWildIdeal P s (p := p) β)) n) : Prop :=
    let D := G.principal
    let σ := F.val.toRingHom
    let host := D.model G.parallelogram
    let b := algebraMap (𝓞 P.F) (𝓞 (P.E s)) β
    let A₀ := specialFibre σ host p
    letI : ModuleObj (𝓞 (P.E s)) D.group := G.action
    letI : ModuleObj (𝓞 (P.E s)) A₀ := New.instModuleObjObjOverSchemePullback (A := D.group) (residueBase σ p)
    ∃ (g : S.A.left ⟶ D.group.left) (pull : D.line.H0 (𝓞 F) → S.L.H0 (embValRing (p := p))),
      HEq g (CategoryTheory.Limits.pullback.fst D.group.hom (integralBase σ p) ≫ (b • 𝟙 D.group).left) ∧
      IsSectionLift S.L D.line g pull ∧
      pullSections (L := S.L) (IsLocalRing.residue (embValRing (p := p))) S.cart.w rfl (pull (D.basis ())) ≠ 0 ∧
      ∃ f : S.fiber.left ⟶ A₀.left, HEq f (b • 𝟙 A₀).left ∧ QuasiCompact f ∧
        IsSchemeTheoreticallyDominant f ∧ S.inclusion ≫ g = f ≫ fibreMap σ host p

/-- The descended line, its quotient and its chart at the integral origin all
belong to the selected physical model. -/
def MarkedPrincipalCMStage.IsSplitLevelLine {F : IntermediateField ℚ ℂ} [NumberField F]
    (G : MarkedPrincipalCMStage P s F)
    (β : 𝓞 P.F) (n : ℕ)
    (S : DescendedLevelLine (embValRing (p := p)) (Multiplicative (𝓞 (P.E s) ⧸ levelWildIdeal P s (p := p) β)) n) : Prop :=
    let σ := F.val.toRingHom
    let host := G.principal.model G.parallelogram
    let R := embValRing (p := p)
    let A₀ := specialFibre σ host p
    S.A = placeModel σ host p ∧ S.fiber = A₀ ∧ HEq S.inclusion (fibreToPlace σ host p) ∧
      HEq S.L (placeLine σ host p (p*n)) ∧ Etale S.q.left ∧
      G.IsSplitLevelQuotient P s β S.q ∧ G.HasPrincipalLevelPullback P s β S ∧
      (∀ (B : Type) [CommRing B] [IsLocalRing B] (x y : Spec (.of B) ⟶ S.fiber.left),
        x ≫ S.q.left = y ≫ S.q.left → ∃! h, x ≫ (S.deck h).left = y) ∧
      S.HasEquivariantSectionDescent ∧ S.HasAmpleQuotientPowers ∧ S.HasCubicQuotientJets ∧
      ∃ (i : S.I) (V : S.A.left.Opens) (z : P.Φ s → Γ(S.A.left,V)) (o : 𝟙_ (Over (Spec (.of R))) ⟶ S.A),
        HEq o (0 : 𝟙_ _ ⟶ placeModel σ host p) ∧ IsAffineOpen V ∧ IsEtaleChart S.A.hom V z ∧
        LandsIn o.left V ∧ LandsIn o.left (S.L.opens i) ∧
        let := S.fiberAdd
        HEq (0 : 𝟙_ _ ⟶ S.fiber) (0 : 𝟙_ _ ⟶ A₀) ∧
          (0 : 𝟙_ _ ⟶ S.fiber).left ≫ S.inclusion = specMap (IsLocalRing.residue R) ≫ o.left

/-- The zero of the actual deck fibre and the reduction of the integral zero agree. -/
theorem MarkedPrincipalCMStage.IsSplitLevelLine.fiberOrigin {F : IntermediateField ℚ ℂ} [NumberField F]
    {G : MarkedPrincipalCMStage P s F} {β : 𝓞 P.F} {n : ℕ}
    {S : DescendedLevelLine (embValRing (p := p)) (Multiplicative (𝓞 (P.E s) ⧸ levelWildIdeal P s (p := p) β)) n}
    (geom : G.IsSplitLevelLine P s β n S) :
    let σ := F.val.toRingHom
    let host := G.principal.model G.parallelogram
    let := S.fiberAdd
    HEq (0 : 𝟙_ _ ⟶ S.fiber) (0 : 𝟙_ _ ⟶ specialFibre σ host p) ∧
      ∀ x : 𝟙_ _ ⟶ S.A, HEq x (0 : 𝟙_ _ ⟶ placeModel σ host p) →
        (0 : 𝟙_ _ ⟶ S.fiber).left ≫ S.inclusion = specMap (IsLocalRing.residue _) ≫ x.left := by
  obtain ⟨_,_,_,o,ho,_,_,_,_,zero,center⟩ := geom.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨zero,fun x hx ↦ ?_⟩
  rwa [eq_of_heq (ho.trans hx.symm)] at center

/-- The split-line geometry on the selected physical model. -/
abbrev IsPhysicalSplitLevelLine (β : 𝓞 P.F) (n : ℕ)
    (S : DescendedLevelLine (embValRing (p := p)) (Multiplicative (𝓞 (P.E s) ⧸ levelWildIdeal P s (p := p) β)) n) : Prop :=
  (physicalIntegralModel P s).stage.toMarkedPrincipalCMStage.IsSplitLevelLine P s β n S

/-- Realize any specified injective residue marking by its translations on
the actual descended line over the split ideal quotient. -/
theorem MarkedPrincipalCMStage.descendedLevelLine_of_wildPoints {F : IntermediateField ℚ ℂ} [NumberField F]
    (G : MarkedPrincipalCMStage P s F)
    (powers : HasMarkedThetaPowers (E := P.E s) G.principal G.uniformisation) {β : 𝓞 P.F} {p₀ p₁ : ℕ}
    (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (hne : p₀ ≠ p₁) (hp_lvl : p = p₀ ∨ p = p₁)
    (hspl₀ : SplitsCompletely (P.E s) p₀) (hspl₁ : SplitsCompletely (P.E s) p₁)
    (hβ_norm : β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F))
    (hβ_cop : Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤) :
    let σ := F.val.toRingHom
    let host := G.principal.model G.parallelogram
    let R := embValRing (p := p)
    let κ := IsLocalRing.ResidueField R
    let I := levelWildIdeal P s (p := p) β
    let A₀ := specialFibre σ host p
    let n := if p = p₀ then p₁ else p₀
    letI : ModuleObj (𝓞 (P.E s)) host.group := G.action
    letI : ModuleObj (𝓞 (P.E s)) A₀ := New.instModuleObjObjOverSchemePullback (A := host.group) (residueBase σ p)
    let V₀ := Submodule.torsionBySet (𝓞 (P.E s)) (𝟙_ (Over (Spec (.of κ))) ⟶ A₀) (starIdeal I)
    ∀ labels : (𝓞 (P.E s) ⧸ I) →+ V₀, Function.Injective labels →
      ∃ S : DescendedLevelLine R (Multiplicative (𝓞 (P.E s) ⧸ I)) n,
        G.IsSplitLevelLine P s β n S ∧
        ∀ x : 𝓞 (P.E s) ⧸ I, HEq (S.deck (Multiplicative.ofAdd x)) (translation (labels x).val) := by
  let σ := F.val.toRingHom
  let host := G.principal.model G.parallelogram
  let A₀ := specialFibre σ host p
  let κ := IsLocalRing.ResidueField (embValRing (p := p))
  let I := levelWildIdeal P s (p := p) β
  have ne : I ≠ ⊥ := Finset.prod_ne_zero_iff.mpr fun τ _ ↦ (placeOfEmb (ιₚ.comp (Φ τ))).ne_bot
  have : Finite (𝓞 (P.E s) ⧸ I) := Ideal.finiteQuotientOfFreeOfNeBot _ ne
  let : Fintype (𝓞 (P.E s) ⧸ I) := Fintype.ofFinite _
  have split : SplitsCompletely (P.E s) p := hp_lvl.elim (fun h ↦ h ▸ hspl₀) (fun h ↦ h ▸ hspl₁)
  let : ModuleObj (𝓞 (P.E s)) host.group := G.action
  let : ModuleObj (𝓞 (P.E s)) A₀ := New.instModuleObjObjOverSchemePullback (A := host.group) (residueBase σ p)
  refine fun labels injective ↦ ?_
  let z := (Submodule.subtype _).toAddMonoidHom.comp labels
  obtain ⟨Y, abY, ordY, f, r, full⟩ := G.integralIdealQuotients (starIdeal I) (starIdeal_ne_bot ne)
  obtain ⟨etv, linear, isog, et, _, ker, exhaust⟩ :=
    G.splitIdealQuotient_specialization P s powers.relativeDimension β split f r full
  let b := residueBase σ p
  let Q := (Over.pullback b).obj Y
  let q : A₀ ⟶ Q := (Over.pullback b).map f
  let : IsAbelianScheme Q := inferInstanceAs (IsAbelianScheme ((Over.pullback b).obj Y))
  let : IsAdditive q := linear.toIsAddMonHom
  let : IsIsogeny q := isog
  let : Etale q.left := et
  have inject : Function.Injective z := Subtype.val_injective.comp injective
  obtain ⟨killed, points⟩ := exhaust z inject fun x ↦ (labels x).property
  let n := p * (if p = p₀ then p₁ else p₀)
  have total : n = p₀ * p₁ := by
    rcases hp_lvl with rfl | rfl
    · simp [n]
    · simp [n, hne.symm, Nat.mul_comm]
  let βE := algebraMap (𝓞 P.F) (𝓞 (P.E s)) β
  have norm : βE * star βE = (n : 𝓞 (P.E s)) := by
    rw [show star βE = _ from algebraMap_star_F_E P s β, ← map_mul, hβ_norm, total, map_natCast]
  have pos : n ≠ 0 := total ▸ Nat.mul_ne_zero hp₀.ne_zero hp₁.ne_zero
  have nz : βE ≠ 0 := fun h ↦ (Nat.cast_ne_zero.mpr pos : (n : 𝓞 (P.E s)) ≠ 0) (by simpa [h] using norm.symm)
  obtain ⟨_, _, compact, dominant, commutes, pull, lift, survives⟩ := G.integralLevelIsogeny βE nz norm p
  have nonzero : Nontrivial (((placeLine σ host p n).pull (fibreToPlace σ host p)).H0 κ) :=
    ⟨⟨_, 0, survives⟩⟩
  have integralModel : G.IsSplitLevelQuotient P s β q :=
    ⟨inferInstanceAs (IsAbelianScheme Q), q, HEq.rfl, ker, Y, abY, ordY, f, r, full, etv, rfl, HEq.rfl⟩
  let S := descendedLevelLineOfEtaleQuotientPowers P s σ host G.parallelogram hp₀ hp₁ hne hp_lvl hspl₀ hspl₁
    hβ_norm hβ_cop Q q (G.projectiveWildPowers P s powers p) nonzero z inject killed
    (fun K _ _ b x hx ↦ points K b x hx)
  let B := placeModel σ host p
  let o : 𝟙_ (Over (Spec (.of (embValRing (p := p))))) ⟶ B := 0
  have dim : SmoothOfRelativeDimension (Fintype.card (P.Φ s)) B.hom :=
    (smoothOfRelativeDimension_isStableUnderBaseChange _).of_isPullback
      (IsPullback.of_hasPullback G.principal.group.hom (integralBase σ p)) powers.relativeDimension
  obtain ⟨V, u, affine, chart, origin⟩ := exists_isAffineOpen_isEtaleChart_zero dim
  obtain ⟨i, atLine⟩ := (placeLine σ host p n).exists_landsIn o.left
  let : CharP κ p := charP_placeResidue p
  let : ExpChar κ p := ExpChar.prime Fact.out
  have exp (a : Multiplicative (𝓞 (P.E s) ⧸ I)) : ∃ m : ℕ, a^(p^m) = 1 := by
    refine ⟨1, ?_⟩
    rw [pow_one]
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_one]
    obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective (Multiplicative.toAdd a)
    rw [← ht, ← map_nsmul, Ideal.Quotient.eq_zero_iff_mem, nsmul_eq_mul]
    exact Ideal.mul_mem_right t _ (mixedRow_level_factorization P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁
      hβ_norm hβ_cop).2.2.2.2.2.2.2.2.1
  have : QuasiCompact S.q.left := inferInstanceAs (QuasiCompact q.left)
  have : Flat S.q.left := inferInstanceAs (Flat q.left)
  have : Surjective S.q.left := inferInstanceAs (Surjective q.left)
  have fibres (B : Type) [CommRing B] [IsLocalRing B] (x y : Spec (.of B) ⟶ S.fiber.left)
      (same : x ≫ S.q.left = y ≫ S.q.left) : ∃! h, x ≫ (S.deck h).left = y :=
    CMGoodReduction.existsUnique_local_deck_translation q z inject killed points x y same
  let M₀ : LineBundle Q.left S.J := S.M
  have primitive : (fibrePower σ host p p).picClass = (M₀.pull q.left).picClass :=
    primitiveWildPullback P s σ host G.parallelogram hp₀ hp₁ hne hp_lvl hspl₀ hspl₁
      hβ_norm hβ_cop Q q (G.projectiveWildPowers P s powers p) nonzero z inject killed
      (fun K _ _ b x hx ↦ points K b x hx)
  let : IsAlgClosed κ := ((New.Variety.IsAbsIntegrallyClosed.of_isIntegrallyClosedIn ℂ).of_surjective
    (IsLocalRing.residue_surjective (R := embValRing (p := p)))).isAlgClosed
  have par₀ : (host.line.pull (fibreMap σ host p)).picClass.ParallelogramLaw (A := A₀) :=
    parallelogram_baseChange (residueBase σ p) host.line G.parallelogram
  have par : (M₀.pull q.left).picClass.ParallelogramLaw (A := A₀) := by
    rw [← primitive, fibrePower, LineBundle.picClass_pow]
    intro T x y
    have h := congrArg (p • ·) (par₀ x y)
    simpa only [Pic.atPoint, map_nsmul, nsmul_add, smul_comm p 2] using h
  obtain ⟨_, _, hi, val⟩ := (fibre_tests_of_nonzero_reduction G.principal.isSection
    G.parallelogram (by decide : 2 ≤ 2) (G.principal.reduced_ne_zero σ G.parallelogram p)).1
  obtain ⟨T, liftT⟩ := New.Variety.exists_isSectionLift (X := A₀) (N := M₀.pull q.left)
    (L := fibrePower σ host p p) (𝟙 A₀) (by rw [Over.id_left, Pic.pull_id]; exact primitive.symm)
  let v₀ := reducedPowerSection (σ := σ) (M := host) (p := p) (N := p) G.principal.isSection
  have hu : T v₀ ≠ 0 := fun h ↦ reducedPowerSection_ne_zero G.principal.isSection hi val
    (liftT.injective (h.trans (map_zero T).symm))
  have cover (B : Type) [CommRing B] [IsLocalRing B] (x y : Spec (.of B) ⟶ S.fiber.left)
      (h : x ≫ S.q.left = y ≫ S.q.left) := (fibres B x y h).exists
  have packet : S.HasAmpleQuotientPowers := by
    refine ⟨exists_section_ne_zero_of_wild_pullback M₀ q S.deck S.deck_one S.deck_mul
      S.overQuotient p exp cover (T v₀) hu,
      exists_linearSystem_power_of_wild_pullback M₀ q S.deck S.deck_one S.deck_mul
        S.overQuotient p exp cover S.constants par (T v₀) hu,
      exists_eventual_embeddings_of_wild_pullback M₀ q S.deck S.deck_one S.deck_mul
        S.overQuotient p exp cover S.constants par (T v₀) hu ?_⟩
    rw [← primitive]
    exact G.projectiveWildPowers P s powers p
  have cubic : S.HasCubicQuotientJets := by
    constructor
    · intro two σ' j y mono inside center
      let y₀ : Over.mk (specMap (algebraMap κ (IntegralSectionJets.JetRing σ' κ 1))) ⟶ Q := y
      have : Mono y₀.left := mono
      obtain ⟨g,dimY⟩ := New.IsAbelianScheme.exists_relativeDimension_numberRing Y
      have dimQ : SmoothOfRelativeDimension g Q.hom :=
        (smoothOfRelativeDimension_isStableUnderBaseChange g).of_isPullback (IsPullback.of_hasPullback Y.hom b) dimY
      have law := parallelogramLaw_of_wild_pullback M₀ q S.deck S.deck_one S.deck_mul S.overQuotient
        p exp cover S.constants par
      obtain ⟨v,hv⟩ := packet.1
      have centered : specMap (IntegralSectionJets.augment σ' κ 1) ≫ y₀.left = (0 : 𝟙_ _ ⟶ Q).left :=
        center.trans (congrArg Over.Hom.left (show (0 : 𝟙_ _ ⟶ A₀) ≫ q = 0 from AddMonObj.zero_comp q))
      exact cube_sectionOnJet_surjective_of_ample M₀ dimQ two law v hv packet.2.2 (packet.2.1 3 (by decide))
        j y₀ inside centered
    · intro σ' m hm i y inside
      obtain ⟨J, _, V, cls, lin⟩ := packet.2.1 m hm
      exact sectionOnZeroJet_surjective_of_generated (S.M.pow m) V cls lin i y inside
  exact ⟨S, ⟨rfl, rfl, HEq.rfl, HEq.rfl, et, integralModel,
    ⟨_, pull, HEq.rfl, lift, survives, _, HEq.rfl, compact, dominant, commutes⟩, fibres, S.equivariantSectionDescent p exp (fun B _ _ x y h ↦ (fibres B x y h).exists), packet, cubic, i, V, u ∘ Fintype.equivFin (P.Φ s), o, HEq.rfl, affine, chart.reindex _, origin, atLine, HEq.rfl, by
      let bc := GeometricSuppliers.fibreToPlace_isGroupBaseChange (O := 𝓞 (P.E s)) σ host p
      exact (congrArg (fun a ↦ a.left ≫ fibreToPlace σ host p) (map_zero bc.pullSection)).symm.trans
        (bc.pullSection_comp (0 : 𝟙_ _ ⟶ B))⟩, fun _ ↦ HEq.rfl⟩

/-- Use the given residue translations on the selected group. -/
theorem physicalIntegralModel_descendedLevelLine_of_wildPoints {β : 𝓞 P.F} {p₀ p₁ : ℕ}
    (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (hne : p₀ ≠ p₁) (hp_lvl : p = p₀ ∨ p = p₁)
    (hspl₀ : SplitsCompletely (P.E s) p₀) (hspl₁ : SplitsCompletely (P.E s) p₁)
    (hβ_norm : β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F))
    (hβ_cop : Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤) :
    let M := physicalIntegralModel P s
    let σ := M.F.val.toRingHom
    let host := M.stage.principal.model M.stage.parallelogram
    let R := embValRing (p := p)
    let κ := IsLocalRing.ResidueField R
    let I := levelWildIdeal P s (p := p) β
    let A₀ := specialFibre σ host p
    let n := if p = p₀ then p₁ else p₀
    letI : ModuleObj (𝓞 (P.E s)) host.group := M.stage.action
    letI : ModuleObj (𝓞 (P.E s)) A₀ := New.instModuleObjObjOverSchemePullback (A := host.group) (residueBase σ p)
    let V₀ := Submodule.torsionBySet (𝓞 (P.E s)) (𝟙_ (Over (Spec (.of κ))) ⟶ A₀) (starIdeal I)
    ∀ labels : (𝓞 (P.E s) ⧸ I) →+ V₀, Function.Injective labels →
      ∃ S : DescendedLevelLine R (Multiplicative (𝓞 (P.E s) ⧸ I)) n,
        IsPhysicalSplitLevelLine P s β n S ∧
        ∀ x : 𝓞 (P.E s) ⧸ I, HEq (S.deck (Multiplicative.ofAdd x)) (translation (labels x).val) :=
  (physicalIntegralModel P s).stage.toMarkedPrincipalCMStage.descendedLevelLine_of_wildPoints P s
    (physicalIntegralModel_markedThetaPowers P s) hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop

/-- The conjugate wild ideal quotient, its integral labels and its signed
line descend on the selected physical group at every split level place. -/
theorem physicalIntegralModel_descendedLevelLine_at_split_place {β : 𝓞 P.F} {p₀ p₁ : ℕ}
    (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (hne : p₀ ≠ p₁) (hp_lvl : p = p₀ ∨ p = p₁)
    (hspl₀ : SplitsCompletely (P.E s) p₀) (hspl₁ : SplitsCompletely (P.E s) p₁)
    (hβ_norm : β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F))
    (hβ_cop : Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤) :
    let M := physicalIntegralModel P s
    let σ := M.F.val.toRingHom
    let host := M.stage.principal.model M.stage.parallelogram
    let R := embValRing (p := p)
    let κ := IsLocalRing.ResidueField R
    let I := levelWildIdeal P s (p := p) β
    let A₀ := specialFibre σ host p
    let n := if p = p₀ then p₁ else p₀
    letI : ModuleObj (𝓞 (P.E s)) host.group := M.stage.action
    letI : ModuleObj (𝓞 (P.E s)) A₀ := New.instModuleObjObjOverSchemePullback (A := host.group) (residueBase σ p)
    ∃ S : DescendedLevelLine R (Multiplicative (𝓞 (P.E s) ⧸ I)) n,
      S.A = placeModel σ host p ∧ S.fiber = A₀ ∧ HEq S.inclusion (fibreToPlace σ host p) ∧
      HEq S.L (placeLine σ host p (p*n)) ∧ Etale S.q.left ∧
      (∃ (_ : IsAbelianScheme S.Q) (q : A₀ ⟶ S.Q), HEq S.q q ∧
        ∀ {T : Over (Spec (.of κ))} (x : T ⟶ A₀), x ≫ q = 0 ↔
          x ∈ Submodule.torsionBySet (𝓞 (P.E s)) _ (starIdeal I)) ∧
      ∃ (i : S.I) (V : S.A.left.Opens) (z : P.Φ s → Γ(S.A.left,V)) (o : 𝟙_ (Over (Spec (.of R))) ⟶ S.A),
        HEq o (0 : 𝟙_ _ ⟶ placeModel σ host p) ∧ IsAffineOpen V ∧ IsEtaleChart S.A.hom V z ∧
        LandsIn o.left V ∧ LandsIn o.left (S.L.opens i) := by
  let M := physicalIntegralModel P s
  let G := M.stage
  let σ := M.F.val.toRingHom
  let host := G.principal.model G.parallelogram
  let A₀ := specialFibre σ host p
  let κ := IsLocalRing.ResidueField (embValRing (p := p))
  let I := levelWildIdeal P s (p := p) β
  have ne : I ≠ ⊥ := Finset.prod_ne_zero_iff.mpr fun τ _ ↦ (placeOfEmb (ιₚ.comp (Φ τ))).ne_bot
  have split : SplitsCompletely (P.E s) p := hp_lvl.elim (fun h ↦ h ▸ hspl₀) (fun h ↦ h ▸ hspl₁)
  let : ModuleObj (𝓞 (P.E s)) host.group := G.action
  let : ModuleObj (𝓞 (P.E s)) A₀ := New.instModuleObjObjOverSchemePullback (A := host.group) (residueBase σ p)
  obtain ⟨e⟩ := G.toMarkedPrincipalCMStage.integralIdealTorsionEquiv p (starIdeal I) (starIdeal_ne_bot ne)
  let conj : (𝓞 (P.E s) ⧸ I) ≃+* (𝓞 (P.E s) ⧸ starIdeal I) :=
    Ideal.quotientEquiv I (starIdeal I) (starRingAut (R := 𝓞 (P.E s))) rfl
  obtain ⟨red, _, _⟩ := physicalIntegralModel_wildIdealSpecialization P s β split
  let labels := red.toAddMonoidHom.comp (e.symm.toAddMonoidHom.comp conj.toAddMonoidHom)
  obtain ⟨S, phys, _⟩ := physicalIntegralModel_descendedLevelLine_of_wildPoints P s hp₀ hp₁ hne hp_lvl
    hspl₀ hspl₁ hβ_norm hβ_cop labels (red.injective.comp (e.symm.injective.comp conj.injective))
  obtain ⟨hA, h₀, incl, line, et, ⟨ab, q, hq, test, _⟩, _, _, _, _, _, chart⟩ := phys
  obtain ⟨i,V,z,o,h0,aff,etale,atV,atL,_⟩ := chart
  exact ⟨S, hA, h₀, incl, line, et, ⟨ab, q, hq, test⟩, i,V,z,o,h0,aff,etale,atV,atL⟩

open ERH.CMReciprocity in
/-- Each wild CRT coordinate acts on the physical level line by translation by
the specialization of its prescribed adelic division point. -/
def MarkedPrincipalCMStage.HasSplitLevelLineWithCRT {F : IntermediateField ℚ ℂ} [NumberField F]
    (G : MarkedPrincipalCMStage P s F) {β : 𝓞 P.F} {p₀ p₁ : ℕ}
    (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (hne : p₀ ≠ p₁) (hp_lvl : p = p₀ ∨ p = p₁)
    (hspl₀ : SplitsCompletely (P.E s) p₀) (hspl₁ : SplitsCompletely (P.E s) p₁)
    (hβ_norm : β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F))
    (hβ_cop : Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤)
    (𝔪 : Modulus (P.E s))
    (h𝔪 : 𝔪.ideal = Ideal.span ({algebraMap (𝓞 P.F) (𝓞 (P.E s)) β} : Set (𝓞 (P.E s)))) : Prop :=
    let σ := F.val.toRingHom
    let host := G.principal.model G.parallelogram
    let R := embValRing (p := p)
    let κ := IsLocalRing.ResidueField R
    let I := levelWildIdeal P s (p := p) β
    let A₀ := specialFibre σ host p
    let n := if p = p₀ then p₁ else p₀
    letI : ModuleObj (𝓞 (P.E s)) host.group := G.action
    letI : ModuleObj (𝓞 (P.E s)) A₀ := New.instModuleObjObjOverSchemePullback (A := host.group) (residueBase σ p)
    let A := placeModel σ host p
    letI : ModuleObj (𝓞 (P.E s)) A := New.instModuleObjObjOverSchemePullback (A := host.group) (integralBase σ p)
    let c := algebraMap (𝓞 P.F) (𝓞 (P.E s)) β
    let crt := levelResidueCRT P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪
    let U := Submodule.torsionBySet (𝓞 (P.E s)) (𝟙_ (Over (Spec (.of R))) ⟶ A) (starIdeal I)
    let V := Submodule.torsionBySet (𝓞 (P.E s)) (𝟙_ (Over (Spec (.of κ))) ⟶ A₀) (starIdeal I)
    ∃ (S : DescendedLevelLine R (Multiplicative (𝓞 (P.E s) ⧸ I)) n)
      (u : (𝓞 (P.E s) ⧸ I) →+ U) (v : (𝓞 (P.E s) ⧸ I) →+ V),
      G.IsSplitLevelLine P s β n S ∧
      (∀ x : 𝓞 (P.E s) ⧸ I, HEq (S.deck (Multiplicative.ofAdd x)) (translation (v x).val)) ∧
      Function.Bijective u ∧ Function.Bijective v ∧
      (∀ a x, u (Ideal.Quotient.mk I a * x) = star a • u x) ∧
      (∀ a x, v (Ideal.Quotient.mk I a * x) = star a • v x) ∧
      (∀ a x, crt (Ideal.Quotient.mk 𝔪.ideal a) = ((x,0),0) → ∀ t : U, t = u x ↔
        ValuativeArc.genericPt (O := R) ≫ t.val.left ≫ CategoryTheory.Limits.pullback.fst host.group.hom (integralBase σ p) =
          (markedTorsionPoint (M := host) G.uniformisation G.lattice (star a • divisionGenerator (star c))).left) ∧
      (∀ x (t : U), t = u x ↔ specMap (IsLocalRing.residue R) ≫ t.val.left =
        (v x).val.left ≫ fibreToPlace σ host p) ∧
      G.HasIntegralKernelCoordinates P s (starIdeal I) (fun x ↦ (u x).val)

/-- The actual marked powers supply the chart, line and prescribed deck translations. -/
theorem MarkedPrincipalCMStage.descendedLevelLine_with_crtMarking {F : IntermediateField ℚ ℂ} [NumberField F]
    (G : MarkedPrincipalCMStage P s F)
    (powers : HasMarkedThetaPowers (E := P.E s) G.principal G.uniformisation) {β : 𝓞 P.F} {p₀ p₁ : ℕ}
    (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (hne : p₀ ≠ p₁) (hp_lvl : p = p₀ ∨ p = p₁)
    (hspl₀ : SplitsCompletely (P.E s) p₀) (hspl₁ : SplitsCompletely (P.E s) p₁)
    (hβ_norm : β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F))
    (hβ_cop : Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤)
    (𝔪 : Modulus (P.E s))
    (h𝔪 : 𝔪.ideal = Ideal.span ({algebraMap (𝓞 P.F) (𝓞 (P.E s)) β} : Set (𝓞 (P.E s)))) :
    G.HasSplitLevelLineWithCRT P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪 := by
  obtain ⟨u, v, hu, hv, su, sv, generic, residue, coords⟩ :=
    G.crtWildSpecialization P s powers.relativeDimension
      hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪
  obtain ⟨S, phys, deck⟩ := G.descendedLevelLine_of_wildPoints P s powers
    hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop v hv.injective
  exact ⟨S, u, v, phys, deck, hu, hv, su, sv, generic, residue, coords⟩

open ERH.CMReciprocity in
/-- Instantiate the marked construction at the receiver’s chosen physical fibre. -/
theorem physicalIntegralModel_descendedLevelLine_with_crtMarking {β : 𝓞 P.F} {p₀ p₁ : ℕ}
    (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (hne : p₀ ≠ p₁) (hp_lvl : p = p₀ ∨ p = p₁)
    (hspl₀ : SplitsCompletely (P.E s) p₀) (hspl₁ : SplitsCompletely (P.E s) p₁)
    (hβ_norm : β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F))
    (hβ_cop : Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤)
    (𝔪 : Modulus (P.E s))
    (h𝔪 : 𝔪.ideal = Ideal.span ({algebraMap (𝓞 P.F) (𝓞 (P.E s)) β} : Set (𝓞 (P.E s)))) :
    let M := physicalIntegralModel P s
    let σ := M.F.val.toRingHom
    let host := M.stage.principal.model M.stage.parallelogram
    let R := embValRing (p := p)
    let κ := IsLocalRing.ResidueField R
    let I := levelWildIdeal P s (p := p) β
    let A₀ := specialFibre σ host p
    let n := if p = p₀ then p₁ else p₀
    letI : ModuleObj (𝓞 (P.E s)) host.group := M.stage.action
    letI : ModuleObj (𝓞 (P.E s)) A₀ := New.instModuleObjObjOverSchemePullback (A := host.group) (residueBase σ p)
    let A := placeModel σ host p
    letI : ModuleObj (𝓞 (P.E s)) A := New.instModuleObjObjOverSchemePullback (A := host.group) (integralBase σ p)
    let c := algebraMap (𝓞 P.F) (𝓞 (P.E s)) β
    let crt := levelResidueCRT P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪
    let U := Submodule.torsionBySet (𝓞 (P.E s)) (𝟙_ (Over (Spec (.of R))) ⟶ A) (starIdeal I)
    let V := Submodule.torsionBySet (𝓞 (P.E s)) (𝟙_ (Over (Spec (.of κ))) ⟶ A₀) (starIdeal I)
    ∃ (S : DescendedLevelLine R (Multiplicative (𝓞 (P.E s) ⧸ I)) n)
      (u : (𝓞 (P.E s) ⧸ I) →+ U) (v : (𝓞 (P.E s) ⧸ I) →+ V),
      IsPhysicalSplitLevelLine P s β n S ∧
      (∀ x : 𝓞 (P.E s) ⧸ I, HEq (S.deck (Multiplicative.ofAdd x)) (translation (v x).val)) ∧
      Function.Bijective u ∧ Function.Bijective v ∧
      (∀ a x, u (Ideal.Quotient.mk I a * x) = star a • u x) ∧
      (∀ a x, v (Ideal.Quotient.mk I a * x) = star a • v x) ∧
      (∀ a x, crt (Ideal.Quotient.mk 𝔪.ideal a) = ((x,0),0) → ∀ t : U, t = u x ↔
        ValuativeArc.genericPt (O := R) ≫ t.val.left ≫ CategoryTheory.Limits.pullback.fst host.group.hom (integralBase σ p) =
          (markedTorsionPoint (M := host) M.stage.uniformisation M.stage.lattice (star a • divisionGenerator (star c))).left) ∧
      (∀ x (t : U), t = u x ↔ specMap (IsLocalRing.residue R) ≫ t.val.left =
        (v x).val.left ≫ fibreToPlace σ host p) ∧
      M.stage.toMarkedPrincipalCMStage.HasIntegralKernelCoordinates P s (starIdeal I) (fun x ↦ (u x).val) :=
  (physicalIntegralModel P s).stage.toMarkedPrincipalCMStage.descendedLevelLine_with_crtMarking P s
    (physicalIntegralModel_markedThetaPowers P s) hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪

/-- Every stage above the production coefficient field has the physical complex marking and
the signed split level line with its prescribed CRT translations, at every admissible place. -/
theorem exists_markedPrincipalCMStage_with_splitLevelLines (P : Parameters k) (s : ℕ)
    (coeff : IntermediateField ℚ ℂ) [NumberField coeff] :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F), coeff ≤ F ∧
      ∀ (M : IntermediateField ℚ ℂ) [NumberField M], F ≤ M →
        ∃ (G : MarkedPrincipalCMStage P s M)
          (j : P.cmVariety s ≅ (Over.pullback (complexBase M.val.toRingHom)).obj G.principal.group),
          (letI := G.action; IsLinear (R := 𝓞 (P.E s)) j.hom) ∧
          (∀ z : InfinitePlace (P.E s) × Unit → ℂ,
            (P.cmVarietyUniformisation s).expMap z ≫ j.hom = G.uniformisation.expMap z) ∧
          G.HasIntegralIdealQuotients ∧
          (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (β : 𝓞 P.F), SplitsCompletely (P.E s) p →
            G.HasIntegralEtaleWildQuotient P s (p := p) β) ∧
          (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p]
            (β : 𝓞 P.F) (p₀ p₁ : ℕ)
            (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (hne : p₀ ≠ p₁) (hp_lvl : p = p₀ ∨ p = p₁)
            (hspl₀ : SplitsCompletely (P.E s) p₀) (hspl₁ : SplitsCompletely (P.E s) p₁)
            (hβ_norm : β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F))
            (hβ_cop : Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤)
            (𝔪 : Modulus (P.E s))
            (h𝔪 : 𝔪.ideal = Ideal.span ({algebraMap (𝓞 P.F) (𝓞 (P.E s)) β} : Set (𝓞 (P.E s)))),
            G.HasSplitLevelLineWithCRT P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪) ∧
          HasMarkedThetaPowers (E := P.E s) G.principal G.uniformisation ∧
          Pic.CubeLaw (A := (Over.pullback (complexBase M.val.toRingHom)).obj G.principal.group)
            (G.principal.line.picClass.pull
              ((Over.mapPullbackAdj (complexBase M.val.toRingHom)).counit.app G.principal.group).left) := by
  obtain ⟨F, hF, above, stages⟩ := exists_markedPrincipalCMStage_with_idealQuotients P s coeff
  refine ⟨F, hF, above, fun M _ h ↦ ?_⟩
  obtain ⟨G, j, lin, exp, quotients, powers, cube⟩ := stages M h
  exact ⟨G, j, lin, exp, quotients, fun p _ _ β split ↦
    G.integralEtaleWildQuotient P s powers.relativeDimension β split,
    fun p _ _ β p₀ p₁ hp₀ hp₁ hne hp hs₀ hs₁ hn hc 𝔪 h𝔪 ↦ G.descendedLevelLine_with_crtMarking P s powers hp₀ hp₁ hne hp hs₀ hs₁ hn hc 𝔪 h𝔪, powers, cube⟩

/-- The owner's integral stage above prescribed coefficients carries the signed
level line, its scalar pullback, and the CRT markings on its own kernel. -/
theorem physicalIntegralModelAbove_descendedLevelLine
    (coeff : IntermediateField ℚ ℂ) [NumberField coeff]
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {β : 𝓞 P.F} {p₀ p₁ : ℕ}
    (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (hne : p₀ ≠ p₁) (hp_lvl : p = p₀ ∨ p = p₁)
    (hspl₀ : SplitsCompletely (P.E s) p₀) (hspl₁ : SplitsCompletely (P.E s) p₁)
    (hβ_norm : β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F))
    (hβ_cop : Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤)
    (𝔪 : Modulus (P.E s))
    (h𝔪 : 𝔪.ideal = Ideal.span ({algebraMap (𝓞 P.F) (𝓞 (P.E s)) β} : Set (𝓞 (P.E s)))) :
    let G := (physicalIntegralModelAbove P s coeff).val.stage.toMarkedPrincipalCMStage
    G.HasSplitLevelLineWithCRT P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪 := by
  let G := (physicalIntegralModelAbove P s coeff).val.stage.toMarkedPrincipalCMStage
  exact G.descendedLevelLine_with_crtMarking P s (G.hasMarkedThetaPowers P s)
    hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪

/-- Every positive power on this signed stage has the principal dimension
bound on its own geometric fibre, also when the chosen degree is wild. -/
theorem IntegralCMStage.principalPowerDimension {F : IntermediateField ℚ ℂ} [NumberField F]
    (G : IntegralCMStage P s F) (p N : ℕ) [Fact p.Prime] [PadicPlace p] [NeZero N] :
    PrincipalPowerDimension F.val.toRingHom (G.principal.model G.parallelogram) (P.E s) p N := by
  let σ := F.val.toRingHom
  let b := integralBase σ p
  let A := (Over.pullback b).obj G.principal.group
  let L := G.principal.line.pull (CategoryTheory.Limits.pullback.fst G.principal.group.hom b)
  let host := G.principal.model G.parallelogram
  let H := G.toMarkedPrincipalCMStage
  have powers := H.hasMarkedThetaPowers P s
  obtain ⟨q,pos,tame,J,_,V,emb,cls⟩ := H.projectiveAtPlace (H.hasProjectiveGenericFibre_of_markedPowers powers) σ p
  have dim : SmoothOfRelativeDimension (Fintype.card (P.Φ s)) A.hom :=
    (smoothOfRelativeDimension_isStableUnderBaseChange _).of_isPullback
      (IsPullback.of_hasPullback G.principal.group.hom b) powers.relativeDimension
  have unit : IsUnit (q : embValRing (p := p)) := by
    rw [← IsLocalRing.notMem_maximalIdeal, Valuation.mem_maximalIdeal_iff]
    change ¬ ‖ιₚ (q : ℂ)‖ < 1
    rw [map_natCast,tame.norm_natCast_eq_one ℂ_[p]]
    exact lt_irrefl _
  apply G.chart.principalPowerDimension_of_lifting
    (Variety.isGroupBaseChange_counit (O := ℤ) (A := G.principal.group) (complexBase σ)) G.uniformisation rfl
  unfold specializePower
  apply ThetaPushforward.surjective_pullSections_of_reduceLine _ (fibreToPlace_isPullback σ host p)
  exact ThetaPushforward.surjective_reduceLine_of_tame_embedding A dim L
    (parallelogram_baseChange b G.principal.line G.parallelogram) emb pos unit cls (NeZero.pos N)

open New.Variety in
/-- For the descended level line on the signed coefficient compositum,
the full residue section space is finite and bounded by the size of the
actual CRT weight index, including both wild factors. -/
theorem physicalIntegralModelAbove_splitLevelLine_crtDimension
    (coeff : IntermediateField ℚ ℂ) [NumberField coeff] {β : 𝓞 P.F} {p₀ p₁ : ℕ}
    (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (hne : p₀ ≠ p₁) (hp_lvl : p = p₀ ∨ p = p₁)
    (hspl₀ : SplitsCompletely (P.E s) p₀) (hspl₁ : SplitsCompletely (P.E s) p₁)
    (hβ_norm : β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F))
    (hβ_cop : Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤)
    (𝔪 : Modulus (P.E s))
    (h𝔪 : 𝔪.ideal = Ideal.span ({algebraMap (𝓞 P.F) (𝓞 (P.E s)) β} : Set (𝓞 (P.E s)))) :
    let G := (physicalIntegralModelAbove P s coeff).val.stage
    let R := embValRing (p := p)
    let κ := IsLocalRing.ResidueField R
    let n := if p = p₀ then p₁ else p₀
    let W := Multiplicative (𝓞 (P.E s) ⧸ levelWildIdeal P s (p := p) β)
    let T := Multiplicative (𝓞 (P.E s) ⧸ levelTameIdeal P s β n)
    let B := Multiplicative (𝓞 (P.E s) ⧸ levelDualWildIdeal P s (p := p) β)
    ∀ S : DescendedLevelLine R W n, G.toMarkedPrincipalCMStage.IsSplitLevelLine P s β n S →
      Module.Finite κ ((S.L.pull S.inclusion).H0 κ) ∧
      Module.finrank κ ((S.L.pull S.inclusion).H0 κ) ≤ Nat.card ((W × T) × B) := by
  intro G R κ n W T B S geom
  let K := (physicalIntegralModelAbove P s coeff).val.F
  let σ := K.val.toRingHom
  let D := G.principal
  let host := D.model G.parallelogram
  let c := algebraMap (𝓞 P.F) (𝓞 (P.E s)) β
  let N := p*n
  let : ModuleObj (𝓞 (P.E s)) D.group := G.action
  have total : N = p₀*p₁ := by
    rcases hp_lvl with rfl | rfl
    · simp [N,n]
    · simp [N,n,hne.symm,Nat.mul_comm]
  have norm : c * star c = (N : 𝓞 (P.E s)) := by
    rw [show star c = _ from algebraMap_star_F_E P s β, ← map_mul,hβ_norm,total,map_natCast]
  let : NeZero N := ⟨total ▸ Nat.mul_ne_zero hp₀.ne_zero hp₁.ne_zero⟩
  have cnz : c ≠ 0 := fun h ↦ (Nat.cast_ne_zero.mpr (NeZero.ne N) : (N : 𝓞 (P.E s)) ≠ 0) (by simpa [h] using norm.symm)
  let crt := levelResidueCRT P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪
  have count : N ^ Fintype.card (InfinitePlace (P.E s) × Unit) = Nat.card ((W × T) × B) := calc
    _ = Fintype.card 𝔪.ResidueRing := by simpa using (card_levelResidue 𝔪 h𝔪 norm).symm
    _ = Nat.card 𝔪.ResidueRing := Nat.card_eq_fintype_card.symm
    _ = _ := Nat.card_congr crt.toEquiv
  have pd := G.principalPowerDimension P s p N
  obtain ⟨g,F,hg,lift,_⟩ := geom.2.2.2.2.2.2.1
  have transfer {A : Over (Spec (.of R))} {A₀ : Over (Spec (.of κ))} {J : Type}
      (L : LineBundle A.left J) (j : A₀.left ⟶ A.left) (f : A.left ⟶ D.group.left)
      (pull : D.line.H0 (𝓞 K) → L.H0 R)
      (ha : A = placeModel σ host p) (ha₀ : A₀ = specialFibre σ host p)
      (hj : HEq j (fibreToPlace σ host p))
      (hf : HEq f (CategoryTheory.Limits.pullback.fst D.group.hom (integralBase σ p) ≫ (c • 𝟙 D.group).left))
      (lifted : IsSectionLift L D.line f pull) :
      Module.Finite κ ((L.pull j).H0 κ) ∧ Module.finrank κ ((L.pull j).H0 κ) ≤ Nat.card ((W × T) × B) := by
    subst A A₀
    rw [eq_of_heq hj]
    rw [eq_of_heq hf] at lifted
    obtain ⟨_,_,_,_,_,u,uLift,_⟩ := G.toMarkedPrincipalCMStage.integralLevelIsogeny c cnz norm p
    have cls := lifted.picClass_eq.trans uLift.picClass_eq.symm
    have fibre : (L.pull (fibreToPlace σ host p)).picClass = (fibrePower σ host p N).picClass := by
      rw [← placeLine_specialFibre]
      exact congrArg (Pic.pull (fibreToPlace σ host p)) cls
    obtain ⟨u⟩ := ERH.GeometricSuppliers.exists_linearEquiv_H0_of_isIsomorphic (A := specialFibre σ host p)
      (LineBundle.picClass_eq_iff.mp fibre)
    have := pd.1
    exact ⟨Module.Finite.equiv u.symm, u.finrank_eq.le.trans (pd.2.trans_eq count)⟩
  exact transfer S.L S.inclusion g F geom.1 geom.2.1 geom.2.2.1 hg lift

end ERH.VacuumDescent.CubicalFibreModel
