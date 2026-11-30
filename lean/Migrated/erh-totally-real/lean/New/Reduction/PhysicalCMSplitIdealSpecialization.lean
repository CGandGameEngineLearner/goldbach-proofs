import New.Derivatives.Vacuum.GlobalCMModelToTheta
import New.Derivatives.Vacuum.SplitIdealSpecialization
import New.Reduction.PhysicalCMSplitIdealQuotient

/-! # Integral lifting of the split wild level kernel on the selected physical model -/

noncomputable section
open CategoryTheory AlgebraicGeometry New NumberField
open New.GeneralLevelSurj New.LevelPrimeJetImage
open scoped MonoidalCategory

namespace ERH.VacuumDescent.CubicalFibreModel
variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] (P : Parameters k) (s : ℕ)
variable {p : ℕ} [Fact p.Prime] [PadicPlace p]

/-- The actual conjugate wild ideal kernel is identified by specialization on
sections over the integral valuation ring and its residue field. -/
theorem physicalIntegralModel_wildIdealSpecialization (β : 𝓞 P.F) (split : SplitsCompletely (P.E s) p) :
    let M := physicalIntegralModel P s
    let σ := M.F.val.toRingHom
    let host := M.stage.principal.model M.stage.parallelogram
    let A := placeModel σ host p
    let A₀ := specialFibre σ host p
    let R := embValRing (p := p)
    let κ := IsLocalRing.ResidueField R
    letI : ModuleObj (𝓞 (P.E s)) host.group := M.stage.action
    letI : ModuleObj (𝓞 (P.E s)) A := New.instModuleObjObjOverSchemePullback (A := host.group) (integralBase σ p)
    letI : ModuleObj (𝓞 (P.E s)) A₀ := New.instModuleObjObjOverSchemePullback (A := host.group) (residueBase σ p)
    let J := starIdeal (levelWildIdeal P s (p := p) β)
    let U := Submodule.torsionBySet (𝓞 (P.E s)) (𝟙_ (Over (Spec (.of R))) ⟶ A) J
    let V := Submodule.torsionBySet (𝓞 (P.E s)) (𝟙_ (Over (Spec (.of κ))) ⟶ A₀) J
    ∃ e : U ≃ₗ[𝓞 (P.E s)] V,
      (∀ x : U, specMap (IsLocalRing.residue R) ≫ x.val.left = (e x).val.left ≫ fibreToPlace σ host p) ∧
      ∀ y : V, ∃! x : U, specMap (IsLocalRing.residue R) ≫ x.val.left = y.val.left ≫ fibreToPlace σ host p :=
  let M := physicalIntegralModel P s
  M.stage.toMarkedPrincipalCMStage.wildIdealSpecialization P s M.dimension β split

/-- Reduce the integral ideal-kernel labels through the physical isogeny and
apply the level-line construction on the actual marked residue fibre. -/
theorem physicalIntegralModel_descendedLevelLine_of_integralLabels {β : 𝓞 P.F} {p₀ p₁ : ℕ}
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
    let I := levelWildIdeal P s (p := p) β
    let κ := IsLocalRing.ResidueField (embValRing (p := p))
    let R := embValRing (p := p)
    let A := placeModel σ host p
    letI : ModuleObj (𝓞 (P.E s)) A := New.instModuleObjObjOverSchemePullback (A := host.group) (integralBase σ p)
    let U := Submodule.torsionBySet (𝓞 (P.E s)) (𝟙_ (Over (Spec (.of R))) ⟶ A) (starIdeal I)
    ∀ {J : Type} [Finite J] (V : LineBundle A₀.left J), V.IsProjEmbedding A₀.hom →
      V.picClass = ((host.line.pull (fibreMap σ host p)).pow p).picClass →
      Nontrivial (((placeLine σ host p (p * (if p = p₀ then p₁ else p₀))).pull (fibreToPlace σ host p)).H0 κ) →
      ∀ z : Additive (Multiplicative (𝓞 (P.E s) ⧸ I)) →+ U, Function.Injective z →
        Nonempty (DescendedLevelLine (embValRing (p := p)) (Multiplicative (𝓞 (P.E s) ⧸ I))
          (if p = p₀ then p₁ else p₀)) := by
  let M := physicalIntegralModel P s
  have split : SplitsCompletely (P.E s) p := hp_lvl.elim (fun h ↦ h ▸ hspl₀) (fun h ↦ h ▸ hspl₁)
  obtain ⟨e, _, _⟩ := physicalIntegralModel_wildIdealSpecialization P s β split
  dsimp only
  intro J _ V project power nonzero z inj
  let z₀ := e.toAddMonoidHom.comp z
  exact physicalIntegralModel_descendedLevelLine_of_labels P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop
    V project power nonzero ((Submodule.subtype _).toAddMonoidHom.comp z₀)
    (Subtype.val_injective.comp (e.injective.comp inj)) (fun d ↦ (z₀ d).property)

open CategoryTheory.Limits CategoryTheory.CartesianMonoidalCategory New.Space New.Variety in
/-- All global and completed ideal quotients and every split-place étale wild quotient
are realized on the group carrying the production complex marking and theta powers. -/
theorem exists_markedPrincipalCMStage_with_splitQuotients (P : Parameters k) (s : ℕ)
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
            G.HasSplitCRTMarking P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪) ∧
          HasMarkedThetaPowers (E := P.E s) G.principal G.uniformisation ∧
          Pic.CubeLaw (A := (Over.pullback (complexBase M.val.toRingHom)).obj G.principal.group)
            (G.principal.line.picClass.pull
              ((Over.mapPullbackAdj (complexBase M.val.toRingHom)).counit.app G.principal.group).left) := by
  obtain ⟨F, hF, above, stages⟩ := exists_markedPrincipalCMStage_with_idealQuotients P s coeff
  refine ⟨F, hF, above, fun M _ h ↦ ?_⟩
  obtain ⟨G, j, lin, exp, quotients, powers, cube⟩ := stages M h
  exact ⟨G, j, lin, exp, quotients, fun p _ _ β split ↦
    G.integralEtaleWildQuotient P s powers.relativeDimension β split,
    fun p _ _ β p₀ p₁ hp₀ hp₁ hne hp hs₀ hs₁ hn hc 𝔪 h𝔪 ↦ G.crtWildSpecialization P s
      powers.relativeDimension hp₀ hp₁ hne hp hs₀ hs₁ hn hc 𝔪 h𝔪, powers, cube⟩

end ERH.VacuumDescent.CubicalFibreModel
