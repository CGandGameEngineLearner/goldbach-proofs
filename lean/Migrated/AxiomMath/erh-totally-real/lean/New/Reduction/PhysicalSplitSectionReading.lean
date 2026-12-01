import New.Reduction.PhysicalPeriodTranslations
import New.Derivatives.Vacuum.WildCRTSpecialization
import New.Reduction.PhysicalSignedWeilWildRows
import New.Derivatives.Vacuum.GlobalCMModelToTheta
import New.Derivatives.Vacuum.SignedPlaceIdealQuotient
import New.Derivatives.Sharpness.PrincipalPlaceSectionTower
import New.Derivatives.Vacuum.WeilDivisionCalibration

/-! # Signed section reading on the selected CRT quotient -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry New New.Variety NumberField
open New.LevelPrimeJetImage New.GeneralLevelSurj ERH.GeometricSuppliers New.Space
open scoped MonoidalCategory Classical

namespace ERH.VacuumDescent.CubicalFibreModel

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] (P : Parameters k) (s : ℕ)

/-- The analytic frame of a given integral reading, along the prescribed
uniformisation of the place model. The equality transports the line and its
sections without choosing a group law on its underlying scheme. -/
def IntegralCMStage.ReadsInLevelFrame {K : IntermediateField ℚ ℂ} [NumberField K]
    (G : IntegralCMStage P s K) {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (𝔪 : Modulus (P.E s)) (β : 𝓞 (P.E s)) {A : Over (Spec (.of (embValRing (p := p))))}
    (same : A = placeModel K.val.toRingHom (G.principal.model G.parallelogram) p)
    {J : Type} (L : LineBundle A.left J)
    (generic : L.H0 (embValRing (p := p)) →ₛₗ[algebraMap (embValRing (p := p)) ℂ] levelIndicatorSpan 𝔪) : Prop := by
  subst A
  let U := placeModelUniformisation K.val.toRingHom (G.principal.model G.parallelogram) p G.uniformisation
  exact ∃ frame : AnalyticPowerFrame L (atGeneric U.expMap) 1,
    ∀ v z i, LandsIn (atGeneric U.expMap z) (L.opens i) →
      levelEntire 𝔪 β (P.vacuumScale s) (generic v) z = frame.value z i * v.val i _ (atGeneric U.expMap z)

open Filter Topology in
/-- Two level readings in analytic frames on the prescribed place model agree
on all integral sections once they agree nontrivially on a single section. -/
theorem IntegralCMStage.ReadsInLevelFrame.eq_of_section {K : IntermediateField ℚ ℂ} [NumberField K]
    (G : IntegralCMStage P s K) {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (𝔪 : Modulus (P.E s)) {β : 𝓞 (P.E s)} (h𝔪 : 𝔪.ideal = Ideal.span {β}) (hb : β ≠ 0)
    {N : ℕ} (hn : β * star β = (N : 𝓞 (P.E s)))
    {A : Over (Spec (.of (embValRing (p := p))))}
    (same : A = placeModel K.val.toRingHom (G.principal.model G.parallelogram) p)
    {J : Type} (L : LineBundle A.left J)
    {r t : L.H0 (embValRing (p := p)) →ₛₗ[algebraMap (embValRing (p := p)) ℂ] levelIndicatorSpan 𝔪}
    (hr : G.ReadsInLevelFrame P s 𝔪 β same L r) (ht : G.ReadsInLevelFrame P s 𝔪 β same L t)
    (v₀ : L.H0 (embValRing (p := p))) (agree : r v₀ = t v₀) (nz : r v₀ ≠ 0) : r = t := by
  subst A
  obtain ⟨F, read⟩ := hr
  obtain ⟨H, read'⟩ := ht
  let E := levelEntire 𝔪 β (P.vacuumScale s)
  have inj : Function.Injective E := levelEntire_injective 𝔪 hb (P.vacuumScale_ne_zero s)
  have holo (v : levelIndicatorSpan 𝔪) : Differentiable ℂ (E v) :=
    (levelEntire_range_le 𝔪 h𝔪 hn (P.vacuumScale s) ⟨v, rfl⟩).1
  have nonzero : E (r v₀) ≠ 0 := fun eq ↦ nz (inj (eq.trans (map_zero E).symm))
  let U := placeModelUniformisation K.val.toRingHom (G.principal.model G.parallelogram) p G.uniformisation
  apply LinearMap.ext
  intro v
  apply inj
  funext z
  apply cancel_off_divisor (holo (r v₀)) nonzero (holo (r v)).continuous.continuousAt
    (holo (t v)).continuous.continuousAt
  apply Filter.Eventually.of_forall
  intro w hw
  obtain ⟨i, hi⟩ := L.exists_landsIn (atGeneric U.expMap w)
  have first := read v₀ w i hi
  have second := read' v₀ w i hi
  rw [← agree] at second
  have coord := right_ne_zero_of_mul (first ▸ hw)
  have frame := mul_right_cancel₀ coord (first.symm.trans second)
  exact (read v w i hi).trans ((congrArg (· * _) frame).trans (read' v w i hi).symm)

/-- The stage selected above the requested coefficients is the signed local model
of the original generator at every finite place. -/
theorem physicalIntegralModelAbove_signedPlaceComparison
    (coeff : IntermediateField ℚ ℂ) [NumberField coeff]
    (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    let M := physicalIntegralModel P s
    let N := (physicalIntegralModelAbove P s coeff).val
    N.F = M.F ⊔ coeff ∧ ∃ i, M.stage.IsSignedPlaceComparison P s N.stage p i := by
  obtain ⟨field, ⟨j, signed⟩, _⟩ := physicalIntegralModelAbove_joint P s coeff
  exact ⟨field, IntegralCMStage.signedPlaceComparison_of_pullback P s _ _ signed p⟩

/-- The descent on the specified physical compositum is integral at each of its
own finite places and identifies the chosen signed section on the completed DVR. -/
theorem physicalIntegralModelAbove_signedCompletions (coeff : IntermediateField ℚ ℂ) [NumberField coeff] :
    let M := physicalIntegralModel P s
    let N := (physicalIntegralModelAbove P s coeff).val
    N.F = M.F ⊔ coeff ∧ ∃ j : M.F ≤ N.F, M.stage.HasSignedCompletedModels P s N.stage j ∧
      M.stage.HasCompletedIdealQuotientComparison N.stage j := by
  obtain ⟨field, ⟨j, signed⟩, _⟩ := physicalIntegralModelAbove_joint P s coeff
  exact ⟨field, j, IntegralCMStage.signedCompletedModels_of_pullback P s _ _ signed,
    IntegralCMStage.completedIdealQuotientComparison _ _ j⟩

/-- Evaluate the coefficient-space Fourier identity in the actual reduced section module.
This only uses linearity of evaluation, including when the reduced weights have relations. -/
private theorem span_reduced_cleared_sections
    {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [IsLocalRing R]
    [CharP (IsLocalRing.ResidueField R) p]
    {P₀ T B : Type} [CommGroup P₀] [CommGroup T] [Fintype P₀] [Fintype T] [Fintype B]
    [DecidableEq T] [DecidableEq B] {A : Over (Spec (.of R))} {J : Type} (L : LineBundle A.left J)
    {M : Type*} [AddCommGroup M] [Module (IsLocalRing.ResidueField R) M]
    (red : L.H0 R →ₛₗ[IsLocalRing.residue R] M) (w : (P₀ × T) × B → L.H0 R)
    (wild : ∀ a : P₀, ∃ m : ℕ, a ^ (p ^ m) = 1) (tame : ¬ p ∣ Fintype.card T)
    (u : Rˣ) (χₚ : P₀ → P₀ →* Rˣ) (χ : T → T →* Rˣ)
    (orth : ∀ x y : T, ∑ ξ : T, (χ ξ x : R) * (((χ ξ y)⁻¹ : Rˣ) : R) =
      if x = y then (Fintype.card T : R) else 0) :
    Submodule.span (IsLocalRing.ResidueField R)
      (Set.range fun t ↦ red (clearedWeightSection L w u χₚ χ t)) =
    Submodule.span (IsLocalRing.ResidueField R)
      (Set.range fun t : T × B ↦ ∑ a : P₀, red (w ((a,t.1),t.2))) := by
  classical
  let κ := IsLocalRing.ResidueField R
  let eval : (((P₀ × T) × B) → κ) →ₗ[κ] M := ∑ i, (LinearMap.proj i).smulRight (red (w i))
  have app (f : ((P₀ × T) × B) → κ) : eval f = ∑ i, f i • red (w i) := by
    simp [eval, LinearMap.sum_apply]
  have h := congrArg (Submodule.map eval)
    (span_residue_clearedIndicator_eq_span_orbitSum (R := R) (p := p) (B := B) wild tame u χₚ χ orth)
  rw [Submodule.map_span, Submodule.map_span, ← Set.range_comp, ← Set.range_comp] at h
  have orbit (t : T × B) : eval (orbitSum (C_p := P₀) t.1 t.2) = ∑ a : P₀, red (w ((a,t.1),t.2)) := by
    rw [app]
    simp only [Fintype.sum_prod_type, orbitSum, ite_smul, one_smul, zero_smul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_eq_single t.1]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  simpa only [Function.comp_def, orbit, app, clearedWeightSection, map_sum, map_smulₛₗ] using h

private theorem transport_deck_square {R K : Type} [CommRing R] [CommRing K]
    {A A' : Over (Spec (.of R))} {F F' : Over (Spec (.of K))}
    {j : F.left ⟶ A.left} {j' : F'.left ⟶ A'.left}
    {f : A ⟶ A} {f' : A' ⟶ A'} {g : F ⟶ F} {g' : F' ⟶ F'}
    (ha : A = A') (hf : F = F') (hj : HEq j j') (he : HEq f f') (hg : HEq g g')
    (square : g'.left ≫ j' = j' ≫ f'.left) : g.left ≫ j = j ≫ f.left := by
  subst A' F'
  simpa only [eq_of_heq hj, eq_of_heq he, eq_of_heq hg] using square

/-- On the selected signed line the canonical CRT weights form bases over the
valuation ring and its residue field. The reductions of the determinant-cleared
indicators span the image of pullback from the quotient line. -/
theorem physicalIntegralModelAbove_splitLevelSectionReading_withWildRows
    (coeff : IntermediateField ℚ ℂ) [NumberField coeff]
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {β : 𝓞 P.F} {p₀ p₁ : ℕ}
    (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (hne : p₀ ≠ p₁) (hp_lvl : p = p₀ ∨ p = p₁)
    (hspl₀ : SplitsCompletely (P.E s) p₀) (hspl₁ : SplitsCompletely (P.E s) p₁)
    (hβ_norm : β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F))
    (hβ_cop : Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤)
    (𝔪 : Modulus (P.E s))
    (h𝔪 : 𝔪.ideal = Ideal.span ({algebraMap (𝓞 P.F) (𝓞 (P.E s)) β} : Set (𝓞 (P.E s)))) :
    let H := (physicalIntegralModelAbove P s coeff).val
    let G := H.stage
    let σ := H.F.val.toRingHom
    let D := G.principal
    let host := D.model G.parallelogram
    let R := embValRing (p := p)
    let κ := IsLocalRing.ResidueField R
    let A₀ := specialFibre σ host p
    let I := levelWildIdeal P s (p := p) β
    let n := if p = p₀ then p₁ else p₀
    let c := algebraMap (𝓞 P.F) (𝓞 (P.E s)) β
    letI : ModuleObj (𝓞 (P.E s)) D.group := G.action
    letI : ModuleObj (𝓞 (P.E s)) A₀ := instModuleObjObjOverSchemePullback (A := D.group) (residueBase σ p)
    let V := Submodule.torsionBySet (𝓞 (P.E s)) (𝟙_ (Over (Spec (.of κ))) ⟶ A₀) (starIdeal I)
    let base := physicalIntegralModel P s
    ∃ i : placeModel σ host p ≅ placeModel base.F.val.toRingHom (base.stage.principal.model base.stage.parallelogram) p,
    H.F = base.F ⊔ coeff ∧ base.stage.IsSignedPlaceComparison P s G p i ∧
      base.stage.HasCompatiblePlaceIdealQuotients G p i ∧
      (∀ U : (placeModel σ host p).left.Opens,
        CartierDescent.vanishingIdeal U (D.generatorOver (placeModel σ host p)
          (pullback.fst D.group.hom (integralBase σ p))) =
        CartierDescent.vanishingIdeal U (base.stage.principal.generatorOver (placeModel σ host p)
          (i.hom.left ≫ pullback.fst base.stage.principal.group.hom (integralBase base.F.val.toRingHom p)))) ∧
    ∃ (S : DescendedLevelLine R (Multiplicative (𝓞 (P.E s) ⧸ I)) n)
      (v : (𝓞 (P.E s) ⧸ I) →+ V) (g : S.A.left ⟶ D.group.left)
      (pull : D.line.H0 (𝓞 H.F) → S.L.H0 R)
      (generic : S.L.H0 R →ₛₗ[algebraMap R ℂ] levelIndicatorSpan 𝔪),
      G.toMarkedPrincipalCMStage.IsSplitLevelLine P s β n S ∧
      Function.Bijective v ∧ (∀ x, HEq (S.deck (Multiplicative.ofAdd x)) (translation (v x).val)) ∧
      HEq g (pullback.fst D.group.hom (integralBase σ p) ≫ (c • 𝟙 D.group).left) ∧
      IsSectionLift S.L D.line g pull ∧ Function.Injective generic ∧
      generic (pull (D.basis ())) = levelProjection 𝔪 rankOneModel.vacElem ∧
      HasProjectiveWildRows (levelResidueCRT P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪) S.L generic (pull (D.basis ())) ∧
      (∃ (_ : Fintype (𝓞 (P.E s) ⧸ I)) (_ : Fintype (𝓞 (P.E s) ⧸ levelTameIdeal P s β n))
        (_ : Fintype (𝓞 (P.E s) ⧸ levelDualWildIdeal P s (p := p) β))
        (C : CRTWeilLevelBundle (p := p) 𝔪 (levelResidueCRT P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪))
        (w : _ → S.L.H0 R) (c : Rˣ),
          C = crtWeilLevelBundle (p := p) 𝔪
            (levelResidueCRT P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪) ∧
          (∀ i, generic (w i) = C.basis i) ∧
          (C.basis.toMatrix (generic ∘ w)).det = algebraMap R ℂ (c : R) ∧
          let δ := ∏ τ : P.Φ s, Φ τ (algebraMap P.F (P.E s) (β : P.F))
          (∀ t : Matrix Unit Unit 𝔪.ResidueRing, ∃! v : S.L.H0 R,
            generic v = δ • levelProjection 𝔪 (levelIndicator 𝔪 t)) ∧
          ∃ indicator : _ → S.L.H0 R,
            (∀ t, generic (indicator t) = δ • levelProjection 𝔪 (levelIndicator 𝔪 (C.label t))) ∧
            let red := pullSections (L := S.L) (IsLocalRing.residue R) S.cart.w rfl
            Submodule.span κ (Set.range fun t ↦ red (indicator t)) =
              Submodule.span κ (Set.range fun t : Multiplicative (𝓞 (P.E s) ⧸ levelTameIdeal P s β n) ×
                Multiplicative (𝓞 (P.E s) ⧸ levelDualWildIdeal P s (p := p) β) ↦
                ∑ a, red (w ((a,t.1),t.2))) ∧
            (∃ ν : (𝓞 (P.E s) ⧸ I)ˣ, ∀ (h a : Multiplicative (𝓞 (P.E s) ⧸ I)) x z,
              S.action (Multiplicative.ofAdd ((ν : 𝓞 (P.E s) ⧸ I) * h.toAdd))
                (red (w ((a,x),z))) = red (w ((h*a,x),z))) ∧
            (∃ F : (S.M.pow n).H0 κ →ₗ[κ] (S.L.pull S.inclusion).H0 κ,
              IsSectionLift (S.L.pull S.inclusion) (S.M.pow n) S.q.left F ∧ Function.Injective F ∧
              LinearMap.range F = Submodule.span κ (Set.range fun t ↦ red (indicator t)) ∧
              ∀ v ∈ Submodule.span κ (Set.range fun t ↦ red (indicator t)), ∃! w, F w = v) ∧
            (∃ (b : Module.Basis _ R (S.L.H0 R)) (bw : Module.Basis _ κ ((S.L.pull S.inclusion).H0 κ)),
              ⇑b = w ∧ ⇑bw = red ∘ w) ∧
            ∀ x, ∃! v : _ → S.L.H0 R,
              (∀ h, generic (v h) = C.action (x,h) (levelProjection 𝔪 rankOneModel.vacElem)) ∧
              (∀ h, red (v h) ≠ 0) ∧ (∀ h, red (v h) = red (v 1)) ∧
              (∀ h, v h = ∑ z, integralEvaluation h (C.η z) • w (x,z)) ∧
              (x = 1 → v 1 = pull (D.basis ()))) ∧
      (∃ (_ : IsAbelianScheme S.A) (U : Uniformisation S.A (P.Φ s × (Unit × Unit) → ℂ))
        (frame : AnalyticPowerFrame S.L (atGeneric U.expMap) 1),
        HEq U (placeModelUniformisation σ host p G.uniformisation) ∧
        (∀ v z j, LandsIn (atGeneric U.expMap z) (S.L.opens j) →
          levelEntire 𝔪 c (P.vacuumScale s) (generic v) z =
            frame.value z j * v.val j _ (atGeneric U.expMap z)) ∧
        ∀ same : S.A = placeModel σ host p, G.ReadsInLevelFrame P s 𝔪 c same S.L generic) ∧
      pullSections (L := S.L) (IsLocalRing.residue R) S.cart.w rfl (pull (D.basis ())) ≠ 0 ∧
      ∃ unit : (Ô (P.E s))ˣ,
        𝔪.generator.val * ((unit : Ô (P.E s)) : 𝔸f (P.E s)) = algebraMap (P.E s) (𝔸f (P.E s)) (c : P.E s) ∧
        (∃ κ : (𝓞 (P.E s) ⧸ I)ˣ,
          (κ : 𝓞 (P.E s) ⧸ I) =
            -((levelResidueCRT P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪)
              (𝔪.reduction (unit : Ô (P.E s)))).1.1 ∧
          ∀ (a : 𝓞 (P.E s)) (x : 𝓞 (P.E s) ⧸ I),
          let e := levelResidueCRT P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪
          let y := (κ : 𝓞 (P.E s) ⧸ I) * (e (Ideal.Quotient.mk 𝔪.ideal (star a))).1.1 * x
          ∃ t : 𝟙_ (Over (Spec (.of R))) ⟶ placeModel σ host p,
            ValuativeArc.genericPt (O := R) ≫ t.left ≫ pullback.fst D.group.hom (integralBase σ p) =
              (markedTorsionPoint (M := host) G.uniformisation G.lattice
                (a • (-tameResidueClass 𝔪 (fun _ : Unit ↦ e.symm ((x,0),0))))).left ∧
            specMap (IsLocalRing.residue R) ≫ t.left = (v y).val.left ≫ fibreToPlace σ host p ∧
            let γ := tameRepresentative (stdSpace (P.E s) Unit) (stdSpace (P.E s) Unit) 𝔪
              (fun _ ↦ e.symm ((x,0),0))
            t = (placeModelUniformisation σ host p G.uniformisation).expMap (realImage (-((a : P.E s) • γ))) ∧
            (translation (v y).val).left ≫ fibreToPlace σ host p =
              fibreToPlace σ host p ≫ (translation t).left) ∧
        ∀ a x, levelResidueCRT P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪
          (Ideal.Quotient.mk 𝔪.ideal a) = ((x,0),0) →
          ∃ t : 𝟙_ (Over (Spec (.of R))) ⟶ placeModel σ host p,
            ValuativeArc.genericPt (O := R) ≫ t.left ≫ pullback.fst D.group.hom (integralBase σ p) =
              (markedTorsionPoint (M := host) G.uniformisation G.lattice (-tameResidueClass 𝔪
                (fun _ : Unit ↦ 𝔪.reduction (-(↑(unit⁻¹) : Ô (P.E s)) * algebraMap (𝓞 (P.E s)) (Ô (P.E s)) a)))).left ∧
            ValuativeArc.genericPt (O := R) ≫ t.left ≫ i.hom.left ≫
                pullback.fst base.stage.principal.group.hom (integralBase base.F.val.toRingHom p) =
              (markedTorsionPoint (M := base.stage.principal.model base.stage.parallelogram)
                base.stage.uniformisation base.stage.lattice (-tameResidueClass 𝔪
                (fun _ : Unit ↦ 𝔪.reduction (-(↑(unit⁻¹) : Ô (P.E s)) * algebraMap (𝓞 (P.E s)) (Ô (P.E s)) a)))).left ∧
            specMap (IsLocalRing.residue R) ≫ t.left = (v x).val.left ≫ fibreToPlace σ host p := by
  intro H G σ D host R κ A₀ I n c
  let : ModuleObj (𝓞 (P.E s)) D.group := G.action
  let : ModuleObj (𝓞 (P.E s)) A₀ := instModuleObjObjOverSchemePullback (A := D.group) (residueBase σ p)
  intro V base
  obtain ⟨field, i, same⟩ := physicalIntegralModelAbove_signedPlaceComparison P s coeff p
  refine ⟨i, field, same, same.compatibleIdealQuotients base.stage G p, same.vanishingIdeals P s base.stage G p, ?_⟩
  obtain ⟨S, w, v, geom, decks, _, bij, _, _, expRead, residueRead, _⟩ :=
    physicalIntegralModelAbove_descendedLevelLine P s coeff hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪
  obtain ⟨g, pull, hg, lift, survives, _⟩ := geom.2.2.2.2.2.2.1
  have read {A : Over (Spec (.of R))} {J : Type} (L : LineBundle A.left J)
      (m : A.left ⟶ D.group.left) (F : D.line.H0 (𝓞 H.F) → L.H0 R)
      (same : A = placeModel σ host p)
      (scalar : HEq m (pullback.fst D.group.hom (integralBase σ p) ≫ (c • 𝟙 D.group).left))
      (hF : IsSectionLift L D.line m F)
      {A₀ : Over (Spec (.of κ))} [AddObj A₀] (incl : A₀.left ⟶ A.left)
      (cart : IsPullback incl A₀.hom A.hom (specMap (IsLocalRing.residue R)))
      (constants : HasConstFunctions A₀.hom)
      (primitive : pullSections (L := L) (IsLocalRing.residue R) cart.w rfl (F (D.basis ())) ≠ 0) :
      ∃ generic : L.H0 R →ₛₗ[algebraMap R ℂ] levelIndicatorSpan 𝔪,
        Function.Injective generic ∧ generic (F (D.basis ())) = levelProjection 𝔪 rankOneModel.vacElem ∧
        (∀ [Fintype (𝓞 (P.E s) ⧸ levelWildIdeal P s (p := p) β)]
          [Fintype (𝓞 (P.E s) ⧸ levelTameIdeal P s β (if p = p₀ then p₁ else p₀))]
          [Fintype (𝓞 (P.E s) ⧸ levelDualWildIdeal P s (p := p) β)],
          (∀ i, ∃ v : L.H0 R, generic v = (crtWeilLevelBundle (p := p) 𝔪 (levelResidueCRT P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪)).basis i) ∧
          HasFirstFactorTranslationReading 𝔪 (levelResidueCRT P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪)
            (placeModelUniformisation σ host p G.uniformisation) L generic ∧
          let C := crtWeilLevelBundle (p := p) 𝔪 (levelResidueCRT P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪)
          let red := pullSections (L := L) (IsLocalRing.residue R) cart.w rfl
          HasCRTPeriodAction C generic red ∧ HasFirstWildRowProjectors C generic red) ∧
        HasProjectiveWildRows (levelResidueCRT P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪) L generic (F (D.basis ())) ∧
        ∃ (_ : IsAbelianScheme A) (U : Uniformisation A (P.Φ s × (Unit × Unit) → ℂ))
          (frame : AnalyticPowerFrame L (atGeneric U.expMap) 1),
          HEq U (placeModelUniformisation σ host p G.uniformisation) ∧
          (∀ v z j, LandsIn (atGeneric U.expMap z) (L.opens j) →
            levelEntire 𝔪 c (P.vacuumScale s) (generic v) z =
              frame.value z j * v.val j _ (atGeneric U.expMap z)) ∧
          ∀ same : A = placeModel σ host p, G.ReadsInLevelFrame P s 𝔪 c same L generic := by
    subst A
    have sameMap := eq_of_heq scalar
    subst m
    obtain ⟨generic, inj, vac, weights, rows, frame, reads⟩ := G.levelSectionReading_withWildRows
      hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪 L F hF
    let U := placeModelUniformisation σ host p G.uniformisation
    have normalized : ∀ v z a, LandsIn (atGeneric U.expMap z) (L.opens a) →
        levelEntire 𝔪 c (P.vacuumScale s) (generic v) z =
          frame.value z a * v.val a _ (atGeneric U.expMap z) := by
      rw [← (physicalIntegralModelAbove P s coeff).property.2.1]
      exact reads
    refine ⟨generic, inj, vac, ?_, rows, inferInstance, _, frame, HEq.rfl, normalized,fun _ ↦ ⟨frame,normalized⟩⟩
    intro _ _ _
    let e := levelResidueCRT P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪
    let C := crtWeilLevelBundle (p := p) 𝔪 e
    refine ⟨weights.1, weights.2, ?_, G.firstWildRowProjectors_inFrame hp₀ hp₁ hne hp_lvl
      hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪 L F hF generic inj vac frame reads incl cart⟩
    intro χ
    obtain ⟨r,period⟩ := exists_period_crtCharacter 𝔪 e χ
    have norm : c * star c = ((p₀*p₁ : ℕ) : 𝓞 (P.E s)) := by
      rw [show star c = _ from algebraMap_star_F_E P s β, ← map_mul, hβ_norm, map_natCast]
    have hc : c ≠ 0 := fun zero ↦ (Nat.mul_ne_zero hp₀.ne_zero hp₁.ne_zero)
      (Nat.cast_eq_zero.mp (by simpa [zero] using norm.symm : ((p₀*p₁ : ℕ) : 𝓞 (P.E s)) = 0))
    obtain ⟨Ψ,T,u,_,_,comm,eigen⟩ := G.periodAction_inFrame p 𝔪 h𝔪 norm hc
      G.signedScalar.property.1 C L F hF generic inj vac frame reads incl cart constants primitive r
    let a : R := ↑u⁻¹
    refine ⟨a • Ψ, IsLocalRing.residue R a • T, fun w ↦ ?_, fun x h w hw ↦ ?_⟩
    · simpa only [LinearMap.smul_apply,map_smulₛₗ] using congrArg (IsLocalRing.residue R a • ·) (comm w)
    · let γ := tameRepresentative (stdSpace (P.E s) Unit) (stdSpace (P.E s) Unit) 𝔪
        (fun _ : Unit × Unit ↦ e.symm ((x.1.toAdd,x.2.toAdd),h.toAdd))
      have value : (integralPhase (O := ↥R) r.val (-γ) : R) = integralEvaluation (x,h) χ := by
        apply Subtype.ext
        exact (integralPhase_spec (O := ↥R) r.val (-γ)).trans (period x h)
      change (a • Ψ) w = _
      rw [LinearMap.smul_apply,eigen (x,h) w hw,Units.val_mul,smul_smul,← mul_assoc,
        show a * (u : R) = 1 from u.inv_mul,one_mul,value]
  let := S.fiberAdd
  obtain ⟨gen, faithful, vac, weights, rows, frame⟩ :=
    read S.L g pull geom.1 hg lift S.inclusion S.cart S.constants survives
  obtain ⟨unit, normUnit, correct⟩ := exists_signed_divisionCalibration 𝔪 c h𝔪
  let e := levelResidueCRT P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪
  obtain ⟨u₀, value, calibrate⟩ := signedDivisionCalibration_firstFactor 𝔪 e unit correct
  have square : ∀ (a : 𝓞 (P.E s)) (x : 𝓞 (P.E s) ⧸ I),
          let y := (u₀ : 𝓞 (P.E s) ⧸ I) * (e (Ideal.Quotient.mk 𝔪.ideal (star a))).1.1 * x
          ∃ t : 𝟙_ (Over (Spec (.of R))) ⟶ placeModel σ host p,
            ValuativeArc.genericPt (O := R) ≫ t.left ≫ pullback.fst D.group.hom (integralBase σ p) =
              (markedTorsionPoint (M := host) G.uniformisation G.lattice
                (a • (-tameResidueClass 𝔪 (fun _ : Unit ↦ e.symm ((x,0),0))))).left ∧
            specMap (IsLocalRing.residue R) ≫ t.left = (v y).val.left ≫ fibreToPlace σ host p ∧
            let γ := tameRepresentative (stdSpace (P.E s) Unit) (stdSpace (P.E s) Unit) 𝔪
              (fun _ ↦ e.symm ((x,0),0))
            t = (placeModelUniformisation σ host p G.uniformisation).expMap (realImage (-((a : P.E s) • γ))) ∧
            (translation (v y).val).left ≫ fibreToPlace σ host p =
              fibreToPlace σ host p ≫ (translation t).left := by
    intro a x y
    obtain ⟨d, label, read⟩ := calibrate a x
    have atGeneric := (expRead d y label (w y)).mp rfl
    let t := (w y).val
    have atClass := atGeneric.trans (congrArg (fun z ↦ (markedTorsionPoint (M := host) G.uniformisation G.lattice z).left) read)
    have residue := (residueRead y (w y)).mp rfl
    let : ModuleObj (𝓞 (P.E s)) host.group := G.action
    let : ModuleObj (𝓞 (P.E s)) (placeModel σ host p) :=
      instModuleObjObjOverSchemePullback (A := host.group) (integralBase σ p)
    let : ModuleObj (𝓞 (P.E s)) (specialFibre σ host p) :=
      instModuleObjObjOverSchemePullback (A := host.group) (residueBase σ p)
    have bc := fibreToPlace_isGroupBaseChange (O := 𝓞 (P.E s)) σ host p
    have label₀ : bc.pullSection t = (v y).val := by
      apply bc.pointEquiv.injective
      apply Over.OverMorphism.ext
      exact (bc.pullSection_comp t).trans residue
    refine ⟨t, atClass, residue, G.toMarkedPrincipalCMStage.section_eq_weilDisplacement p 𝔪 a _ t atClass, ?_⟩
    exact label₀ ▸ bc.translation_comp t
  refine ⟨S, v, g, pull, gen, geom, bij, decks, hg, lift, faithful, vac, rows, ?_, frame, survives, unit, normUnit, ?_, ?_⟩
  · let W := 𝓞 (P.E s) ⧸ I
    let T := 𝓞 (P.E s) ⧸ levelTameIdeal P s β n
    let B := 𝓞 (P.E s) ⧸ levelDualWildIdeal P s (p := p) β
    have : Finite ((W × T) × B) := Finite.of_equiv _ e.toEquiv
    let : Fintype W := @Fintype.ofFinite W (Finite.of_surjective
      (fun q : (W × T) × B ↦ q.1.1) (fun w ↦ ⟨((w,0),0),rfl⟩))
    let : Fintype T := @Fintype.ofFinite T (Finite.of_surjective
      (fun q : (W × T) × B ↦ q.1.2) (fun t ↦ ⟨((0,t),0),rfl⟩))
    let : Fintype B := @Fintype.ofFinite B (Finite.of_surjective
      (fun q : (W × T) × B ↦ q.2) (fun b ↦ ⟨((0,0),b),rfl⟩))
    let C := crtWeilLevelBundle (p := p) 𝔪 e
    obtain ⟨lifts,action,periodAction,projectors⟩ := weights
    choose sec hsec using lifts
    refine ⟨inferInstanceAs (Fintype W), inferInstanceAs (Fintype T), inferInstanceAs (Fintype B),
      C, sec, 1, rfl, hsec, ?_, ?_⟩
    · have sameColumns : gen ∘ sec = C.basis := funext hsec
      simp [sameColumns]
    · let δ : ℂ := ∏ τ : P.Φ s, Φ τ (algebraMap P.F (P.E s) (β : P.F))
      obtain ⟨u, det⟩ := exists_embValRing_unit_levelDet P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop
      have nz : δ ≠ 0 := det.trans_ne (mul_ne_zero (u.isUnit.map (algebraMap R ℂ)).ne_zero
        (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      let indicator := clearedWeightSection S.L sec u C.χₚ C.χ
      have eq t : gen (indicator t) = δ • levelProjection 𝔪 (levelIndicator 𝔪 (C.label t)) := by
        have read := modDatum_eq_generic_clearedWeightSection S.L sec u C.χₚ C.χ gen C.basis hsec
          (stdSpace (P.E s) Unit) (stdSpace (P.E s) Unit) 𝔪 C.label (levelProjection 𝔪) C.action
          1 δ one_ne_zero det C.η C.orthH C.vacuum C.character C.eigen C.distinct C.phase t
        change levelProjection 𝔪 (levelIndicator 𝔪 (C.label t)) = (1 / δ) • gen (indicator t) at read
        rw [read, one_div, smul_inv_smul₀ nz]
      refine ⟨?_, indicator, eq, ?_⟩
      · intro t
        have actual := eq (C.label.symm t)
        rw [C.label.apply_symm_apply] at actual
        exact ⟨_, actual, fun _ h ↦ faithful (h.trans actual.symm)⟩
      · let : CharP (IsLocalRing.ResidueField R) p := charP_placeResidue p
        have fac := mixedRow_level_factorization P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop
        intro red
        have kill (h : Multiplicative W) : h ^ p = 1 := by
          apply Multiplicative.toAdd.injective
          rw [toAdd_pow, toAdd_one]
          obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (Multiplicative.toAdd h)
          rw [← hr, ← map_nsmul, Ideal.Quotient.eq_zero_iff_mem, nsmul_eq_mul]
          exact Ideal.mul_mem_right r _ fac.2.2.2.2.2.2.2.2.1
        have tame : ¬ p ∣ Fintype.card (Multiplicative T) := by
          rw [Fintype.card_congr Multiplicative.toAdd, ← Nat.card_eq_fintype_card]
          simpa only [Ideal.absNorm_apply, Submodule.cardQuot_apply] using fac.2.2.2.2.2.2.1
        have span : Submodule.span κ (Set.range fun t ↦ red (indicator t)) = Submodule.span κ
            (Set.range fun t : Multiplicative T × Multiplicative B ↦ ∑ h, red (sec ((h,t.1),t.2))) := by
          exact span_reduced_cleared_sections (p := p) S.L red sec (fun h ↦ ⟨1, by simpa only [pow_one] using kill h⟩)
            tame u C.χₚ C.χ C.orth
        obtain ⟨b,ρ,χ,unitB,translates,phase⟩ := action
        let fst : 𝔪.ResidueRing →+* W := (RingHom.fst W T).comp ((RingHom.fst (W × T) B).comp e.toRingHom)
        let ν := u₀ * Units.map fst.toMonoidHom unitB.unit
        have perm (h a : Multiplicative W) (x : Multiplicative T) (z : Multiplicative B) :
            S.action (Multiplicative.ofAdd ((ν : W)*h.toAdd)) (red (sec ((a,x),z))) =
              red (sec ((h*a,x),z)) := by
          let j := Multiplicative.ofAdd ((ν : W) * h.toAdd)
          let idx := ((h,(1 : Multiplicative T)), (1 : Multiplicative B))
          obtain ⟨f,tag,liftF⟩ := translates h
          obtain ⟨t,_,_,atExp,comm⟩ := square b h.toAdd
          have factor : (ν : W) = (u₀ : W) * (e (Ideal.Quotient.mk 𝔪.ideal (star b))).1.1 := by
            change (u₀ : W) * fst ↑unitB.unit = _
            rw [unitB.unit_spec]
            rfl
          have same : (S.deck j).left ≫ S.inclusion = S.inclusion ≫ f.left := by
            rw [atExp] at comm
            apply transport_deck_square geom.1 geom.2.1 geom.2.2.1 tag (decks _)
            simpa only [j, factor] using comm
          have period : idx ^ p = 1 := by
            change ((h ^ p, (1 : Multiplicative T) ^ p), (1 : Multiplicative B) ^ p) = ((1,1),1)
            simp [kill h]
          let := S.fiberAdd
          have reduced := order_p_sectionLift_reduce S.inclusion (IsLocalRing.residue R) S.cart S.L
            p S.constants same liftF (S.lift j)
            (show ρ idx ^ p = 1 by rw [← map_pow, period, map_one])
            (show S.action j ^ p = 1 by rw [← map_pow, kill j, map_one]) (sec ((a,x),z))
          exact reduced.trans (C.reduction_perm_of_twisted_reading gen faithful sec hsec ρ χ phase red h (kill h) a x z)
        let row (x : Multiplicative W × Multiplicative T) (h : Multiplicative B) :=
          ∑ z, integralEvaluation h (C.η z) • sec (x,z)
        have read (x : Multiplicative W × Multiplicative T) (h : Multiplicative B) :
            gen (row x h) = C.action (x,h) (levelProjection 𝔪 rankOneModel.vacElem) := by
          simp only [row, map_sum, map_smulₛₗ, hsec, C.vacuum, one_smul]
          rfl
        have expB := levelDualWild_exponent P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop
        have primitive (x : Multiplicative W × Multiplicative T) (h : Multiplicative B) :
            red (row x h) ≠ 0 := by
          obtain ⟨v,signed,nz,_⟩ := rows.primitiveResidueRows expB S.inclusion S.cart S.constants survives x
          have eqn : row x h = v h := faithful ((read x h).trans (Subtype.ext ((signed h).trans (C.action_vac (x,h)).symm)).symm)
          rw [eqn]
          exact nz h
        have independent := C.linearIndependent_reduced_weights gen red faithful periodAction projectors
          tame expB sec (fun i ↦ row i.1 i.2) hsec (fun i ↦ read i.1 i.2) (fun x ↦ primitive x 1)
        obtain ⟨finite,dim⟩ := physicalIntegralModelAbove_splitLevelLine_crtDimension P s coeff
          hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪 S geom
        let : Module.Finite κ ((S.L.pull S.inclusion).H0 κ) := finite
        have count := independent.fintype_card_le_finrank.antisymm (dim.trans_eq Nat.card_eq_fintype_card)
        let bw := basisOfLinearIndependentOfCardEqFinrank independent count
        have hb : ⇑bw = red ∘ sec := coe_basisOfLinearIndependentOfCardEqFinrank ..
        obtain ⟨F,hF,inj,range⟩ := S.orbitSumBasis_sectionDescent geom.2.2.2.2.2.2.2.2.1 ν bw
          (by simpa only [hb,Function.comp_apply] using perm)
        have image : LinearMap.range F = Submodule.span κ (Set.range fun t ↦ red (indicator t)) := by
          simpa only [span,hb,Function.comp_apply] using range
        let modR : Module R (levelIndicatorSpan 𝔪) := Module.compHom _ (algebraMap R ℂ)
        have tower : IsScalarTower R ℂ (levelIndicatorSpan 𝔪) :=
          ⟨fun a c v ↦ mul_smul (algebraMap R ℂ a) c v⟩
        let j : S.L.H0 R →ₗ[R] levelIndicatorSpan 𝔪 :=
          { toFun := gen, map_add' := gen.map_add, map_smul' := gen.map_smulₛₗ }
        obtain ⟨b,_,basis,_⟩ := @bases_of_independent_reduction ℂ _ R _ _ _ _ _ _ _ _ modR tower
          (Module.Finite.of_basis C.basis) _ _ _ _ j faithful red sec independent
          (Module.finrank_eq_card_basis C.basis).symm
        refine ⟨span, ⟨ν,perm⟩, ⟨F,hF,inj,image,?_⟩, ⟨b,bw,funext basis,hb⟩, ?_⟩
        · intro z hz
          obtain ⟨v,eqn⟩ := (show z ∈ LinearMap.range F from image.symm ▸ hz)
          exact ⟨v,eqn,fun v' eqn' ↦ inj (eqn'.trans eqn.symm)⟩
        intro x
        have reduced (h : Multiplicative B) : red (row x h) = ∑ z, red (sec (x,z)) := by
          unfold row
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro z _
          rw [map_smulₛₗ]
          exact (congrArg (fun d : κ ↦ d • red (sec (x,z)))
            (residue_integralEvaluation (p := p) h (expB h) (C.η z))).trans (one_smul _ _)
        refine ⟨row x,⟨read x,primitive x,fun h ↦ (reduced h).trans (reduced 1).symm,fun _ ↦ rfl,?_⟩,?_⟩
        · intro hx
          apply faithful
          simpa only [hx,show ((1 : Multiplicative W × Multiplicative T),(1 : Multiplicative B)) = 1 from rfl,
            map_one,one_apply_eq_self,vac] using read x 1
        · intro a ha
          exact funext fun h ↦ faithful ((ha.1 h).trans (read x h).symm)
  · exact ⟨u₀, value, square⟩
  intro a x rep
  obtain ⟨_, _, _, _, _, transport, _⟩ := same
  have marked := (expRead a x rep (w x)).mp rfl
  refine ⟨(w x).val, ?_, ?_, (residueRead x (w x)).mp rfl⟩
  · rw [correct a]
    exact marked
  · apply (transport (w x).val _).mp
    rw [correct a]
    exact marked

/-- Above the specified coefficient field the selected split-level line reads
the principal generator as the actual projected vacuum. The injective reading,
nonzero reduction and marked deck maps all use the same integral section map. -/
theorem physicalIntegralModelAbove_splitLevelSectionReading_withPlaceComparison
    (coeff : IntermediateField ℚ ℂ) [NumberField coeff]
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {β : 𝓞 P.F} {p₀ p₁ : ℕ}
    (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (hne : p₀ ≠ p₁) (hp_lvl : p = p₀ ∨ p = p₁)
    (hspl₀ : SplitsCompletely (P.E s) p₀) (hspl₁ : SplitsCompletely (P.E s) p₁)
    (hβ_norm : β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F))
    (hβ_cop : Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤)
    (𝔪 : Modulus (P.E s))
    (h𝔪 : 𝔪.ideal = Ideal.span ({algebraMap (𝓞 P.F) (𝓞 (P.E s)) β} : Set (𝓞 (P.E s)))) :
    let H := (physicalIntegralModelAbove P s coeff).val
    let G := H.stage
    let σ := H.F.val.toRingHom
    let D := G.principal
    let host := D.model G.parallelogram
    let R := embValRing (p := p)
    let κ := IsLocalRing.ResidueField R
    let A₀ := specialFibre σ host p
    let I := levelWildIdeal P s (p := p) β
    let n := if p = p₀ then p₁ else p₀
    let c := algebraMap (𝓞 P.F) (𝓞 (P.E s)) β
    letI : ModuleObj (𝓞 (P.E s)) D.group := G.action
    letI : ModuleObj (𝓞 (P.E s)) A₀ := instModuleObjObjOverSchemePullback (A := D.group) (residueBase σ p)
    let V := Submodule.torsionBySet (𝓞 (P.E s)) (𝟙_ (Over (Spec (.of κ))) ⟶ A₀) (starIdeal I)
    let base := physicalIntegralModel P s
    ∃ i : placeModel σ host p ≅ placeModel base.F.val.toRingHom (base.stage.principal.model base.stage.parallelogram) p,
    H.F = base.F ⊔ coeff ∧ base.stage.IsSignedPlaceComparison P s G p i ∧
      base.stage.HasCompatiblePlaceIdealQuotients G p i ∧
    ∃ (S : DescendedLevelLine R (Multiplicative (𝓞 (P.E s) ⧸ I)) n)
      (v : (𝓞 (P.E s) ⧸ I) →+ V) (g : S.A.left ⟶ D.group.left)
      (pull : D.line.H0 (𝓞 H.F) → S.L.H0 R)
      (generic : S.L.H0 R →ₛₗ[algebraMap R ℂ] levelIndicatorSpan 𝔪),
      G.toMarkedPrincipalCMStage.IsSplitLevelLine P s β n S ∧
      Function.Bijective v ∧ (∀ x, HEq (S.deck (Multiplicative.ofAdd x)) (translation (v x).val)) ∧
      HEq g (pullback.fst D.group.hom (integralBase σ p) ≫ (c • 𝟙 D.group).left) ∧
      IsSectionLift S.L D.line g pull ∧ Function.Injective generic ∧
      generic (pull (D.basis ())) = levelProjection 𝔪 rankOneModel.vacElem ∧
      (∃ (_ : IsAbelianScheme S.A) (U : Uniformisation S.A (P.Φ s × (Unit × Unit) → ℂ))
        (frame : AnalyticPowerFrame S.L (atGeneric U.expMap) 1),
        HEq U (placeModelUniformisation σ host p G.uniformisation) ∧
        ∀ v z j, LandsIn (atGeneric U.expMap z) (S.L.opens j) →
          levelEntire 𝔪 c (P.vacuumScale s) (generic v) z =
            frame.value z j * v.val j _ (atGeneric U.expMap z)) ∧
      pullSections (L := S.L) (IsLocalRing.residue R) S.cart.w rfl (pull (D.basis ())) ≠ 0 ∧
      ∃ unit : (Ô (P.E s))ˣ,
        𝔪.generator.val * ((unit : Ô (P.E s)) : 𝔸f (P.E s)) = algebraMap (P.E s) (𝔸f (P.E s)) (c : P.E s) ∧
        ∀ a x, levelResidueCRT P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪
          (Ideal.Quotient.mk 𝔪.ideal a) = ((x,0),0) →
          ∃ t : 𝟙_ (Over (Spec (.of R))) ⟶ placeModel σ host p,
            ValuativeArc.genericPt (O := R) ≫ t.left ≫ pullback.fst D.group.hom (integralBase σ p) =
              (markedTorsionPoint (M := host) G.uniformisation G.lattice (-tameResidueClass 𝔪
                (fun _ : Unit ↦ 𝔪.reduction (-(↑(unit⁻¹) : Ô (P.E s)) * algebraMap (𝓞 (P.E s)) (Ô (P.E s)) a)))).left ∧
            ValuativeArc.genericPt (O := R) ≫ t.left ≫ i.hom.left ≫
                pullback.fst base.stage.principal.group.hom (integralBase base.F.val.toRingHom p) =
              (markedTorsionPoint (M := base.stage.principal.model base.stage.parallelogram)
                base.stage.uniformisation base.stage.lattice (-tameResidueClass 𝔪
                (fun _ : Unit ↦ 𝔪.reduction (-(↑(unit⁻¹) : Ô (P.E s)) * algebraMap (𝓞 (P.E s)) (Ô (P.E s)) a)))).left ∧
            specMap (IsLocalRing.residue R) ≫ t.left = (v x).val.left ≫ fibreToPlace σ host p := by
  intro H G σ D host R κ A₀ I n c
  let : ModuleObj (𝓞 (P.E s)) D.group := G.action
  let : ModuleObj (𝓞 (P.E s)) A₀ := instModuleObjObjOverSchemePullback (A := D.group) (residueBase σ p)
  intro V base
  obtain ⟨i,field,place,quot,_,S,v,g,pull,generic,geom,bij,deck,hg,lift,inj,vac,_,_,frame,survives,u,hu,_,rest⟩ :=
    physicalIntegralModelAbove_splitLevelSectionReading_withWildRows P s coeff
      hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪
  obtain ⟨abel,U,f,eqU,reads,_⟩ := frame
  exact ⟨i,field,place,quot,S,v,g,pull,generic,geom,bij,deck,hg,lift,inj,vac,⟨abel,U,f,eqU,reads⟩,survives,u,hu,rest⟩

/-- Above the specified coefficient field the selected split-level line reads
the principal generator as the actual projected vacuum. The injective reading,
nonzero reduction and marked deck maps all use the same integral section map. -/
theorem physicalIntegralModelAbove_splitLevelSectionReading
    (coeff : IntermediateField ℚ ℂ) [NumberField coeff]
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {β : 𝓞 P.F} {p₀ p₁ : ℕ}
    (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (hne : p₀ ≠ p₁) (hp_lvl : p = p₀ ∨ p = p₁)
    (hspl₀ : SplitsCompletely (P.E s) p₀) (hspl₁ : SplitsCompletely (P.E s) p₁)
    (hβ_norm : β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F))
    (hβ_cop : Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤)
    (𝔪 : Modulus (P.E s))
    (h𝔪 : 𝔪.ideal = Ideal.span ({algebraMap (𝓞 P.F) (𝓞 (P.E s)) β} : Set (𝓞 (P.E s)))) :
    let H := (physicalIntegralModelAbove P s coeff).val
    let G := H.stage
    let σ := H.F.val.toRingHom
    let D := G.principal
    let host := D.model G.parallelogram
    let R := embValRing (p := p)
    let κ := IsLocalRing.ResidueField R
    let A₀ := specialFibre σ host p
    let I := levelWildIdeal P s (p := p) β
    let n := if p = p₀ then p₁ else p₀
    let c := algebraMap (𝓞 P.F) (𝓞 (P.E s)) β
    letI : ModuleObj (𝓞 (P.E s)) D.group := G.action
    letI : ModuleObj (𝓞 (P.E s)) A₀ := instModuleObjObjOverSchemePullback (A := D.group) (residueBase σ p)
    let V := Submodule.torsionBySet (𝓞 (P.E s)) (𝟙_ (Over (Spec (.of κ))) ⟶ A₀) (starIdeal I)
    ∃ (S : DescendedLevelLine R (Multiplicative (𝓞 (P.E s) ⧸ I)) n)
      (v : (𝓞 (P.E s) ⧸ I) →+ V) (g : S.A.left ⟶ D.group.left)
      (pull : D.line.H0 (𝓞 H.F) → S.L.H0 R)
      (generic : S.L.H0 R →ₛₗ[algebraMap R ℂ] levelIndicatorSpan 𝔪),
      G.toMarkedPrincipalCMStage.IsSplitLevelLine P s β n S ∧
      Function.Bijective v ∧ (∀ x, HEq (S.deck (Multiplicative.ofAdd x)) (translation (v x).val)) ∧
      HEq g (pullback.fst D.group.hom (integralBase σ p) ≫ (c • 𝟙 D.group).left) ∧
      IsSectionLift S.L D.line g pull ∧ Function.Injective generic ∧
      generic (pull (D.basis ())) = levelProjection 𝔪 rankOneModel.vacElem ∧
      pullSections (L := S.L) (IsLocalRing.residue R) S.cart.w rfl (pull (D.basis ())) ≠ 0 ∧
      ∃ unit : (Ô (P.E s))ˣ,
        𝔪.generator.val * ((unit : Ô (P.E s)) : 𝔸f (P.E s)) = algebraMap (P.E s) (𝔸f (P.E s)) (c : P.E s) ∧
        ∀ a x, levelResidueCRT P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪
          (Ideal.Quotient.mk 𝔪.ideal a) = ((x,0),0) →
          ∃ t : 𝟙_ (Over (Spec (.of R))) ⟶ placeModel σ host p,
            ValuativeArc.genericPt (O := R) ≫ t.left ≫ pullback.fst D.group.hom (integralBase σ p) =
              (markedTorsionPoint (M := host) G.uniformisation G.lattice (-tameResidueClass 𝔪
                (fun _ : Unit ↦ 𝔪.reduction (-(↑(unit⁻¹) : Ô (P.E s)) * algebraMap (𝓞 (P.E s)) (Ô (P.E s)) a)))).left ∧
            specMap (IsLocalRing.residue R) ≫ t.left = (v x).val.left ≫ fibreToPlace σ host p := by
  obtain ⟨_, _, _, _, S, v, g, pull, gen, geom, bij, decks, hg, lift, faithful, vac, _, survives,
    u, hu, restore⟩ := physicalIntegralModelAbove_splitLevelSectionReading_withPlaceComparison P s coeff
      hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪
  refine ⟨S, v, g, pull, gen, geom, bij, decks, hg, lift, faithful, vac, survives, u, hu, ?_⟩
  intro a x rep
  obtain ⟨t, genRead, _, specialRead⟩ := restore a x rep
  exact ⟨t, genRead, specialRead⟩

end ERH.VacuumDescent.CubicalFibreModel

namespace ERH

open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel New.Space

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k]

/-- The selected coefficient stage and the base model agree over the fixed valuation ring. -/
theorem canonicalCMStageOver_signedPlaceComparison (P : Parameters k) (s : ℕ)
    (M : IntermediateField ℚ ℂ) [NumberField M] (hM : canonicalCMStageField P s ≤ M)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    ∃ i, ((canonicalCMStage P s).toIntegralCMStage P s).IsSignedPlaceComparison P s
      ((canonicalCMStageOver P s M hM).toIntegralCMStage P s) p i :=
  IntegralCMStage.signedPlaceComparison_of_pullback P s _ _ (canonicalCMStageOver_signedPullback P s M hM) p

open ERH.GeometricSuppliers CategoryTheory.Limits New.LevelPrimeJetImage New.GeneralLevelSurj New.Variety
open scoped MonoidalCategory

/-- At any residue characteristic, the same pullback map on the selected global
model supplies both the primitive residual generator and its exact original-indicator reading. -/
theorem canonicalCMStageOver_principalLevelSectionReading (P : Parameters k) (s : ℕ)
    (M : IntermediateField ℚ ℂ) [NumberField M] (hM : canonicalCMStageField P s ≤ M)
    {p : ℕ} [Fact p.Prime] [PadicPlace p] (𝔪 : Modulus (P.E s)) {β : 𝓞 (P.E s)}
    (h𝔪 : 𝔪.ideal = Ideal.span {β}) {N : ℕ} (hN : β * star β = (N : 𝓞 (P.E s))) (hn : N ≠ 0) :
    let G := (canonicalCMStageOver P s M hM).toIntegralCMStage P s
    let D := G.principal
    let σ := M.val.toRingHom
    let host := D.model G.parallelogram
    let R := embValRing (p := p)
    let A := placeModel σ host p
    let U := placeModelUniformisation σ host p G.uniformisation
    let L : LineBundle A.left _ := placeLine σ host p N
    letI : ModuleObj (𝓞 (P.E s)) D.group := G.action
    let g := pullback.fst D.group.hom (integralBase σ p) ≫ (β • 𝟙 D.group).left
    (∃ i, ((canonicalCMStage P s).toIntegralCMStage P s).IsSignedPlaceComparison P s G p i ∧
      ((canonicalCMStage P s).toIntegralCMStage P s).HasCompatiblePlaceIdealQuotients G p i) ∧
    ∃ (pull : D.line.H0 (𝓞 M) → L.H0 R)
      (generic : L.H0 R →ₛₗ[algebraMap R ℂ] levelIndicatorSpan 𝔪),
      IsSectionLift (X := D.group) (X' := A) L D.line g pull ∧
      Function.Injective generic ∧
      generic (pull (D.basis ())) = levelProjection 𝔪 rankOneModel.vacElem ∧
      pullSections (X := A) (X' := specialFibre σ host p) (L := L) (IsLocalRing.residue R) (fibreToPlace_isPullback σ host p).w rfl (pull (D.basis ())) ≠ 0 ∧
      ∃ F : AnalyticPowerFrame L (atGeneric U.expMap) 1, ∀ v z i,
        LandsIn (atGeneric U.expMap z) (L.opens i) →
          levelEntire 𝔪 β (P.vacuumScale s) (generic v) z = F.value z i * v.val i _ (atGeneric U.expMap z) := by
  intro G D σ host R A U L
  let : ModuleObj (𝓞 (P.E s)) D.group := G.action
  intro g
  obtain ⟨i, atPlace⟩ := canonicalCMStageOver_signedPlaceComparison P s M hM p
  refine ⟨⟨i, atPlace, atPlace.compatibleIdealQuotients _ G p⟩, ?_⟩
  have hβ : β ≠ 0 := fun h ↦ hn (Nat.cast_eq_zero.mp (by simpa [h] using hN.symm : (N : 𝓞 (P.E s)) = 0))
  obtain ⟨_, _, _, _, _, pull, lift, survives⟩ := G.integralLevelIsogeny β hβ hN p
  obtain ⟨generic, inj, vac, frame⟩ := G.exists_levelSectionReading 𝔪 h𝔪 hN hn L pull lift
  have scalar : G.signedScalar.val = P.vacuumScale s := by
    apply smul_left_injective ℂ (stdSpace (P.E s) Unit).entireTheta_vacElem_ne_zero
    exact G.signedScalar.property.2.trans ((canonicalCMStageOver_sectionFunction_eq P s M hM).symm.trans
      ((physicalIntegralModel P s).stage.signedScalar.property.2.symm.trans
        (congrArg (fun a : ℂ ↦ a • (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem)
          (physicalIntegralModel_scalar P s))))
  rw [scalar] at frame
  exact ⟨pull, generic, lift, inj, vac, survives, frame⟩

/-- Integral ideal quotients and their completed universal properties on the
coefficient-field stage, with the prescribed CRT coordinates at a split place. -/
theorem canonicalCMStageOver_splitIdealQuotients
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ) (M : IntermediateField ℚ ℂ) [NumberField M]
    (hM : canonicalCMStageField P s ≤ M)
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {β : 𝓞 P.F} {p₀ p₁ : ℕ}
    (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (hne : p₀ ≠ p₁) (hp_lvl : p = p₀ ∨ p = p₁)
    (hspl₀ : SplitsCompletely (P.E s) p₀) (hspl₁ : SplitsCompletely (P.E s) p₁)
    (hβ_norm : β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F))
    (hβ_cop : Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤)
    (𝔪 : Modulus (P.E s))
    (h𝔪 : 𝔪.ideal = Ideal.span ({algebraMap (𝓞 P.F) (𝓞 (P.E s)) β} : Set (𝓞 (P.E s)))) :
    let G := canonicalCMStageOver P s M hM
    G.HasIntegralIdealQuotients ∧ G.HasIntegralEtaleWildQuotient P s (p := p) β ∧
      G.HasSplitCRTMarking P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪 := by
  let G := canonicalCMStageOver P s M hM
  have dim := (canonicalCMStageOver_powers P s M hM).relativeDimension
  have split : SplitsCompletely (P.E s) p := hp_lvl.elim (fun h ↦ h ▸ hspl₀) (fun h ↦ h ▸ hspl₁)
  have quotients := canonicalCMStageOver_idealQuotients P s M hM
  exact ⟨quotients, G.integralEtaleWildQuotient P s dim β split quotients,
    G.crtWildSpecialization P s dim hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪⟩

end ERH
