import New.Derivatives.Vacuum.GlobalCMModelToTheta
import New.Derivatives.Vacuum.SplitIdealQuotient
import New.Reduction.PhysicalCMIdealQuotients

/-! # The split level quotient on the selected physical model -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CartesianMonoidalCategory New New.Variety NumberField
open New.GeneralLevelSurj New.LevelPrimeJetImage
open scoped Classical MonoidalCategory

namespace ERH.VacuumDescent.CubicalFibreModel

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] (P : Parameters k) (s : ℕ)
variable {p : ℕ} [Fact p.Prime] [PadicPlace p]

/-- One order-linear integral isogeny and its reverse on the selected physical model.
At the specified split place the pullback of that very isogeny is étale, with the
conjugate wild ideal as kernel on every test scheme. -/
theorem physicalIntegralModel_integralEtaleWildQuotient (β : 𝓞 P.F) (split : SplitsCompletely (P.E s) p) :
    let M := physicalIntegralModel P s
    let R := 𝓞 M.F
    let host := M.stage.principal.model M.stage.parallelogram
    let κ := IsLocalRing.ResidueField (embValRing (p := p))
    let b := residueBase M.F.val.toRingHom p
    let A₀ := specialFibre M.F.val.toRingHom host p
    letI : ModuleObj (𝓞 (P.E s)) host.group := M.stage.action
    letI : ModuleObj (𝓞 (P.E s)) A₀ := New.instModuleObjObjOverSchemePullback (A := host.group) b
    let I := levelWildIdeal P s (p := p) β
    let J := starIdeal I
    ∃ (Y : Over (Spec (.of R))) (_ : IsAbelianScheme Y) (_ : ModuleObj (𝓞 (P.E s)) Y)
      (f : host.group ⟶ Y) (r : Y ⟶ host.group),
      IsLinear (R := 𝓞 (P.E s)) f ∧ IsLinear (R := 𝓞 (P.E s)) r ∧ IsIsogeny f ∧ IsIsogeny r ∧
      f ≫ r = J.absNorm • 𝟙 host.group ∧ r ≫ f = J.absNorm • 𝟙 Y ∧
      Etale ((Over.pullback (specMap (algebraMap (𝓞 M.F)
        ((placeOfEmb (ιₚ.comp M.F.val.toRingHom)).adicCompletionIntegers M.F)))).map f).left ∧
      Etale ((Over.pullback (integralBase M.F.val.toRingHom p)).map f).left ∧
      let q := (Over.pullback b).map f
      IsLinear (R := 𝓞 (P.E s)) q ∧ IsIsogeny q ∧ Etale q.left ∧
      Nat.card {x : 𝟙_ (Over (Spec (.of κ))) ⟶ A₀ // x ≫ q = 0} = (starIdeal I).absNorm ∧
      (∀ {T : Over (Spec (.of κ))} (x : T ⟶ A₀), x ≫ q = 0 ↔
        x ∈ Submodule.torsionBySet (𝓞 (P.E s)) (T ⟶ A₀) (starIdeal I)) ∧
      ∀ z : Additive (Multiplicative (𝓞 (P.E s) ⧸ I)) →+ (𝟙_ (Over (Spec (.of κ))) ⟶ A₀),
        Function.Injective z → (∀ d, z d ∈ Submodule.torsionBySet (𝓞 (P.E s)) _ (starIdeal I)) →
        (∀ d, z d ≫ q = 0) ∧ ∀ (L : Type) [Field L] (b : Spec (.of L) ⟶ Spec (.of κ))
          (x : Over.mk b ⟶ A₀), x ≫ q = 0 → ∃ d, x = toUnit _ ≫ z d :=
  let M := physicalIntegralModel P s
  M.stage.toMarkedPrincipalCMStage.integralEtaleWildQuotient P s M.dimension β split

/-- On the chosen physical special fibre the quotient by the conjugate wild
ideal is étale, and injective wild labels in its ideal torsion exhaust every geometric kernel. -/
theorem physicalIntegralModel_etaleWildQuotient (β : 𝓞 P.F) (split : SplitsCompletely (P.E s) p) :
    let M := physicalIntegralModel P s
    let host := M.stage.principal.model M.stage.parallelogram
    let κ := IsLocalRing.ResidueField (embValRing (p := p))
    let A₀ := specialFibre M.F.val.toRingHom host p
    letI : ModuleObj (𝓞 (P.E s)) host.group := M.stage.action
    letI : ModuleObj (𝓞 (P.E s)) A₀ := New.instModuleObjObjOverSchemePullback (A := host.group) (residueBase M.F.val.toRingHom p)
    let I := levelWildIdeal P s (p := p) β
    ∃ (Q : Over (Spec (.of κ))) (_ : IsAbelianScheme Q) (_ : ModuleObj (𝓞 (P.E s)) Q) (q : A₀ ⟶ Q),
      IsLinear (R := 𝓞 (P.E s)) q ∧ IsIsogeny q ∧ Etale q.left ∧
      Nat.card {x : 𝟙_ (Over (Spec (.of κ))) ⟶ A₀ // x ≫ q = 0} = (starIdeal I).absNorm ∧
      (∀ {T : Over (Spec (.of κ))} (x : T ⟶ A₀), x ≫ q = 0 ↔
        x ∈ Submodule.torsionBySet (𝓞 (P.E s)) (T ⟶ A₀) (starIdeal I)) ∧
      ∀ z : Additive (Multiplicative (𝓞 (P.E s) ⧸ I)) →+ (𝟙_ (Over (Spec (.of κ))) ⟶ A₀),
        Function.Injective z → (∀ d, z d ∈ Submodule.torsionBySet (𝓞 (P.E s)) _ (starIdeal I)) →
        (∀ d, z d ≫ q = 0) ∧ ∀ (L : Type) [Field L] (b : Spec (.of L) ⟶ Spec (.of κ))
          (x : Over.mk b ⟶ A₀), x ≫ q = 0 → ∃ d, x = toUnit _ ≫ z d :=
  let M := physicalIntegralModel P s
  M.stage.toMarkedPrincipalCMStage.etaleWildQuotient P s M.dimension β split

/-- Apply the receiver’s level-line construction to the physical étale quotient.
The remaining inputs concern the projective line and carbon-14’s rational labels. -/
theorem physicalIntegralModel_descendedLevelLine_of_labels {β : 𝓞 P.F} {p₀ p₁ : ℕ}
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
    ∀ {J : Type} [Finite J] (V : LineBundle A₀.left J), V.IsProjEmbedding A₀.hom →
      V.picClass = ((host.line.pull (fibreMap σ host p)).pow p).picClass →
      Nontrivial (((placeLine σ host p (p * (if p = p₀ then p₁ else p₀))).pull (fibreToPlace σ host p)).H0 κ) →
      ∀ z : Additive (Multiplicative (𝓞 (P.E s) ⧸ I)) →+ (𝟙_ (Over (Spec (.of κ))) ⟶ A₀),
        Function.Injective z → (∀ d, z d ∈ Submodule.torsionBySet (𝓞 (P.E s)) _ (starIdeal I)) →
        Nonempty (DescendedLevelLine (embValRing (p := p)) (Multiplicative (𝓞 (P.E s) ⧸ I))
          (if p = p₀ then p₁ else p₀)) := by
  let M := physicalIntegralModel P s
  let I := levelWildIdeal P s (p := p) β
  have ne : I ≠ ⊥ := Finset.prod_ne_zero_iff.mpr fun τ _ ↦ (placeOfEmb (ιₚ.comp (Φ τ))).ne_bot
  have : Finite (𝓞 (P.E s) ⧸ I) := Ideal.finiteQuotientOfFreeOfNeBot _ ne
  let : Fintype (𝓞 (P.E s) ⧸ I) := Fintype.ofFinite _
  have split : SplitsCompletely (P.E s) p := hp_lvl.elim (fun h ↦ h ▸ hspl₀) (fun h ↦ h ▸ hspl₁)
  dsimp only
  intro J _ V hV hpow hs z inj mem
  obtain ⟨Q, ab, ord, q, _, isog, et, _, _, exhaust⟩ := physicalIntegralModel_etaleWildQuotient P s β split
  obtain ⟨killed, points⟩ := exhaust z inj mem
  exact ⟨descendedLevelLineOfEtaleQuotient P s M.F.val.toRingHom (M.stage.principal.model M.stage.parallelogram)
    M.stage.parallelogram hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop Q q V hV hpow hs z inj killed
    (fun L _ _ b x hx ↦ points L b x hx)⟩

end ERH.VacuumDescent.CubicalFibreModel

namespace ERH

open VacuumDescent VacuumDescent.CubicalFibreModel

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k]

open New.GeneralLevelSurj in
open scoped TensorProduct in
/-- At a prescribed finite place above a split rational prime, choose its reading once.
The forward isogeny and its kernel algebra are étale over that completion. The same
global algebra represents the kernel after tensoring at every other finite place. -/
theorem canonicalCMStageOver_etaleWildQuotientsAt (P : Parameters k) (s : ℕ)
    (M : IntermediateField ℚ ℂ) [NumberField M] (hM : canonicalCMStageField P s ≤ M)
    (w : FinPlace M) (p : ℕ) [Fact p.Prime] (hw : (p : 𝓞 M) ∈ w.asIdeal)
    (split : SplitsCompletely (P.E s) p) :
    let G := canonicalCMStageOver P s M hM
    ∃ pl : PadicPlace p, letI := pl
      placeOfEmb (ιₚ.comp M.val.toRingHom) = w ∧ ∀ β : 𝓞 P.F,
        let J := starIdeal (levelWildIdeal P s (p := p) β)
        ∃ (Y : Over (Spec (.of (𝓞 M)))) (_ : IsAbelianScheme Y) (_ : ModuleObj (𝓞 (P.E s)) Y)
          (q : G.principal.group ⟶ Y) (r : Y ⟶ G.principal.group),
          G.IsIntegralIdealQuotient J q r ∧
          ((canonicalCMStage P s).toIntegralCMStage P s).HasSignedQuotientDescent
            (G.toIntegralCMStage P s) hM J q r ∧
          let V := w.adicCompletionIntegers M
          let v := specMap (algebraMap (𝓞 M) V)
          let qV := (Over.pullback v).map q
          Etale qV.left ∧ ∃ (B : CommAlgCat (𝓞 M)) (j : specOver (𝓞 M) B ⟶ G.principal.group),
            IsFiniteKernelRing q B j ∧
            Algebra.Etale V (V ⊗[𝓞 M] B) ∧ ∀ u : FinPlace M,
              let U := u.adicCompletionIntegers M
              let b := specMap (algebraMap (𝓞 M) U)
              let C := U ⊗[𝓞 M] B
              ∃ i : specOver U C ⟶ (Over.pullback b).obj G.principal.group,
                IsFiniteKernelRing ((Over.pullback b).map q) (.of U C) i ∧
                Module.Free U C ∧ Module.finrank U C = J.absNorm ∧
                IsPullback i.left (specMap (Algebra.TensorProduct.includeRight : B →ₐ[𝓞 M] C).toRingHom)
                  (pullback.fst G.principal.group.hom b) j.left := by
  intro G
  obtain ⟨pl, compatible⟩ := IntegralCMStage.exists_padicPlace_of_prime p w.asIdeal hw
  let := pl
  have place : placeOfEmb (ιₚ.comp M.val.toRingHom) = w := by
    apply IsDedekindDomain.HeightOneSpectrum.ext
    ext a
    exact (mem_placeOfEmb _ a).trans (compatible a).symm
  refine ⟨pl, place, fun β ↦ ?_⟩
  let I := levelWildIdeal P s (p := p) β
  have nz : I ≠ ⊥ := Finset.prod_ne_zero_iff.mpr fun τ _ ↦ (placeOfEmb (ιₚ.comp (Φ τ))).ne_bot
  obtain ⟨Y, ab, ord, q, r, full⟩ := canonicalCMStageOver_idealQuotients P s M hM (starIdeal I) (starIdeal_ne_bot nz)
  have et := (G.splitIdealQuotient_specialization P s
    (canonicalCMStageOver_powers P s M hM).relativeDimension β split q r full).1
  have completed : Etale ((Over.pullback (specMap (algebraMap (𝓞 M) (w.adicCompletionIntegers M)))).map q).left :=
    place ▸ etale_completed_of_embedded q et
  obtain ⟨B, j, ker, places⟩ := full.completedKernelFamily P s
  obtain ⟨_, _, _, _, _, etaleKernel⟩ := places w
  have descent := ((canonicalCMStage P s).toIntegralCMStage P s).signedQuotientDescent
    (G.toIntegralCMStage P s) (canonicalCMStageOver_signedCompletions P s M hM).1 (starIdeal_ne_bot nz) full
  refine ⟨Y, ab, ord, q, r, full, descent, completed, B, j, ker, etaleKernel completed, fun u ↦ ?_⟩
  obtain ⟨i, represents, free, rank, cart, _⟩ := places u
  exact ⟨i, represents, free, rank, cart⟩

open scoped TensorProduct in
/-- The integral points are on the finite kernel of these signed quotient
maps. Over the prescribed completion the same algebra and map are étale. -/
def HasIntegralWildKernelPoints (P : Parameters k) (s : ℕ)
    (M : IntermediateField ℚ ℂ) [NumberField M] (hM : canonicalCMStageField P s ≤ M)
    {T : IntermediateField ℚ ℂ} (hMT : M ≤ T) (w : FinPlace M) (J : Ideal (𝓞 (P.E s))) : Prop :=
  let G := canonicalCMStageOver P s M hM
  let V := w.adicCompletionIntegers M
  let v := specMap (algebraMap (𝓞 M) V)
  ∃ (Y : Over (Spec (.of (𝓞 M)))) (_ : IsAbelianScheme Y) (_ : ModuleObj (𝓞 (P.E s)) Y)
    (q : G.principal.group ⟶ Y) (r : Y ⟶ G.principal.group),
    G.IsIntegralIdealQuotient J q r ∧
    ((canonicalCMStage P s).toIntegralCMStage P s).HasSignedQuotientDescent
      (G.toIntegralCMStage P s) hM J q r ∧ Etale ((Over.pullback v).map q).left ∧
    ∃ (B : CommAlgCat (𝓞 M)) (j : specOver (𝓞 M) B ⟶ G.principal.group),
      IsFiniteKernelRing q B j ∧ Algebra.Etale V (V ⊗[𝓞 M] B) ∧ IntegralKernelPointsOver hMT q B j ∧
        ∀ [NumberField T] (u : FinPlace T), u.asIdeal.comap (ringOfIntegersIncl hMT) = w.asIdeal →
          let W := u.adicCompletionIntegers T
          let ι := algebraMap (𝓞 T) W
          letI := (ι.comp (ringOfIntegersIncl hMT)).toAlgebra
          letI := G.action
          let X := Submodule.torsionBySet (𝓞 (P.E s))
            (Over.mk (complexBase M.val.toRingHom) ⟶ G.principal.group) J
          ∃ e : W ⊗[𝓞 M] B ≃ₐ[W] (X → W), ∀ x : X, ∃ g : B →+* 𝓞 T,
            g.comp (algebraMap (𝓞 M) B) = ringOfIntegersIncl hMT ∧
            complexBase T.val.toRingHom ≫ specMap g ≫ j.left = x.val.left ∧
            ∀ b : B, e (1 ⊗ₜ[𝓞 M] b) x = ι (g b)

open New.GeneralLevelSurj in
/-- One finite extension of the coefficient field realizes the integral points
of all the wild kernels at this place, simultaneously for every level element. -/
theorem canonicalCMStageOver_integralWildKernelPointsAt (P : Parameters k) (s : ℕ)
    (M : IntermediateField ℚ ℂ) [NumberField M] (hM : canonicalCMStageField P s ≤ M)
    (w : FinPlace M) (p : ℕ) [Fact p.Prime] (hw : (p : 𝓞 M) ∈ w.asIdeal)
    (split : SplitsCompletely (P.E s) p) :
    ∃ pl : PadicPlace p, letI := pl
      placeOfEmb (ιₚ.comp M.val.toRingHom) = w ∧
      ∃ (T : IntermediateField ℚ ℂ) (_ : NumberField T) (hMT : M ≤ T), ∀ β : 𝓞 P.F,
        HasIntegralWildKernelPoints P s M hM hMT w (starIdeal (levelWildIdeal P s (p := p) β)) := by
  classical
  obtain ⟨pl, place, quotients⟩ := canonicalCMStageOver_etaleWildQuotientsAt P s M hM w p hw split
  let := pl
  let D := Set.range (levelDefect P s (p := p))
  let J (d : D) := starIdeal (∏ τ ∈ d.val, (placeOfEmb (p := p) (ιₚ.comp (Φ τ))).asIdeal)
  have one (d : D) : ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (hMF : M ≤ F),
      ∀ (U : IntermediateField ℚ ℂ) (hFU : F ≤ U), HasIntegralWildKernelPoints P s M hM (hMF.trans hFU) w (J d) := by
    obtain ⟨β, hd⟩ := d.property
    obtain ⟨Y, ab, ord, q, r, full, signed, et, B, j, ker, etB, localKernels⟩ := quotients β
    obtain ⟨F, nf, hMF, points⟩ := exists_integralKernelPointField ker
    have same : starIdeal (levelWildIdeal P s (p := p) β) = J d := by
      unfold J levelWildIdeal
      rw [hd]
    rw [← same]
    refine ⟨F, nf, hMF, fun U hFU ↦ ⟨Y, ab, ord, q, r, full, signed, et, B, j, ker,
      etB, points U hFU, fun u above ↦ ?_⟩⟩
    obtain ⟨_, _, free, rank, _⟩ := localKernels w
    have nz : levelWildIdeal P s (p := p) β ≠ ⊥ :=
      Finset.prod_ne_zero_iff.mpr fun τ _ ↦ (placeOfEmb (ιₚ.comp (Φ τ))).ne_bot
    exact full.splitAtPlacesOver P s (starIdeal_ne_bot nz) ker (points U hFU) w u above free rank etB
  choose F nf incl realizes using one
  let T : IntermediateField ℚ ℂ := M ⊔ ⨆ d, F d
  have (d : D) : FiniteDimensional ℚ (F d) := (nf d).to_finiteDimensional
  have : FiniteDimensional ℚ (⨆ d, F d : IntermediateField ℚ ℂ) := IntermediateField.finiteDimensional_iSup_of_finite
  have : FiniteDimensional ℚ T := IntermediateField.finiteDimensional_sup _ _
  refine ⟨pl, place, T, {}, le_sup_left, fun β ↦ ?_⟩
  let d : D := ⟨levelDefect P s (p := p) β, Set.mem_range_self β⟩
  exact realizes d T (le_trans (le_iSup F d) le_sup_right)

open New.GeneralLevelSurj in
/-- All residue-field sections of the wild kernel lift uniquely over the prescribed
completion. The order-linear equivalence is the restriction on the actual stage. -/
theorem canonicalCMStageOver_wildTorsionReductionAt (P : Parameters k) (s : ℕ)
    (M : IntermediateField ℚ ℂ) [NumberField M] (hM : canonicalCMStageField P s ≤ M)
    (w : FinPlace M) (p : ℕ) [Fact p.Prime] (hw : (p : 𝓞 M) ∈ w.asIdeal)
    (split : SplitsCompletely (P.E s) p) :
    ∃ pl : PadicPlace p, letI := pl
      placeOfEmb (ιₚ.comp M.val.toRingHom) = w ∧ ∀ β : 𝓞 P.F,
        (canonicalCMStageOver P s M hM).HasCompletedTorsionReduction P s w
          (starIdeal (levelWildIdeal P s (p := p) β)) := by
  obtain ⟨pl, place, _, _, _, quotients⟩ := canonicalCMStageOver_integralWildKernelPointsAt P s M hM w p hw split
  let := pl
  refine ⟨pl, place, fun β ↦ ?_⟩
  obtain ⟨_, _, _, q, r, full, _, et, _⟩ := quotients β
  exact full.completedTorsionReduction P s w et

end ERH
