import New.Derivatives.Vacuum.CMReciprocityTransport
import New.Derivatives.Vacuum.JointStageRealization
import New.Derivatives.Vacuum.MarkedConjugateExponential
import New.Derivatives.Vacuum.MarkedConjugateSignedLine
import New.Derivatives.Vacuum.MarkedThetaConjugation

/-!
# Bottom-Descent-Free Milne §4 → Milne §3 Cocycle Reduction & Chosen-Frame Composition

1. Connects `ERH.CMReciprocityTransport`'s `Aut(ℂ)` cocycle, unconditional `starRingAut` coset
   halving (`2 ^ [k : ℚ] - 2 → 2 ^ ([k : ℚ] - 1) - 1`), and canonical T10 reflex-Tate `WeilData`
   constructor (`exists_reflex_tate_weilData_on_conjBy`) directly to `carbon-5`'s minimal
   bottom-descent-free `ERH.ConjugateDatum.ExistentialCMThetaConjugation` (`ConjugateDatum.lean:1468`,
   ZERO `(π₀, b₀, q₀)`, ZERO `hnorm₀`/`him₀`/`hW_j`/`hW_α`, ZERO `uniformGaussianRate`) and
   `ERH.ConjugateDatum.eventually_hasOneSidedConjugateDatum_of_existential`.
2. Proves the exact chosen-frame `SignedCharts` / `GeometricFibreChart` composition and cocycle
   laws (`MatchesDivisionCentres`, `translatedLinePhase`, `existsUnique_conjugateTorsionUnit`,
   `existsUnique_conjugateFrameIdele`, `CMTangentMarking.scale`, `erh-22` relative-leg
   `selfDualAddChar` & all-rank `semichar` transport, trace-one basis-Taylor on arbitrary mixed
   conjugate CM types, bottom-descent-free `IsExistentialCosetTransition` &
   `ExistentialCMThetaConjugation` constructors, and two-step geometric composition) for `carbon-30`.
-/

noncomputable section

namespace ERH.CMReciprocityTransport

open New NumberField InfinitePlace Complex Space WeilData stdLattice

section Helpers

open scoped Classical

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

private lemma isRankOneVacuumJetConj_pe
    {P : Parameters k} {s : ℕ} {s₀ : P.Φ s → ℂ} {σ : ℂ ≃+* ℂ}
    (pe : PlaceEmbedding (P.E s))
    (e : P.Φ s ≃ InfinitePlace (WithPlaceEmbedding (P.E s) pe))
    (W : WeilData (WithPlaceEmbedding (P.E s) pe))
    (t : InfinitePlace (WithPlaceEmbedding (P.E s) pe) → ℂ) :
    @ERH.IntrinsicWeil.IsRankOneVacuumJetConj k _ _ _ P s s₀ σ pe.Φ pe.mk_Φ e W t ↔
      ∃ F_tgt : @𝒮 (WithPlaceEmbedding (P.E s) pe) _ _ W Unit _ _ 1 (stdSpace _ Unit),
        F_tgt ∈ @Space.finitePart (WithPlaceEmbedding (P.E s) pe) _ _ W Unit _ _ 1 (stdSpace _ Unit) ∧
        ∀ x : Unit → 𝔸f (P.E s),
          @Space.IsJetConjugateToPi (P.E s) _ _ _ Unit _ _ 1 (stdSpace (P.E s) Unit)
            (WithPlaceEmbedding (P.E s) pe) _ _ W (stdSpace _ Unit) (σ : ℂ →+* ℂ) e s₀ t
            ((stdSpace (P.E s) Unit).ϱ (finVec x) (stdSpace (P.E s) Unit).vacElem)
            (@Space.ϱ (WithPlaceEmbedding (P.E s) pe) _ _ W Unit _ _ 1 (stdSpace _ Unit)
              (@finVec (WithPlaceEmbedding (P.E s) pe) _ _ W Unit x) F_tgt) := by
  rcases pe with ⟨Φ', hmk'⟩
  rfl

end Helpers

section ExistentialCocycle

open scoped Classical

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- **Bottom-descent-free Leg-1 coset transition** for `σ₀ : ℂ ≃+* ℂ` on `P.E s`:
requires ONLY `(W₀, t₀)` matching `selfDualAddChar`, rank-1 `semichar`, `t₀ w ≠ 0`, and
`IsRankOneVacuumJetConj` (ZERO `(π₀, b₀, q₀)`!). -/
def IsExistentialCosetTransition
    (P : Parameters k) (s : ℕ) (s₀ : P.Φ s → ℂ)
    (σ₀ : ℂ ≃+* ℂ)
    (W₀ : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding))
    (t₀ : InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding) → ℂ) :
    Prop :=
  let E₀ := WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding
  (∀ z : 𝔸f (P.E s),
    σ₀ (stdLattice.selfDualAddChar (P.E s) z) = @stdLattice.selfDualAddChar E₀ _ _ W₀ z) ∧
  (∀ z : 𝔸f (P.E s), z ∈ Ô (P.E s) →
    σ₀ (stdLattice.semichar (E := P.E s) (fun _ : Unit ↦ z)) =
      @stdLattice.semichar E₀ Unit _ _ W₀ _ (fun _ : Unit ↦ z)) ∧
  (∀ w : InfinitePlace E₀, t₀ w ≠ 0) ∧
  @ERH.IntrinsicWeil.IsRankOneVacuumJetConj k _ _ _ P s s₀ σ₀
    (CMType.conjBy σ₀).toPlaceEmbedding.Φ (CMType.conjBy σ₀).toPlaceEmbedding.mk_Φ
    (placeEquivOfRingEquiv (P.E s) σ₀) W₀ t₀

/-- Every `IsPrincipalCosetTransition` immediately yields an `IsExistentialCosetTransition`. -/
lemma IsPrincipalCosetTransition.toExistential
    {P : Parameters k} {s : ℕ} {s₀ : P.Φ s → ℂ} {σ₀ : ℂ ≃+* ℂ}
    {π₀ : P.Fˣ} {b₀ : (𝔸f P.F)ˣ} {q₀ : (P.E s)ˣ}
    {W₀ : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding)}
    {t₀ : InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding) → ℂ}
    (h : IsPrincipalCosetTransition P s s₀ σ₀ π₀ b₀ q₀ W₀ t₀) :
    IsExistentialCosetTransition P s s₀ σ₀ W₀ t₀ :=
  ⟨selfDualAddChar_eq_of_principalStageFrame P s σ₀ (inferInstance : WeilData (P.E s)) W₀ h.1 h.2.1 h.2.2.1,
    h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- **Unconditional Leg-1 existential coset transition for `σ₀ = 1`.** -/
theorem exists_existentialCosetTransition_one
    (P : Parameters k) (s : ℕ) {s₀ : P.Φ s → ℂ} (hs₀ : ∀ u : P.Φ s, s₀ u ≠ 0) :
    ∃ (W₀ : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy (1 : ℂ ≃+* ℂ)).toPlaceEmbedding))
      (t₀ : InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy (1 : ℂ ≃+* ℂ)).toPlaceEmbedding) → ℂ),
      IsExistentialCosetTransition P s s₀ 1 W₀ t₀ := by
  obtain ⟨_, _, _, W₀, t₀, h⟩ := exists_principalCosetTransition_one P s hs₀
  exact ⟨W₀, t₀, h.toExistential⟩

/-- **Unconditional Leg-1 existential coset transition for `σ₀ = starRingAut`.** -/
theorem exists_existentialCosetTransition_starRingAut
    (P : Parameters k) (s : ℕ) {s₀ : P.Φ s → ℂ} (hs₀ : ∀ u : P.Φ s, s₀ u ≠ 0) :
    ∃ (W₀ : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy starRingAut).toPlaceEmbedding))
      (t₀ : InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy starRingAut).toPlaceEmbedding) → ℂ),
      IsExistentialCosetTransition P s s₀ starRingAut W₀ t₀ := by
  obtain ⟨_, _, _, W₀, t₀, h⟩ := exists_principalCosetTransition_starRingAut P s hs₀
  exact ⟨W₀, t₀, h.toExistential⟩

/-- **General bottom-descent-free two-step composition of `IsExistentialCosetTransition`:** -/
theorem exists_existentialCosetTransition_comp
    (P : Parameters k) (s : ℕ) {s₀ : P.Φ s → ℂ} (hs₀ : ∀ u : P.Φ s, s₀ u ≠ 0)
    (σ₁ σ₂ : ℂ ≃+* ℂ)
    (W₁ : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₁).toPlaceEmbedding))
    (t₁ : InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₁).toPlaceEmbedding) → ℂ)
    (hleg1 : IsExistentialCosetTransition P s s₀ σ₁ W₁ t₁)
    (W₂ : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy (σ₂ * σ₁)).toPlaceEmbedding))
    (hsd₂ : ∀ z : 𝔸f (P.E s),
      σ₂ (@stdLattice.selfDualAddChar (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₁).toPlaceEmbedding) _ _ W₁ z) =
        @stdLattice.selfDualAddChar (WithPlaceEmbedding (P.E s) (CMType.conjBy (σ₂ * σ₁)).toPlaceEmbedding) _ _ W₂ z)
    (hsemi₂ : ∀ z : 𝔸f (P.E s), z ∈ Ô (P.E s) →
      σ₂ (@stdLattice.semichar (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₁).toPlaceEmbedding)
          Unit _ _ W₁ _ (fun _ : Unit ↦ z)) =
        @stdLattice.semichar (WithPlaceEmbedding (P.E s) (CMType.conjBy (σ₂ * σ₁)).toPlaceEmbedding)
          Unit _ _ W₂ _ (fun _ : Unit ↦ z))
    {t₂ : InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy (σ₂ * σ₁)).toPlaceEmbedding) → ℂ}
    (ht₂ : ∀ w, t₂ w ≠ 0)
    {F₂ : @𝒮 (WithPlaceEmbedding (P.E s) (CMType.conjBy (σ₂ * σ₁)).toPlaceEmbedding)
      _ _ W₂ Unit _ _ 1 (stdSpace (WithPlaceEmbedding (P.E s) (CMType.conjBy (σ₂ * σ₁)).toPlaceEmbedding) Unit)}
    (hF₂ : F₂ ∈ @Space.finitePart (WithPlaceEmbedding (P.E s) (CMType.conjBy (σ₂ * σ₁)).toPlaceEmbedding)
      _ _ W₂ Unit _ _ 1 (stdSpace (WithPlaceEmbedding (P.E s) (CMType.conjBy (σ₂ * σ₁)).toPlaceEmbedding) Unit))
    (hJ₂ :
      let E₁ := WithPlaceEmbedding (P.E s) (CMType.conjBy σ₁).toPlaceEmbedding
      let E₂ := WithPlaceEmbedding (P.E s) (CMType.conjBy (σ₂ * σ₁)).toPlaceEmbedding
      ∀ x : Unit → 𝔸f (P.E s),
        @Space.IsJetConjugateToPi E₁ _ _ W₁ Unit _ _ 1 (stdSpace E₁ Unit)
          E₂ _ _ W₂ (stdSpace E₂ Unit) (σ₂ : ℂ →+* ℂ)
          (reindexPlaceEquiv (CMType.conjBy (σ₂ * σ₁)).toPlaceEmbedding (placeEquivOfRingEquiv E₁ σ₂)) t₁ t₂
          (@Space.ϱ E₁ _ _ W₁ Unit _ _ 1 (stdSpace E₁ Unit) (@finVec E₁ _ _ W₁ Unit x)
            (@Space.vacElem E₁ _ _ W₁ Unit _ _ 1 (stdSpace E₁ Unit)))
          (@Space.ϱ E₂ _ _ W₂ Unit _ _ 1 (stdSpace E₂ Unit) (@finVec E₂ _ _ W₂ Unit x) F₂)) :
    IsExistentialCosetTransition P s s₀ (σ₂ * σ₁) W₂ t₂ := by
  let E₁ := WithPlaceEmbedding (P.E s) (CMType.conjBy σ₁).toPlaceEmbedding
  let E₂ := WithPlaceEmbedding (P.E s) (CMType.conjBy (σ₂ * σ₁)).toPlaceEmbedding
  let e₁ : P.Φ s ≃ InfinitePlace E₁ := placeEquivOfRingEquiv (P.E s) σ₁
  let e₂ : InfinitePlace E₁ ≃ InfinitePlace E₂ :=
    reindexPlaceEquiv (CMType.conjBy (σ₂ * σ₁)).toPlaceEmbedding (placeEquivOfRingEquiv E₁ σ₂)
  obtain ⟨hsd₁, hsemi₁, ht₁, hJ₁_raw⟩ := hleg1
  obtain ⟨F₁, hF₁, hJ₁⟩ := (isRankOneVacuumJetConj_pe (CMType.conjBy σ₁).toPlaceEmbedding e₁ W₁ t₁).1 hJ₁_raw
  have hsd_c (z : 𝔸f (P.E s)) :
      (σ₂ * σ₁ : ℂ ≃+* ℂ) (stdLattice.selfDualAddChar (P.E s) z) = @stdLattice.selfDualAddChar E₂ _ _ W₂ z := by
    change σ₂ (σ₁ (stdLattice.selfDualAddChar (P.E s) z)) = _
    rw [hsd₁ z, hsd₂ z]
  have hsemi_c (z : 𝔸f (P.E s)) (hz : z ∈ Ô (P.E s)) :
      (σ₂ * σ₁ : ℂ ≃+* ℂ) (stdLattice.semichar (E := P.E s) (fun _ : Unit ↦ z)) =
        @stdLattice.semichar E₂ Unit _ _ W₂ _ (fun _ : Unit ↦ z) := by
    change σ₂ (σ₁ (stdLattice.semichar (E := P.E s) (fun _ : Unit ↦ z))) = _
    rw [hsemi₁ z hz, hsemi₂ z hz]
  obtain ⟨F_comp, hF_comp, hJ_comp⟩ :=
    exists_rankOne_vacuum_comp_pe (CMType.conjBy σ₁).toPlaceEmbedding
      (CMType.conjBy (σ₂ * σ₁)).toPlaceEmbedding W₁ W₂ (e₁ := e₁) (e₂ := e₂)
      (e₁₂ := placeEquivOfRingEquiv (P.E s) (σ₂ * σ₁))
      (fun u ↦ (reindexPlaceEquiv_apply _ _ _).trans (placeEquivOfRingEquiv_mul (E := P.E s) σ₁ σ₂ u))
      hs₀ ht₁ ht₂ hsd₁ hsd₂ hsemi₁ hsemi₂ hF₁ hJ₁ hF₂ hJ₂
  exact ⟨hsd_c, hsemi_c, ht₂,
    (isRankOneVacuumJetConj_pe (CMType.conjBy (σ₂ * σ₁)).toPlaceEmbedding
      (placeEquivOfRingEquiv (P.E s) (σ₂ * σ₁)) W₂ t₂).2 ⟨F_comp, hF_comp, hJ_comp⟩⟩

/-- **Unconditional `starRingAut` left-multiplication on ANY `IsExistentialCosetTransition`:** -/
theorem exists_existentialCosetTransition_starRingAut_mul
    (P : Parameters k) (s : ℕ) {s₀ : P.Φ s → ℂ} (hs₀ : ∀ u : P.Φ s, s₀ u ≠ 0)
    (σ₀ : ℂ ≃+* ℂ)
    (W₀ : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding))
    (t₀ : InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding) → ℂ)
    (hleg1 : IsExistentialCosetTransition P s s₀ σ₀ W₀ t₀) :
    ∃ (W₁ : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy (starRingAut * σ₀)).toPlaceEmbedding))
      (t₁ : InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy (starRingAut * σ₀)).toPlaceEmbedding) → ℂ),
      IsExistentialCosetTransition P s s₀ (starRingAut * σ₀) W₁ t₁ := by
  let pe₁ := (CMType.conjBy (E := P.E s) σ₀).toPlaceEmbedding
  let pe₂ := (CMType.conjBy (E := P.E s) (starRingAut * σ₀)).toPlaceEmbedding
  let e₁ : P.Φ s ≃ InfinitePlace (WithPlaceEmbedding (P.E s) pe₁) := placeEquivOfRingEquiv (P.E s) σ₀
  let e₁₂ : P.Φ s ≃ InfinitePlace (WithPlaceEmbedding (P.E s) pe₂) :=
    placeEquivOfRingEquiv (P.E s) (starRingAut * σ₀)
  obtain ⟨hsd₁, hsemi₁, ht₁, hJ₁_raw⟩ := hleg1
  obtain ⟨F₁, hF₁, hJ₁⟩ := (isRankOneVacuumJetConj_pe pe₁ e₁ W₀ t₀).1 hJ₁_raw
  obtain ⟨-, W₂, t₂, F₁₂, -, -, -, hsd_c, hsemi_c, ht₂, hF₁₂, hJ₁₂⟩ :=
    exists_starRingAut_comp_pe pe₁ pe₂ (conjBy_mul σ₀ starRingAut).symm W₀
      (e₁ := e₁) (e₁₂ := e₁₂) (fun u ↦ placeEquivOfRingEquiv_mul (E := P.E s) σ₀ starRingAut u)
      hs₀ ht₁ hsd₁ hsemi₁ hF₁ hJ₁
  exact ⟨W₂, t₂, ⟨hsd_c, hsemi_c, ht₂,
    (isRankOneVacuumJetConj_pe pe₂ e₁₂ W₂ t₂).2 ⟨F₁₂, hF₁₂, hJ₁₂⟩⟩⟩

private lemma existential_of_pe_eq
    (P : Parameters k) (s : ℕ) (s₀ : P.Φ s → ℂ)
    (F : IntermediateField ℚ ℂ) [NumberField F] (μ_emb : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    (σ : ℂ ≃+* ℂ) (pe : PlaceEmbedding (P.E s))
    (hpe : pe = (CMType.conjBy (E := P.E s) σ).toPlaceEmbedding)
    (e : P.Φ s ≃ InfinitePlace (WithPlaceEmbedding (P.E s) pe))
    (he : ∀ u : P.Φ s, e u = placeEquivOfRingEquiv (P.E s) σ u)
    (W : WeilData (WithPlaceEmbedding (P.E s) pe))
    (hsd : ∀ z : 𝔸f (P.E s),
      σ (stdLattice.selfDualAddChar (P.E s) z) =
        @stdLattice.selfDualAddChar (WithPlaceEmbedding (P.E s) pe) _ _ W z)
    (hsemi : ∀ z : 𝔸f (P.E s), z ∈ Ô (P.E s) →
      σ (stdLattice.semichar (E := P.E s) (fun _ : Unit ↦ z)) =
        @stdLattice.semichar (WithPlaceEmbedding (P.E s) pe) Unit _ _ W _ (fun _ : Unit ↦ z))
    {t : InfinitePlace (WithPlaceEmbedding (P.E s) pe) → ℂ}
    (ht : ∀ w, t w ≠ 0)
    (hμ : ∀ u : P.Φ s, Real.log (‖t (e u)‖ ^ 2) =
      μ_emb (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom u)
    (hJ : ∃ F_tgt : @𝒮 (WithPlaceEmbedding (P.E s) pe) _ _ W Unit _ _ 1 (stdSpace _ Unit),
      F_tgt ∈ @Space.finitePart (WithPlaceEmbedding (P.E s) pe) _ _ W Unit _ _ 1 (stdSpace _ Unit) ∧
      ∀ x : Unit → 𝔸f (P.E s),
        @Space.IsJetConjugateToPi (P.E s) _ _ _ Unit _ _ 1 (stdSpace (P.E s) Unit)
          (WithPlaceEmbedding (P.E s) pe) _ _ W (stdSpace _ Unit) (σ : ℂ →+* ℂ) e s₀ t
          ((stdSpace (P.E s) Unit).ϱ (finVec x) (stdSpace (P.E s) Unit).vacElem)
          (@Space.ϱ (WithPlaceEmbedding (P.E s) pe) _ _ W Unit _ _ 1 (stdSpace _ Unit)
            (@finVec (WithPlaceEmbedding (P.E s) pe) _ _ W Unit x) F_tgt)) :
    let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
    let e' : P.Φ s ≃ InfinitePlace E' := placeEquivOfRingEquiv (P.E s) σ
    ∃ (W' : WeilData E') (t' : InfinitePlace E' → ℂ),
      (∀ z : 𝔸f (P.E s),
        σ (stdLattice.selfDualAddChar (P.E s) z) = @stdLattice.selfDualAddChar E' _ _ W' z) ∧
      (∀ z : 𝔸f (P.E s), z ∈ Ô (P.E s) →
        σ (stdLattice.semichar (E := P.E s) (fun _ : Unit ↦ z)) =
          @stdLattice.semichar E' Unit _ _ W' _ (fun _ : Unit ↦ z)) ∧
      (∀ w, t' w ≠ 0) ∧
      (∀ τ : P.Φ s, Real.log (‖t' (e' τ)‖ ^ 2) =
        μ_emb (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom τ) ∧
      @ERH.IntrinsicWeil.IsRankOneVacuumJetConj k _ _ _ P s s₀ σ
        (CMType.conjBy σ).toPlaceEmbedding.Φ (CMType.conjBy σ).toPlaceEmbedding.mk_Φ e' W' t' := by
  subst hpe
  have he_eq : e = placeEquivOfRingEquiv (P.E s) σ := Equiv.ext he
  subst he_eq
  exact ⟨W, t, hsd, hsemi, ht, hμ,
    (isRankOneVacuumJetConj_pe (CMType.conjBy σ).toPlaceEmbedding
      (placeEquivOfRingEquiv (P.E s) σ) W t).2 hJ⟩

/-- **Bottom-descent-free halved Milne §4 → Milne §3 reduction for
`ERH.ConjugateDatum.ExistentialCMThetaConjugation`** (ZERO `(π₀, b₀, q₀)`, ZERO bottom-field
descent, `2 ^ ([k : ℚ] - 1) - 1` aligned bottom-CM-type cosets: `0` for `k = ℚ`, `1` for real
quadratic `k`!): -/
theorem existentialCMThetaConjugation_of_reflexFixing_and_alignedBottomCosets
    {P : Parameters k} {s : ℕ} {s₀ : P.Φ s → ℂ} (hs₀ : ∀ u : P.Φ s, s₀ u ≠ 0)
    {F : IntermediateField ℚ ℂ} [NumberField F]
    {μ_emb : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ}
    (σ_aligned : P.BottomCMType → (ℂ ≃+* ℂ))
    (hσ_one : σ_aligned P.vacuumBottomCMType = 1)
    (hσ_aligned : ∀ Φ : P.BottomCMType, IsAlignedAtBase P Φ → bottomCMTypeOfAut P (σ_aligned Φ) = Φ)
    (h_coset : ∀ Φ : P.BottomCMType,
      IsAlignedAtBase P Φ → Φ ≠ P.vacuumBottomCMType →
      ∃ (W₀ : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy (σ_aligned Φ)).toPlaceEmbedding))
        (t₀ : InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy (σ_aligned Φ)).toPlaceEmbedding) → ℂ),
        IsExistentialCosetTransition P s s₀ (σ_aligned Φ) W₀ t₀)
    (h_milne3 : ∀ (Φ : P.BottomCMType) (τ : ℂ ≃+* ℂ),
      let σ₀ := if IsAlignedAtBase P Φ then σ_aligned Φ else starRingAut * σ_aligned (conjBottomCMType P Φ)
      let E₀ := WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding
      let e₀ : P.Φ s ≃ InfinitePlace E₀ := placeEquivOfRingEquiv (P.E s) σ₀
      let e_τ : InfinitePlace E₀ ≃ InfinitePlace E₀ := placeEquivOfRingEquiv E₀ τ
      (∀ x : CMType.reflexField E₀, τ (x.val : ℂ) = (x.val : ℂ)) →
        ∀ (W₀ : WeilData E₀) (t₀ : InfinitePlace E₀ → ℂ),
          IsExistentialCosetTransition P s s₀ σ₀ W₀ t₀ →
          ∃ (W_τ : WeilData E₀) (t : InfinitePlace E₀ → ℂ)
            (F_τ : @𝒮 E₀ _ _ W_τ Unit _ _ 1 (stdSpace E₀ Unit)),
            (∀ z : 𝔸f (P.E s),
              τ (@stdLattice.selfDualAddChar E₀ _ _ W₀ z) = @stdLattice.selfDualAddChar E₀ _ _ W_τ z) ∧
            (∀ z : 𝔸f (P.E s), z ∈ Ô (P.E s) →
              τ (@stdLattice.semichar E₀ Unit _ _ W₀ _ (fun _ : Unit ↦ z)) =
                @stdLattice.semichar E₀ Unit _ _ W_τ _ (fun _ : Unit ↦ z)) ∧
            (∀ w : InfinitePlace E₀, t w ≠ 0) ∧
            (∀ u : P.Φ s, Real.log (‖t (e_τ (e₀ u))‖ ^ 2) =
              μ_emb ((τ * σ₀ : ℂ ≃+* ℂ).toRingHom.comp F.val.toRingHom).toRatAlgHom u) ∧
            (letI := W_τ; F_τ ∈ (stdSpace E₀ Unit).finitePart) ∧
            (∀ x : Unit → 𝔸f E₀,
              @Space.IsJetConjugateToPi E₀ _ _ W₀ Unit _ _ 1 (stdSpace E₀ Unit)
                E₀ _ _ W_τ (stdSpace E₀ Unit) (τ : ℂ →+* ℂ) e_τ t₀ t
                (@Space.ϱ E₀ _ _ W₀ Unit _ _ 1 (stdSpace E₀ Unit) (@finVec E₀ _ _ W₀ Unit x)
                  (@Space.vacElem E₀ _ _ W₀ Unit _ _ 1 (stdSpace E₀ Unit)))
                (@Space.ϱ E₀ _ _ W_τ Unit _ _ 1 (stdSpace E₀ Unit) (@finVec E₀ _ _ W_τ Unit x) F_τ))) :
    ERH.ConjugateDatum.ExistentialCMThetaConjugation P s s₀ F μ_emb := by
  let σ_rep : P.BottomCMType → (ℂ ≃+* ℂ) := fun Φ ↦
    if IsAlignedAtBase P Φ then σ_aligned Φ else starRingAut * σ_aligned (conjBottomCMType P Φ)
  have hσ_rep_all (Φ : P.BottomCMType) : bottomCMTypeOfAut P (σ_rep Φ) = Φ := by
    by_cases hA : IsAlignedAtBase P Φ
    · simp only [σ_rep, ite_eq_left hA]
      exact hσ_aligned Φ hA
    · simp only [σ_rep, ite_eq_right hA]
      have hAc : IsAlignedAtBase P (conjBottomCMType P Φ) :=
        (isAlignedAtBase_conjBottomCMType_iff P Φ).2 hA
      rw [bottomCMTypeOfAut_starRingAut_mul, hσ_aligned _ hAc, conjBottomCMType_involutive]
  have h_aligned_all (Φ : P.BottomCMType) (hA : IsAlignedAtBase P Φ) :
      ∃ (W₀ : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy (σ_aligned Φ)).toPlaceEmbedding))
        (t₀ : InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy (σ_aligned Φ)).toPlaceEmbedding) → ℂ),
        IsExistentialCosetTransition P s s₀ (σ_aligned Φ) W₀ t₀ := by
    by_cases hv : Φ = P.vacuumBottomCMType
    · subst hv; rw [hσ_one]; exact exists_existentialCosetTransition_one P s hs₀
    · exact h_coset Φ hA hv
  have h_all_cosets (Φ : P.BottomCMType) :
      ∃ (W₀ : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy (σ_rep Φ)).toPlaceEmbedding))
        (t₀ : InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy (σ_rep Φ)).toPlaceEmbedding) → ℂ),
        IsExistentialCosetTransition P s s₀ (σ_rep Φ) W₀ t₀ := by
    by_cases hA : IsAlignedAtBase P Φ
    · have h_eq : σ_rep Φ = σ_aligned Φ := ite_eq_left hA
      rw [h_eq]; exact h_aligned_all Φ hA
    · have h_eq : σ_rep Φ = starRingAut * σ_aligned (conjBottomCMType P Φ) := ite_eq_right hA
      rw [h_eq]
      have hAc : IsAlignedAtBase P (conjBottomCMType P Φ) :=
        (isAlignedAtBase_conjBottomCMType_iff P Φ).2 hA
      obtain ⟨W₀, t₀, hleg⟩ := h_aligned_all (conjBottomCMType P Φ) hAc
      exact exists_existentialCosetTransition_starRingAut_mul P s hs₀ _ W₀ t₀ hleg
  intro σ
  let Φ_bot : P.BottomCMType := bottomCMTypeOfAut P σ
  let σ₀ : ℂ ≃+* ℂ := σ_rep Φ_bot
  let τ : ℂ ≃+* ℂ := σ * σ₀⁻¹
  have hσ_eq : τ * σ₀ = σ := by simp [τ]
  have hpe_eq : (CMType.conjBy (E := P.E s) σ).toPlaceEmbedding =
      (CMType.conjBy (E := P.E s) σ₀).toPlaceEmbedding :=
    (conjBy_toPlaceEmbedding_eq_iff_bottomCMTypeOfAut_eq P s σ σ₀).2 (hσ_rep_all Φ_bot).symm
  let E₀ := WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding
  let e₀ : P.Φ s ≃ InfinitePlace E₀ := placeEquivOfRingEquiv (P.E s) σ₀
  let e_τ : InfinitePlace E₀ ≃ InfinitePlace E₀ := placeEquivOfRingEquiv E₀ τ
  have hτ_pres : (CMType.conjBy (E := E₀) τ).toPlaceEmbedding = (CMType.conjBy (E := P.E s) σ₀).toPlaceEmbedding :=
    conjBy_mul_inv_eq_self hpe_eq
  have hτ_fix : ∀ x : CMType.reflexField E₀, τ (x.val : ℂ) = (x.val : ℂ) :=
    (conjBy_toPlaceEmbedding_eq_self_iff_fixes_reflexField τ).1 hτ_pres
  obtain ⟨W₀, t₀, hleg1⟩ := h_all_cosets Φ_bot
  obtain ⟨W_τ, t, F_τ, hsd_τ, hsemi_τ, ht, hμ_τ, hF_τ, hJ_τ⟩ :=
    h_milne3 Φ_bot τ hτ_fix W₀ t₀ hleg1
  obtain ⟨hsd₀, hsemi₀, ht₀, hJ₀_raw⟩ := hleg1
  have hsd_c (z : 𝔸f (P.E s)) :
      σ (stdLattice.selfDualAddChar (P.E s) z) = @stdLattice.selfDualAddChar E₀ _ _ W_τ z := by
    rw [← hσ_eq]; change τ (σ₀ (stdLattice.selfDualAddChar (P.E s) z)) = _; rw [hsd₀ z, hsd_τ z]
  have hsemi_c (z : 𝔸f (P.E s)) (hz : z ∈ Ô (P.E s)) :
      σ (stdLattice.semichar (E := P.E s) (fun _ : Unit ↦ z)) =
        @stdLattice.semichar E₀ Unit _ _ W_τ _ (fun _ : Unit ↦ z) := by
    rw [← hσ_eq]; change τ (σ₀ (stdLattice.semichar (E := P.E s) (fun _ : Unit ↦ z))) = _
    rw [hsemi₀ z hz, hsemi_τ z hz]
  obtain ⟨F₀, hF₀, hJ₀⟩ := (isRankOneVacuumJetConj_pe (CMType.conjBy σ₀).toPlaceEmbedding e₀ W₀ t₀).1 hJ₀_raw
  have hJ_comp := exists_rankOne_vacuum_comp_pe (CMType.conjBy σ₀).toPlaceEmbedding
    (CMType.conjBy σ₀).toPlaceEmbedding W₀ W_τ (e₁ := e₀) (e₂ := e_τ)
    (e₁₂ := e₀.trans e_τ) (fun _ ↦ rfl)
    hs₀ ht₀ ht hsd₀ hsd_τ hsemi₀ hsemi_τ hF₀ hJ₀ (mem_finitePart_of_letI W_τ hF_τ) hJ_τ
  rw [hσ_eq] at hJ_comp hμ_τ
  exact existential_of_pe_eq P s s₀ F μ_emb σ (CMType.conjBy σ₀).toPlaceEmbedding hpe_eq.symm
    (e₀.trans e_τ) (fun u ↦ (placeEquivOfRingEquiv_mul (E := P.E s) σ₀ τ u).trans (by rw [hσ_eq]))
    W_τ hsd_c hsemi_c ht hμ_τ hJ_comp

/-- **T10-connected bottom-descent-free halved Milne §4 → Milne §3 reduction for
`ERH.ConjugateDatum.ExistentialCMThetaConjugation`** (automatically supplies canonical T10
`W_tate` via `exists_reflex_tate_weilData_on_conjBy` on every reflex-fixing leg, ZERO `(π₀, b₀, q₀)`,
and ONLY `2 ^ ([k : ℚ] - 1) - 1` aligned bottom-CM-type cosets!): -/
theorem existentialCMThetaConjugation_of_tateReflex_and_alignedBottomCosets
    {P : Parameters k} {s : ℕ} [Algebra (P.E s) Ω]
    {s₀ : P.Φ s → ℂ} (hs₀ : ∀ u : P.Φ s, s₀ u ≠ 0)
    {F : IntermediateField ℚ ℂ} [NumberField F]
    {μ_emb : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ}
    (σ_aligned : P.BottomCMType → (ℂ ≃+* ℂ))
    (hσ_one : σ_aligned P.vacuumBottomCMType = 1)
    (hσ_aligned : ∀ Φ : P.BottomCMType, IsAlignedAtBase P Φ → bottomCMTypeOfAut P (σ_aligned Φ) = Φ)
    (b_emb : ∀ Φ : P.BottomCMType,
      let σ₀ := if IsAlignedAtBase P Φ then σ_aligned Φ else starRingAut * σ_aligned (conjBottomCMType P Φ)
      let E₀ := WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding
      E₀ →ₐ[ℚ] galoisClosureC E₀)
    (h_coset : ∀ Φ : P.BottomCMType,
      IsAlignedAtBase P Φ → Φ ≠ P.vacuumBottomCMType →
      ∃ (W₀ : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy (σ_aligned Φ)).toPlaceEmbedding))
        (t₀ : InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy (σ_aligned Φ)).toPlaceEmbedding) → ℂ),
        IsExistentialCosetTransition P s s₀ (σ_aligned Φ) W₀ t₀)
    (h_milne3 : ∀ (Φ : P.BottomCMType) (τ : ℂ ≃+* ℂ),
      let σ₀ := if IsAlignedAtBase P Φ then σ_aligned Φ else starRingAut * σ_aligned (conjBottomCMType P Φ)
      let E₀ := WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding
      let e₀ : P.Φ s ≃ InfinitePlace E₀ := placeEquivOfRingEquiv (P.E s) σ₀
      let e_τ : InfinitePlace E₀ ≃ InfinitePlace E₀ := placeEquivOfRingEquiv E₀ τ
      (hτ : ∀ x : CMType.reflexField E₀, τ (x.val : ℂ) = (x.val : ℂ)) →
        ∀ (W₀ : WeilData E₀) (t₀ : InfinitePlace E₀ → ℂ),
          IsExistentialCosetTransition P s s₀ σ₀ W₀ t₀ →
          ∀ (a : (𝔸f (CMType.reflexField E₀))ˣ) (q_τ : ℚˣ) (c_τ : E₀ˣ) (m_τ : ℕ)
            (W_tate : WeilData E₀),
            letI : Algebra E₀ Ω := ‹Algebra (P.E s) Ω›
            let f_norm : (𝔸f E₀)ˣ := principalIdele c_τ * a.map (CMType.reflexFiniteNorm E₀ (b_emb Φ))
            (letI : Algebra (CMType.reflexField E₀) Ω := CMType.tateReflexAlgebra E₀;
              artinMap Gal(Ω / CMType.reflexField E₀) a = CMType.tateRestrictReflex E₀ τ hτ) →
            0 < q_τ.val →
            m_τ % 4 = 1 →
            artinMap Gal(Ω / E₀) f_norm = CMType.tateHalfTransfer E₀ (CMType.tateRestrict τ) →
            (q_τ.val : E₀) * (c_τ.val * star c_τ.val) = (m_τ : E₀) →
            @WeilData.j E₀ _ _ W_tate = (m_τ : E₀)⁻¹ * @WeilData.j E₀ _ _ W₀ →
            @WeilData.α E₀ _ _ W_tate = f_norm * @WeilData.α E₀ _ _ W₀ →
            (∀ z : 𝔸f E₀,
              τ (@stdLattice.selfDualAddChar E₀ _ _ W₀ z) = @stdLattice.selfDualAddChar E₀ _ _ W_tate z) →
            (∀ {n : Type} [Fintype n] (x : n → 𝔸f E₀), x ∈ stdLattice E₀ n →
              τ (@stdLattice.semichar E₀ n _ _ W₀ _ x) = @stdLattice.semichar E₀ n _ _ W_tate _ x) →
            ∃ (t : InfinitePlace E₀ → ℂ)
              (F_τ : @𝒮 E₀ _ _ W_tate Unit _ _ 1 (stdSpace E₀ Unit)),
              (∀ w : InfinitePlace E₀, t w ≠ 0) ∧
              (∀ u : P.Φ s, Real.log (‖t (e_τ (e₀ u))‖ ^ 2) =
                μ_emb ((τ * σ₀ : ℂ ≃+* ℂ).toRingHom.comp F.val.toRingHom).toRatAlgHom u) ∧
              (letI := W_tate; F_τ ∈ (stdSpace E₀ Unit).finitePart) ∧
              (∀ x : Unit → 𝔸f E₀,
                @Space.IsJetConjugateToPi E₀ _ _ W₀ Unit _ _ 1 (stdSpace E₀ Unit)
                  E₀ _ _ W_tate (stdSpace E₀ Unit) (τ : ℂ →+* ℂ) e_τ t₀ t
                  (@Space.ϱ E₀ _ _ W₀ Unit _ _ 1 (stdSpace E₀ Unit) (@finVec E₀ _ _ W₀ Unit x)
                    (@Space.vacElem E₀ _ _ W₀ Unit _ _ 1 (stdSpace E₀ Unit)))
                  (@Space.ϱ E₀ _ _ W_tate Unit _ _ 1 (stdSpace E₀ Unit) (@finVec E₀ _ _ W_tate Unit x) F_τ))) :
    ERH.ConjugateDatum.ExistentialCMThetaConjugation P s s₀ F μ_emb := by
  refine existentialCMThetaConjugation_of_reflexFixing_and_alignedBottomCosets hs₀ σ_aligned
    hσ_one hσ_aligned h_coset (fun Φ τ hτ W₀ t₀ hleg1 ↦ ?_)
  let σ₀ := if IsAlignedAtBase P Φ then σ_aligned Φ else starRingAut * σ_aligned (conjBottomCMType P Φ)
  let E₀ := WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding
  let : Algebra E₀ Ω := ‹Algebra (P.E s) Ω›
  let : Algebra (CMType.reflexField E₀) Ω := CMType.tateReflexAlgebra E₀
  obtain ⟨a, ha, -⟩ := CMType.exists_reflex_representative E₀ (b_emb Φ) τ hτ
  obtain ⟨q_τ, c_τ, m_τ, W_tate, hq_pos, hm_mod4, -, h_artin, hqc_eq, hj_m, -, hα_f, -, hsd, hsemi⟩ :=
    exists_reflex_tate_weilData_on_conjBy P s σ₀ W₀ (b_emb Φ) τ hτ a ha
  obtain ⟨t, F_τ, ht, hμ, hF_τ, hJ_τ⟩ :=
    h_milne3 Φ τ hτ W₀ t₀ hleg1 a q_τ c_τ m_τ W_tate ha hq_pos hm_mod4 h_artin hqc_eq
      hj_m hα_f hsd hsemi
  exact ⟨W_tate, t, F_τ, hsd, fun z hz ↦ hsemi (fun _ : Unit ↦ z) (fun _ ↦ hz), ht, hμ, hF_τ, hJ_τ⟩

/-- **For `k = ℚ`, ZERO bottom-CM-type coset transitions and ZERO bottom-field descent `(π₀, b₀, q₀)`
are needed for `ERH.ConjugateDatum.ExistentialCMThetaConjugation`:** -/
theorem existentialCMThetaConjugation_of_tateReflex_rat
    {P : Parameters ℚ} {s : ℕ} [Algebra (P.E s) Ω]
    {s₀ : P.Φ s → ℂ} (hs₀ : ∀ u : P.Φ s, s₀ u ≠ 0)
    {F : IntermediateField ℚ ℂ} [NumberField F]
    {μ_emb : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ}
    (b_emb : ∀ Φ : P.BottomCMType,
      let σ₀ := if IsAlignedAtBase P Φ then (1 : ℂ ≃+* ℂ) else starRingAut * (1 : ℂ ≃+* ℂ)
      let E₀ := WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding
      E₀ →ₐ[ℚ] galoisClosureC E₀)
    (h_milne3 : ∀ (Φ : P.BottomCMType) (τ : ℂ ≃+* ℂ),
      let σ₀ := if IsAlignedAtBase P Φ then (1 : ℂ ≃+* ℂ) else starRingAut * (1 : ℂ ≃+* ℂ)
      let E₀ := WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding
      let e₀ : P.Φ s ≃ InfinitePlace E₀ := placeEquivOfRingEquiv (P.E s) σ₀
      let e_τ : InfinitePlace E₀ ≃ InfinitePlace E₀ := placeEquivOfRingEquiv E₀ τ
      (hτ : ∀ x : CMType.reflexField E₀, τ (x.val : ℂ) = (x.val : ℂ)) →
        ∀ (W₀ : WeilData E₀) (t₀ : InfinitePlace E₀ → ℂ),
          IsExistentialCosetTransition P s s₀ σ₀ W₀ t₀ →
          ∀ (a : (𝔸f (CMType.reflexField E₀))ˣ) (q_τ : ℚˣ) (c_τ : E₀ˣ) (m_τ : ℕ)
            (W_tate : WeilData E₀),
            letI : Algebra E₀ Ω := ‹Algebra (P.E s) Ω›
            let f_norm : (𝔸f E₀)ˣ := principalIdele c_τ * a.map (CMType.reflexFiniteNorm E₀ (b_emb Φ))
            (letI : Algebra (CMType.reflexField E₀) Ω := CMType.tateReflexAlgebra E₀;
              artinMap Gal(Ω / CMType.reflexField E₀) a = CMType.tateRestrictReflex E₀ τ hτ) →
            0 < q_τ.val →
            m_τ % 4 = 1 →
            artinMap Gal(Ω / E₀) f_norm = CMType.tateHalfTransfer E₀ (CMType.tateRestrict τ) →
            (q_τ.val : E₀) * (c_τ.val * star c_τ.val) = (m_τ : E₀) →
            @WeilData.j E₀ _ _ W_tate = (m_τ : E₀)⁻¹ * @WeilData.j E₀ _ _ W₀ →
            @WeilData.α E₀ _ _ W_tate = f_norm * @WeilData.α E₀ _ _ W₀ →
            (∀ z : 𝔸f E₀,
              τ (@stdLattice.selfDualAddChar E₀ _ _ W₀ z) = @stdLattice.selfDualAddChar E₀ _ _ W_tate z) →
            (∀ {n : Type} [Fintype n] (x : n → 𝔸f E₀), x ∈ stdLattice E₀ n →
              τ (@stdLattice.semichar E₀ n _ _ W₀ _ x) = @stdLattice.semichar E₀ n _ _ W_tate _ x) →
            ∃ (t : InfinitePlace E₀ → ℂ)
              (F_τ : @𝒮 E₀ _ _ W_tate Unit _ _ 1 (stdSpace E₀ Unit)),
              (∀ w : InfinitePlace E₀, t w ≠ 0) ∧
              (∀ u : P.Φ s, Real.log (‖t (e_τ (e₀ u))‖ ^ 2) =
                μ_emb ((τ * σ₀ : ℂ ≃+* ℂ).toRingHom.comp F.val.toRingHom).toRatAlgHom u) ∧
              (letI := W_tate; F_τ ∈ (stdSpace E₀ Unit).finitePart) ∧
              (∀ x : Unit → 𝔸f E₀,
                @Space.IsJetConjugateToPi E₀ _ _ W₀ Unit _ _ 1 (stdSpace E₀ Unit)
                  E₀ _ _ W_tate (stdSpace E₀ Unit) (τ : ℂ →+* ℂ) e_τ t₀ t
                  (@Space.ϱ E₀ _ _ W₀ Unit _ _ 1 (stdSpace E₀ Unit) (@finVec E₀ _ _ W₀ Unit x)
                    (@Space.vacElem E₀ _ _ W₀ Unit _ _ 1 (stdSpace E₀ Unit)))
                  (@Space.ϱ E₀ _ _ W_tate Unit _ _ 1 (stdSpace E₀ Unit) (@finVec E₀ _ _ W_tate Unit x) F_τ))) :
    ERH.ConjugateDatum.ExistentialCMThetaConjugation P s s₀ F μ_emb := by
  have h_eq (Φ : P.BottomCMType) (hA : IsAlignedAtBase P Φ) : Φ = P.vacuumBottomCMType := by
    rcases eq_vacuum_or_star_of_rat P Φ with h1 | h2
    · exact h1
    · exfalso
      have hna : ¬ IsAlignedAtBase P (bottomCMTypeOfAut P starRingAut) := by
        have hsb : bottomCMTypeOfAut P starRingAut = conjBottomCMType P P.vacuumBottomCMType := by
          have h := bottomCMTypeOfAut_starRingAut_mul P 1
          rw [mul_one, bottomCMTypeOfAut_one] at h
          exact h
        rw [hsb, isAlignedAtBase_conjBottomCMType_iff]
        exact not_not.2 (isAlignedAtBase_vacuum P)
      exact hna (h2 ▸ hA)
  exact existentialCMThetaConjugation_of_tateReflex_and_alignedBottomCosets hs₀
    (fun _ ↦ 1) rfl (fun Φ hA ↦ by rw [h_eq Φ hA, bottomCMTypeOfAut_one])
    b_emb (fun Φ hA hne ↦ (hne (h_eq Φ hA)).elim) h_milne3

/-- **Eventual-stage bottom-descent-free halved Milne §4 → Milne §3 delivery into
`ERH.HasOneSidedConjugateDatum`** directly via `ERH.ConjugateDatum.eventually_hasOneSidedConjugateDatum_of_existential`
(ZERO `(π₀, b₀, q₀)`, ZERO `RawOneSidedCMThetaConjugation`, ZERO `ERH.ThetaModel`, ONLY
`2 ^ ([k : ℚ] - 1) - 1` aligned bottom-CM-type cosets!): -/
theorem eventually_hasOneSidedConjugateDatum_of_existential_tateReflex_and_alignedBottomCosets
    {P : Parameters k} (S : P.SourceProfile) [∀ s, Algebra (P.E s) Ω]
    (F : ℕ → IntermediateField ℚ ℂ) [∀ s, NumberField (F s)]
    (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    {s₁ : ℕ}
    (hμ_avg : ∀ s : ℕ, s₁ ≤ s → ∀ τ : P.Φ s,
      avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) = -Real.log (P.bigOmega s))
    (σ_aligned : P.BottomCMType → (ℂ ≃+* ℂ))
    (hσ_one : σ_aligned P.vacuumBottomCMType = 1)
    (hσ_aligned : ∀ Φ : P.BottomCMType, IsAlignedAtBase P Φ → bottomCMTypeOfAut P (σ_aligned Φ) = Φ)
    (b_emb : ∀ (s : ℕ) (Φ : P.BottomCMType),
      let σ₀ := if IsAlignedAtBase P Φ then σ_aligned Φ else starRingAut * σ_aligned (conjBottomCMType P Φ)
      let E₀ := WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding
      E₀ →ₐ[ℚ] galoisClosureC E₀)
    (h_coset : ∀ s : ℕ, s₁ ≤ s → ∀ Φ : P.BottomCMType,
      IsAlignedAtBase P Φ → Φ ≠ P.vacuumBottomCMType →
      ∃ (W₀ : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy (σ_aligned Φ)).toPlaceEmbedding))
        (t₀ : InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy (σ_aligned Φ)).toPlaceEmbedding) → ℂ),
        IsExistentialCosetTransition P s (S.val s) (σ_aligned Φ) W₀ t₀)
    (h_milne3 : ∀ s : ℕ, s₁ ≤ s → ∀ (Φ : P.BottomCMType) (τ : ℂ ≃+* ℂ),
      let σ₀ := if IsAlignedAtBase P Φ then σ_aligned Φ else starRingAut * σ_aligned (conjBottomCMType P Φ)
      let E₀ := WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding
      let e₀ : P.Φ s ≃ InfinitePlace E₀ := placeEquivOfRingEquiv (P.E s) σ₀
      let e_τ : InfinitePlace E₀ ≃ InfinitePlace E₀ := placeEquivOfRingEquiv E₀ τ
      (hτ : ∀ x : CMType.reflexField E₀, τ (x.val : ℂ) = (x.val : ℂ)) →
        ∀ (W₀ : WeilData E₀) (t₀ : InfinitePlace E₀ → ℂ),
          IsExistentialCosetTransition P s (S.val s) σ₀ W₀ t₀ →
          ∀ (a : (𝔸f (CMType.reflexField E₀))ˣ) (q_τ : ℚˣ) (c_τ : E₀ˣ) (m_τ : ℕ)
            (W_tate : WeilData E₀),
            letI : Algebra E₀ Ω := (inferInstance : Algebra (P.E s) Ω)
            let f_norm : (𝔸f E₀)ˣ := principalIdele c_τ * a.map (CMType.reflexFiniteNorm E₀ (b_emb s Φ))
            (letI : Algebra (CMType.reflexField E₀) Ω := CMType.tateReflexAlgebra E₀;
              artinMap Gal(Ω / CMType.reflexField E₀) a = CMType.tateRestrictReflex E₀ τ hτ) →
            0 < q_τ.val →
            m_τ % 4 = 1 →
            artinMap Gal(Ω / E₀) f_norm = CMType.tateHalfTransfer E₀ (CMType.tateRestrict τ) →
            (q_τ.val : E₀) * (c_τ.val * star c_τ.val) = (m_τ : E₀) →
            @WeilData.j E₀ _ _ W_tate = (m_τ : E₀)⁻¹ * @WeilData.j E₀ _ _ W₀ →
            @WeilData.α E₀ _ _ W_tate = f_norm * @WeilData.α E₀ _ _ W₀ →
            (∀ z : 𝔸f E₀,
              τ (@stdLattice.selfDualAddChar E₀ _ _ W₀ z) = @stdLattice.selfDualAddChar E₀ _ _ W_tate z) →
            (∀ {n : Type} [Fintype n] (x : n → 𝔸f E₀), x ∈ stdLattice E₀ n →
              τ (@stdLattice.semichar E₀ n _ _ W₀ _ x) = @stdLattice.semichar E₀ n _ _ W_tate _ x) →
            ∃ (t : InfinitePlace E₀ → ℂ)
              (F_τ : @𝒮 E₀ _ _ W_tate Unit _ _ 1 (stdSpace E₀ Unit)),
              (∀ w : InfinitePlace E₀, t w ≠ 0) ∧
              (∀ u : P.Φ s, Real.log (‖t (e_τ (e₀ u))‖ ^ 2) =
                μ_emb s ((τ * σ₀ : ℂ ≃+* ℂ).toRingHom.comp (F s).val.toRingHom).toRatAlgHom u) ∧
              (letI := W_tate; F_τ ∈ (stdSpace E₀ Unit).finitePart) ∧
              (∀ x : Unit → 𝔸f E₀,
                @Space.IsJetConjugateToPi E₀ _ _ W₀ Unit _ _ 1 (stdSpace E₀ Unit)
                  E₀ _ _ W_tate (stdSpace E₀ Unit) (τ : ℂ →+* ℂ) e_τ t₀ t
                  (@Space.ϱ E₀ _ _ W₀ Unit _ _ 1 (stdSpace E₀ Unit) (@finVec E₀ _ _ W₀ Unit x)
                    (@Space.vacElem E₀ _ _ W₀ Unit _ _ 1 (stdSpace E₀ Unit)))
                  (@Space.ϱ E₀ _ _ W_tate Unit _ _ 1 (stdSpace E₀ Unit) (@finVec E₀ _ _ W_tate Unit x) F_τ))) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (S.val s) :=
  ERH.ConjugateDatum.eventually_hasOneSidedConjugateDatum_of_existential S F μ_emb hμ_avg fun s hs ↦
    existentialCMThetaConjugation_of_tateReflex_and_alignedBottomCosets (S.ne_zero s) σ_aligned
      hσ_one hσ_aligned (b_emb s) (h_coset s hs) (h_milne3 s hs)

end ExistentialCocycle

section ChosenFrameComposition

open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Space New.Variety
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open scoped Classical

/-! ## Exact chosen-frame character cocycle & `erh-22` relative-leg rewrite -/

section CharacterCocycle

variable {E : Type} [Field E] [CMType E] [WeilData E]

/-- Forward composition of the same-argument `selfDualAddChar` identity across two automorphisms
`σ₁, σ₂ : ℂ ≃+* ℂ` and arbitrary chosen Weil data `W₁, W₂` (no Tate-vs-geometric identification). -/
theorem selfDualAddChar_comp (σ₁ σ₂ : ℂ ≃+* ℂ) (pe₁ pe₂ : PlaceEmbedding E)
    (W₁ : WeilData (WithPlaceEmbedding E pe₁))
    (W₂ : WeilData (WithPlaceEmbedding E pe₂))
    (z : 𝔸f E)
    (h₁ : σ₁ (stdLattice.selfDualAddChar E z) =
      @stdLattice.selfDualAddChar (WithPlaceEmbedding E pe₁) _ _ W₁ z)
    (h₂ : σ₂ (@stdLattice.selfDualAddChar (WithPlaceEmbedding E pe₁) _ _ W₁ z) =
      @stdLattice.selfDualAddChar (WithPlaceEmbedding E pe₂) _ _ W₂ z) :
    (σ₂ * σ₁ : ℂ ≃+* ℂ) (stdLattice.selfDualAddChar E z) =
      @stdLattice.selfDualAddChar (WithPlaceEmbedding E pe₂) _ _ W₂ z :=
  (congrArg σ₂ h₁).trans h₂

/-- Forward composition of the same-argument all-rank `semichar` identity across `σ₁, σ₂`. -/
theorem semichar_comp (σ₁ σ₂ : ℂ ≃+* ℂ) (pe₁ pe₂ : PlaceEmbedding E)
    (W₁ : WeilData (WithPlaceEmbedding E pe₁))
    (W₂ : WeilData (WithPlaceEmbedding E pe₂))
    {n : Type*} [Fintype n] (x : n → 𝔸f E)
    (h₁ : σ₁ (stdLattice.semichar (E := E) x) =
      @stdLattice.semichar (WithPlaceEmbedding E pe₁) n _ _ W₁ _ x)
    (h₂ : σ₂ (@stdLattice.semichar (WithPlaceEmbedding E pe₁) n _ _ W₁ _ x) =
      @stdLattice.semichar (WithPlaceEmbedding E pe₂) n _ _ W₂ _ x) :
    (σ₂ * σ₁ : ℂ ≃+* ℂ) (stdLattice.semichar (E := E) x) =
      @stdLattice.semichar (WithPlaceEmbedding E pe₂) n _ _ W₂ _ x :=
  (congrArg σ₂ h₁).trans h₂

/-- **`erh-22` relative-leg `selfDualAddChar` rewrite (`σ₀ ↦ τ * σ₀`):**
Same-argument `selfDualAddChar` identities on the two specified geometric frames at `σ₀` and
`τ * σ₀` immediately yield `τ (χ₀ z) = χ₁ z` on the relative leg `τ`, without identifying any
Tate frame with a geometric frame. -/
theorem selfDualAddChar_rel_of_two_legs (σ₀ τ : ℂ ≃+* ℂ) (pe₀ pe₁ : PlaceEmbedding E)
    (W₀ : WeilData (WithPlaceEmbedding E pe₀))
    (W₁ : WeilData (WithPlaceEmbedding E pe₁))
    (z : 𝔸f E)
    (h₀ : σ₀ (stdLattice.selfDualAddChar E z) =
      @stdLattice.selfDualAddChar (WithPlaceEmbedding E pe₀) _ _ W₀ z)
    (h₁ : (τ * σ₀ : ℂ ≃+* ℂ) (stdLattice.selfDualAddChar E z) =
      @stdLattice.selfDualAddChar (WithPlaceEmbedding E pe₁) _ _ W₁ z) :
    τ (@stdLattice.selfDualAddChar (WithPlaceEmbedding E pe₀) _ _ W₀ z) =
      @stdLattice.selfDualAddChar (WithPlaceEmbedding E pe₁) _ _ W₁ z :=
  (congrArg τ h₀.symm).trans h₁

/-- **`erh-22` relative-leg all-rank `semichar` rewrite (`σ₀ ↦ τ * σ₀`):**
Same-argument `semichar` identities on the two specified geometric frames at `σ₀` and `τ * σ₀`
immediately yield `τ (ε₀ x) = ε₁ x` in every finite rank `n`. -/
theorem semichar_rel_of_two_legs (σ₀ τ : ℂ ≃+* ℂ) (pe₀ pe₁ : PlaceEmbedding E)
    (W₀ : WeilData (WithPlaceEmbedding E pe₀))
    (W₁ : WeilData (WithPlaceEmbedding E pe₁))
    {n : Type*} [Fintype n] (x : n → 𝔸f E)
    (h₀ : σ₀ (stdLattice.semichar (E := E) x) =
      @stdLattice.semichar (WithPlaceEmbedding E pe₀) n _ _ W₀ _ x)
    (h₁ : (τ * σ₀ : ℂ ≃+* ℂ) (stdLattice.semichar (E := E) x) =
      @stdLattice.semichar (WithPlaceEmbedding E pe₁) n _ _ W₁ _ x) :
    τ (@stdLattice.semichar (WithPlaceEmbedding E pe₀) n _ _ W₀ _ x) =
      @stdLattice.semichar (WithPlaceEmbedding E pe₁) n _ _ W₁ _ x :=
  (congrArg τ h₀.symm).trans h₁

end CharacterCocycle

/-! ## Exact chosen-frame `SignedCharts` / `GeometricFibreChart` cocycle laws -/

section GeometricCocycle

variable {K E : Type} [Field K] [Field E] [CMType E] [WeilData E]
  {ι : K →+* ℂ} {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}

private lemma specMap_mul (σ₁ σ₂ : ℂ ≃+* ℂ) :
    specMap (σ₂ * σ₁ : ℂ ≃+* ℂ).toRingHom = specMap σ₂.toRingHom ≫ specMap σ₁.toRingHom :=
  Spec.map_comp (CommRingCat.ofHom σ₁.toRingHom) (CommRingCat.ofHom σ₂.toRingHom)

/-- View a `PlaceEmbedding E` as a `PlaceEmbedding (WithPlaceEmbedding E pe₁)` (definitionally
identical underlying field `E`). -/
@[instance_reducible] def nestPlaceEmbedding {E : Type} [Field E] [CMType E]
    (pe₁ pe₂ : PlaceEmbedding E) :
    PlaceEmbedding (WithPlaceEmbedding E pe₁) :=
  pe₂

/-- View a `WeilData (WithPlaceEmbedding E pe₂)` as a `WeilData` on the nested type
`WithPlaceEmbedding (WithPlaceEmbedding E pe₁) (nestPlaceEmbedding pe₁ pe₂)` (definitionally
identical field and `CMType`). -/
@[instance_reducible] def nestWeilData {E : Type} [Field E] [CMType E]
    {pe₂ : PlaceEmbedding E} (pe₁ : PlaceEmbedding E)
    (W₂ : WeilData (WithPlaceEmbedding E pe₂)) :
    WeilData (WithPlaceEmbedding (WithPlaceEmbedding E pe₁) (nestPlaceEmbedding pe₁ pe₂)) :=
  W₂

/-- Cast a unit in `(Ô (WithPlaceEmbedding E pe₁))ˣ` to `(Ô (WithPlaceEmbedding E pe₂))ˣ`
with abstract `E, pe₁, pe₂` (definitionally equal to `u`), avoiding kernel unfolding of
`Parameters.instCMTypeE`. -/
def reindexUnit {E : Type} [Field E] [CMType E]
    {pe₁ : PlaceEmbedding E} (pe₂ : PlaceEmbedding E)
    (u : (Ô (WithPlaceEmbedding E pe₁))ˣ) :
    (Ô (WithPlaceEmbedding E pe₂))ˣ :=
  u

/-- Cast a unit in `(Ô (WithPlaceEmbedding E pe₁))ˣ` to
`(Ô (WithPlaceEmbedding (WithPlaceEmbedding E pe₁) (nestPlaceEmbedding pe₁ pe₂)))ˣ`
(definitionally equal to `u`). -/
def reindexUnitNest {E : Type} [Field E] [CMType E]
    (pe₁ pe₂ : PlaceEmbedding E)
    (u : (Ô (WithPlaceEmbedding E pe₁))ˣ) :
    (Ô (WithPlaceEmbedding (WithPlaceEmbedding E pe₁) (nestPlaceEmbedding pe₁ pe₂)))ˣ :=
  u

/-- View a `GeometricFibreChart` over `WithPlaceEmbedding E pe₂` as one over the nested type
`WithPlaceEmbedding (WithPlaceEmbedding E pe₁) (nestPlaceEmbedding pe₁ pe₂)` (definitionally
identical), avoiding kernel unification of concrete `CMType.conjBy` terms. -/
def nestGeometricFibreChart {K E : Type} [Field K] [Field E] [CMType E]
    {ι : K →+* ℂ} {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    (pe₁ : PlaceEmbedding E) {pe₂ : PlaceEmbedding E}
    {W₂ : WeilData (WithPlaceEmbedding E pe₂)}
    (B₂ : letI := W₂; GeometricFibreChart ι M (WithPlaceEmbedding E pe₂)) :
    letI : WeilData (WithPlaceEmbedding (WithPlaceEmbedding E pe₁) (nestPlaceEmbedding pe₁ pe₂)) :=
      nestWeilData pe₁ W₂
    GeometricFibreChart ι M
      (WithPlaceEmbedding (WithPlaceEmbedding E pe₁) (nestPlaceEmbedding pe₁ pe₂)) :=
  B₂

/-- View `B₂.IsCMMarked` on `nestGeometricFibreChart pe₁ B₂` (definitionally identical). -/
lemma nestIsCMMarked {K E : Type} [Field K] [Field E] [CMType E]
    {ι : K →+* ℂ} {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    [ModuleObj (𝓞 E) M.group]
    (pe₁ : PlaceEmbedding E) {pe₂ : PlaceEmbedding E}
    {W₂ : WeilData (WithPlaceEmbedding E pe₂)}
    {B₂ : letI := W₂; GeometricFibreChart ι M (WithPlaceEmbedding E pe₂)}
    (hB₂ : letI := W₂; B₂.IsCMMarked) :
    letI : ModuleObj (𝓞 (WithPlaceEmbedding E pe₁)) M.group := ‹ModuleObj (𝓞 E) M.group›
    letI : WeilData (WithPlaceEmbedding (WithPlaceEmbedding E pe₁) (nestPlaceEmbedding pe₁ pe₂)) :=
      nestWeilData pe₁ W₂
    (nestGeometricFibreChart pe₁ B₂).IsCMMarked :=
  hB₂

/-- **Forward chosen-frame division-centre composition (`C →_{σ₁} D₁ →_{σ₂} D₂`):**
Matching division centres on `(C, D₁)` at `σ₁` and `(D₁, D₂)` at `σ₂` composes unconditionally to
`C.MatchesDivisionCentres (σ₂ * σ₁) D₂` for arbitrary place embeddings `pe₁, pe₂` and arbitrary
chosen Weil data `W₁, W₂`. -/
theorem matchesDivisionCentres_comp (σ₁ σ₂ : ℂ ≃+* ℂ) (pe₁ pe₂ : PlaceEmbedding E)
    [W₁ : WeilData (WithPlaceEmbedding E pe₁)]
    [W₂ : WeilData (WithPlaceEmbedding E pe₂)]
    (C : SignedCharts ι M E)
    (D₁ : SignedCharts (σ₁.toRingHom.comp ι) M (WithPlaceEmbedding E pe₁))
    (D₂ : SignedCharts ((σ₂ * σ₁).toRingHom.comp ι) M (WithPlaceEmbedding E pe₂))
    (h₁ : C.MatchesDivisionCentres σ₁ D₁)
    (h₂ : letI : WeilData (WithPlaceEmbedding (WithPlaceEmbedding E pe₁)
        (nestPlaceEmbedding pe₁ pe₂)) := nestWeilData pe₁ W₂
      D₁.MatchesDivisionCentres (pe := nestPlaceEmbedding pe₁ pe₂) σ₂ D₂) :
    C.MatchesDivisionCentres (σ₂ * σ₁) D₂ := by
  let E₁ := WithPlaceEmbedding E pe₁
  let E₂ := WithPlaceEmbedding E pe₂
  intro γ δ₂ hγδ
  obtain ⟨δ₁, hδ₁⟩ := exists_markedLabel (E := E₁) (torsionClass (finiteImage (E := E) γ))
  have h1_mem : finiteImage (E := E) γ - (show Unit → 𝔸f E from finiteImage (E := E₁) δ₁) ∈
      stdLattice E Unit := torsionClass_eq_iff.mp hδ₁.symm
  have h2_mem : finiteImage (E := E₁) δ₁ - (show Unit → 𝔸f E₁ from finiteImage (E := E₂) δ₂) ∈
      stdLattice E₁ Unit := by
    have hsub : finiteImage (E := E₁) δ₁ - (show Unit → 𝔸f E₁ from finiteImage (E := E₂) δ₂) =
        -(finiteImage (E := E) γ - (show Unit → 𝔸f E from finiteImage (E := E₁) δ₁)) +
          (finiteImage (E := E) γ - (show Unit → 𝔸f E from finiteImage (E := E₂) δ₂)) := by
      abel
    rw [hsub]
    exact add_mem (neg_mem h1_mem) hγδ
  have hp₁ := h₁ γ δ₁ h1_mem
  have hp₂ := h₂ δ₁ δ₂ h2_mem
  rw [specMap_mul σ₁ σ₂, Category.assoc, hp₁]
  exact hp₂

/-- **Relative-leg division-centre cancellation (`σ₀` and `τ * σ₀` ⟹ `τ`):**
If `C` matches `D₀` at `σ₀` and `C` matches `D₁` at `τ * σ₀`, then `D₀` automatically matches
`D₁` at `τ` (`D₀.MatchesDivisionCentres τ D₁`). -/
theorem matchesDivisionCentres_rel_of_two_legs (σ₀ τ : ℂ ≃+* ℂ) (pe₀ pe₁ : PlaceEmbedding E)
    [W₀ : WeilData (WithPlaceEmbedding E pe₀)]
    [W₁ : WeilData (WithPlaceEmbedding E pe₁)]
    (C : SignedCharts ι M E)
    (D₀ : SignedCharts (σ₀.toRingHom.comp ι) M (WithPlaceEmbedding E pe₀))
    (D₁ : SignedCharts ((τ * σ₀).toRingHom.comp ι) M (WithPlaceEmbedding E pe₁))
    (h₀ : C.MatchesDivisionCentres σ₀ D₀)
    (h₁ : C.MatchesDivisionCentres (τ * σ₀) D₁) :
    letI : WeilData (WithPlaceEmbedding (WithPlaceEmbedding E pe₀)
        (nestPlaceEmbedding pe₀ pe₁)) := nestWeilData pe₀ W₁
    D₀.MatchesDivisionCentres (pe := nestPlaceEmbedding pe₀ pe₁) τ D₁ := by
  let E₀ := WithPlaceEmbedding E pe₀
  let E₁ := WithPlaceEmbedding E pe₁
  intro γ₀ δ₁ hγδ
  obtain ⟨γ, hγ⟩ := exists_markedLabel (E := E) (torsionClass (finiteImage (E := E₀) γ₀))
  have h0_mem : finiteImage (E := E) γ - (show Unit → 𝔸f E from finiteImage (E := E₀) γ₀) ∈
      stdLattice E Unit := torsionClass_eq_iff.mp hγ
  have h1_mem : finiteImage (E := E) γ - (show Unit → 𝔸f E from finiteImage (E := E₁) δ₁) ∈
      stdLattice E Unit := by
    have hsub : finiteImage (E := E) γ - (show Unit → 𝔸f E from finiteImage (E := E₁) δ₁) =
        (finiteImage (E := E) γ - (show Unit → 𝔸f E from finiteImage (E := E₀) γ₀)) +
          (show Unit → 𝔸f E from
            finiteImage (E := E₀) γ₀ - (show Unit → 𝔸f E₀ from finiteImage (E := E₁) δ₁)) :=
      (sub_add_sub_cancel (finiteImage (E := E) γ)
        (show Unit → 𝔸f E from finiteImage (E := E₀) γ₀)
        (show Unit → 𝔸f E from finiteImage (E := E₁) δ₁)).symm
    rw [hsub]
    exact add_mem h0_mem hγδ
  have hp₀ := h₀ γ γ₀ h0_mem
  have hp₁ := h₁ γ δ₁ h1_mem
  rw [← hp₀, ← Category.assoc, ← specMap_mul σ₀ τ]
  exact hp₁

/-- Exact `σ₂ * σ₁` phase cocycle for `SignedCharts.translatedLinePhase`, aligning
`SignedCharts.translatedLinePhase_trans` with `CMReciprocityTransport`'s multiplication order. -/
theorem translatedLinePhase_mul_eq {E' G : Type} [Field E'] [CMType E'] [WeilData E']
    [Field G] [CMType G] [WeilData G] {η κ : K →+* ℂ}
    (σ₁ σ₂ : ℂ ≃+* ℂ) (C : SignedCharts ι M E) (D : SignedCharts η M E') (B : SignedCharts κ M G)
    (γ : Unit → E) (δ : Unit → E') (θ : Unit → G)
    (hx : specMap σ₁.toRingHom ≫ C.point (realImage γ) = D.point (realImage δ))
    (hy : specMap σ₂.toRingHom ≫ D.point (realImage δ) = B.point (realImage θ)) :
    SignedCharts.translatedLinePhase (σ₂ * σ₁) C B γ θ =
      σ₂ (SignedCharts.translatedLinePhase σ₁ C D γ δ) *
        SignedCharts.translatedLinePhase σ₂ D B δ θ :=
  SignedCharts.translatedLinePhase_trans σ₁ σ₂ C D B γ δ θ hx hy

/-- **Exact chosen-frame torsion-unit cocycle (`u₁₂ = u₂ * u₁`):**
For three CM-marked `GeometricFibreChart`s `G, B₁, B₂` along `σ₁, σ₂ : ℂ ≃+* ℂ`, the unique
conjugating torsion unit for `(σ₂ * σ₁, G, B₂)` is the product of the step units. -/
theorem conjugateTorsionUnit_comp [ModuleObj (𝓞 E) M.group]
    (σ₁ σ₂ : ℂ ≃+* ℂ) (pe₁ pe₂ : PlaceEmbedding E)
    [W₁ : WeilData (WithPlaceEmbedding E pe₁)]
    [W₂ : WeilData (WithPlaceEmbedding E pe₂)]
    (G : GeometricFibreChart ι M E)
    (B₁ : GeometricFibreChart (σ₁.toRingHom.comp ι) M (WithPlaceEmbedding E pe₁))
    (B₂ : GeometricFibreChart ((σ₂ * σ₁).toRingHom.comp ι) M (WithPlaceEmbedding E pe₂))
    (hG : G.IsCMMarked) (hB₁ : B₁.IsCMMarked) (hB₂ : B₂.IsCMMarked) :
    letI : ModuleObj (𝓞 (WithPlaceEmbedding E pe₁)) M.group := ‹ModuleObj (𝓞 E) M.group›
    letI : WeilData (WithPlaceEmbedding (WithPlaceEmbedding E pe₁)
        (nestPlaceEmbedding pe₁ pe₂)) := nestWeilData pe₁ W₂
    (existsUnique_conjugateTorsionUnit (σ₂ * σ₁) G B₂ hG hB₂).choose =
      (show (Ô E)ˣ from
          (existsUnique_conjugateTorsionUnit (pe := nestPlaceEmbedding pe₁ pe₂) σ₂ B₁ B₂ hB₁ hB₂).choose) *
        (existsUnique_conjugateTorsionUnit σ₁ G B₁ hG hB₁).choose := by
  let : ModuleObj (𝓞 (WithPlaceEmbedding E pe₁)) M.group := ‹ModuleObj (𝓞 E) M.group›
  let : WeilData (WithPlaceEmbedding (WithPlaceEmbedding E pe₁)
      (nestPlaceEmbedding pe₁ pe₂)) := nestWeilData pe₁ W₂
  let u₁ := (existsUnique_conjugateTorsionUnit σ₁ G B₁ hG hB₁).choose
  let u₂ : (Ô E)ˣ := (existsUnique_conjugateTorsionUnit (pe := nestPlaceEmbedding pe₁ pe₂) σ₂ B₁ B₂ hB₁ hB₂).choose
  have hu₁ := (existsUnique_conjugateTorsionUnit σ₁ G B₁ hG hB₁).choose_spec.1
  have hu₂ := (existsUnique_conjugateTorsionUnit (pe := nestPlaceEmbedding pe₁ pe₂) σ₂ B₁ B₂ hB₁ hB₂).choose_spec.1
  symm
  apply (existsUnique_conjugateTorsionUnit (σ₂ * σ₁) G B₂ hG hB₂).choose_spec.2
  intro x
  rw [specMap_mul σ₁ σ₂, Category.assoc, hu₁ x, hu₂ (u₁.val.val • x)]
  exact congrArg (fun t ↦ (markedTorsionPoint B₂.uniformization B₂.lattice_eq (torsionClass t)).left)
    (mul_smul u₂.val.val u₁.val.val x).symm

/-- **Exact chosen-frame idele cocycle (`f₁₂ = f₂ * f₁`):**
For three CM-marked `GeometricFibreChart`s `G, B₁, B₂` along `σ₁, σ₂ : ℂ ≃+* ℂ`, the unique
conjugating frame idele for `(σ₂ * σ₁, G, B₂)` is the product of the step ideles. -/
theorem conjugateFrameIdele_comp [ModuleObj (𝓞 E) M.group]
    (σ₁ σ₂ : ℂ ≃+* ℂ) (pe₁ pe₂ : PlaceEmbedding E)
    [W₁ : WeilData (WithPlaceEmbedding E pe₁)]
    [W₂ : WeilData (WithPlaceEmbedding E pe₂)]
    (G : GeometricFibreChart ι M E)
    (B₁ : GeometricFibreChart (σ₁.toRingHom.comp ι) M (WithPlaceEmbedding E pe₁))
    (B₂ : GeometricFibreChart ((σ₂ * σ₁).toRingHom.comp ι) M (WithPlaceEmbedding E pe₂))
    (hG : G.IsCMMarked) (hB₁ : B₁.IsCMMarked) (hB₂ : B₂.IsCMMarked) :
    letI : ModuleObj (𝓞 (WithPlaceEmbedding E pe₁)) M.group := ‹ModuleObj (𝓞 E) M.group›
    letI : WeilData (WithPlaceEmbedding (WithPlaceEmbedding E pe₁)
        (nestPlaceEmbedding pe₁ pe₂)) := nestWeilData pe₁ W₂
    (existsUnique_conjugateFrameIdele (σ₂ * σ₁) G B₂ hG hB₂).choose =
      (show (𝔸f E)ˣ from
          (existsUnique_conjugateFrameIdele (pe := nestPlaceEmbedding pe₁ pe₂) σ₂ B₁ B₂ hB₁ hB₂).choose) *
        (existsUnique_conjugateFrameIdele σ₁ G B₁ hG hB₁).choose := by
  let : ModuleObj (𝓞 (WithPlaceEmbedding E pe₁)) M.group := ‹ModuleObj (𝓞 E) M.group›
  let : WeilData (WithPlaceEmbedding (WithPlaceEmbedding E pe₁)
      (nestPlaceEmbedding pe₁ pe₂)) := nestWeilData pe₁ W₂
  let f₁ := (existsUnique_conjugateFrameIdele σ₁ G B₁ hG hB₁).choose
  let f₂ : (𝔸f E)ˣ := (existsUnique_conjugateFrameIdele (pe := nestPlaceEmbedding pe₁ pe₂) σ₂ B₁ B₂ hB₁ hB₂).choose
  have hf₁ := (existsUnique_conjugateFrameIdele σ₁ G B₁ hG hB₁).choose_spec.1
  have hf₂ := (existsUnique_conjugateFrameIdele (pe := nestPlaceEmbedding pe₁ pe₂) σ₂ B₁ B₂ hB₁ hB₂).choose_spec.1
  symm
  apply (existsUnique_conjugateFrameIdele (σ₂ * σ₁) G B₂ hG hB₂).choose_spec.2
  intro y
  exact (congrArg (· ≫ _) (specMap_mul σ₁ σ₂)).trans ((Category.assoc ..).trans
    ((congrArg (specMap σ₂.toRingHom ≫ ·) (hf₁ y)).trans ((hf₂ (f₁.val • y)).trans
      (congrArg (fun t : Unit → 𝔸f E ↦
        (markedTorsionPoint B₂.uniformization B₂.lattice_eq
          (torsionClass (E := WithPlaceEmbedding E pe₂)
            (W₂.α.inv • (show Unit → 𝔸f (WithPlaceEmbedding E pe₂) from t)))).left)
        (mul_smul f₂.val f₁.val y).symm))))

/-- **Exact relative calibration after reframing (`u_rel = 1` & `D₁.MatchesDivisionCentres σ₂ D₂`):**
Reframing `B₁` by `u₁` (calibrated against `G` at `σ₁`) and `B₂` by `u₁₂` (calibrated against `G`
at `σ₂ * σ₁`) makes the relative transition `D₁ →_{σ₂} D₂` ALREADY calibrated (relative torsion
unit `= 1`, no second reframing needed!). -/
theorem calibrated_reframe_rel_unit_eq_one [ModuleObj (𝓞 E) M.group]
    (σ₁ σ₂ : ℂ ≃+* ℂ) (pe₁ pe₂ : PlaceEmbedding E)
    (W₁ : WeilData (WithPlaceEmbedding E pe₁))
    (W₂ : WeilData (WithPlaceEmbedding E pe₂))
    (G : GeometricFibreChart ι M E)
    (B₁ : letI := W₁; GeometricFibreChart (σ₁.toRingHom.comp ι) M (WithPlaceEmbedding E pe₁))
    (B₂ : letI := W₂; GeometricFibreChart ((σ₂ * σ₁).toRingHom.comp ι) M (WithPlaceEmbedding E pe₂))
    (hG : G.IsCMMarked)
    (hB₁ : letI := W₁; B₁.IsCMMarked)
    (hB₂ : letI := W₂; B₂.IsCMMarked) :
    let u₁ := (letI := W₁; existsUnique_conjugateTorsionUnit σ₁ G B₁ hG hB₁).choose
    let u₁₂ := (letI := W₂; existsUnique_conjugateTorsionUnit (σ₂ * σ₁) G B₂ hG hB₂).choose
    let D₁ := (letI := W₁; B₁.reframe u₁)
    let D₂ := (letI := W₂; B₂.reframe u₁₂)
    letI : ModuleObj (𝓞 (WithPlaceEmbedding E pe₁)) M.group := ‹ModuleObj (𝓞 E) M.group›
    letI : WeilData (WithPlaceEmbedding E pe₁) := W₁.reframe u₁
    letI : WeilData (WithPlaceEmbedding E pe₂) := W₂.reframe u₁₂
    letI : WeilData (WithPlaceEmbedding (WithPlaceEmbedding E pe₁)
        (nestPlaceEmbedding pe₁ pe₂)) := nestWeilData pe₁ (W₂.reframe u₁₂)
    (existsUnique_conjugateTorsionUnit (pe := nestPlaceEmbedding pe₁ pe₂) σ₂ D₁ D₂ hB₁ hB₂).choose = 1 ∧
      D₁.chart.MatchesDivisionCentres (pe := nestPlaceEmbedding pe₁ pe₂) σ₂ D₂.chart := by
  let u₁ := (letI := W₁; existsUnique_conjugateTorsionUnit σ₁ G B₁ hG hB₁).choose
  let u₁₂ := (letI := W₂; existsUnique_conjugateTorsionUnit (σ₂ * σ₁) G B₂ hG hB₂).choose
  let D₁ := (letI := W₁; B₁.reframe u₁)
  let D₂ := (letI := W₂; B₂.reframe u₁₂)
  let : ModuleObj (𝓞 (WithPlaceEmbedding E pe₁)) M.group := ‹ModuleObj (𝓞 E) M.group›
  have h1 : letI := W₁.reframe u₁; G.chart.MatchesDivisionCentres σ₁ D₁.chart :=
    letI := W₁; calibrated_division_centres σ₁ G B₁ hG hB₁
  have h12 : letI := W₂.reframe u₁₂; G.chart.MatchesDivisionCentres (σ₂ * σ₁) D₂.chart :=
    letI := W₂; calibrated_division_centres (σ₂ * σ₁) G B₂ hG hB₂
  let : WeilData (WithPlaceEmbedding E pe₁) := W₁.reframe u₁
  let : WeilData (WithPlaceEmbedding E pe₂) := W₂.reframe u₁₂
  have hrel := matchesDivisionCentres_rel_of_two_legs σ₁ σ₂ pe₁ pe₂ G.chart D₁.chart D₂.chart h1 h12
  let : WeilData (WithPlaceEmbedding (WithPlaceEmbedding E pe₁)
      (nestPlaceEmbedding pe₁ pe₂)) := nestWeilData pe₁ (W₂.reframe u₁₂)
  refine ⟨?_, hrel⟩
  symm
  apply (existsUnique_conjugateTorsionUnit (pe := nestPlaceEmbedding pe₁ pe₂) σ₂ D₁ D₂ hB₁ hB₂).choose_spec.2
  intro x
  obtain ⟨γ, hγ⟩ := exists_markedLabel (E := WithPlaceEmbedding E pe₁) (torsionClass x)
  obtain ⟨δ, hδ⟩ := exists_markedLabel (E := WithPlaceEmbedding E pe₂) (torsionClass x)
  have hpt := hrel γ δ (torsionClass_eq_iff.mp (hγ.trans hδ.symm))
  have hγ_pt := congrArg Over.Hom.left
    (markedTorsionPoint_apply (E := WithPlaceEmbedding E pe₁) D₁.uniformization D₁.lattice_eq γ)
  have hδ_pt := congrArg Over.Hom.left
    (markedTorsionPoint_apply (E := WithPlaceEmbedding E pe₂) D₂.uniformization D₂.lattice_eq δ)
  have h1x : ((1 : (Ô (WithPlaceEmbedding E pe₁))ˣ).val.val • x) = x := one_smul _ x
  have hLHS : specMap σ₂.toRingHom ≫ (markedTorsionPoint D₁.uniformization D₁.lattice_eq (torsionClass x)).left =
      specMap σ₂.toRingHom ≫ D₁.chart.point (realImage γ) := by
    calc specMap σ₂.toRingHom ≫ (markedTorsionPoint D₁.uniformization D₁.lattice_eq (torsionClass x)).left
        = specMap σ₂.toRingHom ≫
            (markedTorsionPoint D₁.uniformization D₁.lattice_eq (torsionClass (finiteImage γ))).left :=
          congrArg (fun t ↦ specMap σ₂.toRingHom ≫
            (markedTorsionPoint D₁.uniformization D₁.lattice_eq t).left) hγ.symm
      _ = specMap σ₂.toRingHom ≫ D₁.chart.point (realImage γ) := by
          simpa only [SignedCharts.point, D₁.exp_eq, markedExpMap, markedExpMapOfBaseChange] using
            congrArg (specMap σ₂.toRingHom ≫ ·) hγ_pt
  have hRHS : (markedTorsionPoint D₂.uniformization D₂.lattice_eq (torsionClass (show Unit → 𝔸f (WithPlaceEmbedding E pe₂) from x))).left =
      D₂.chart.point (realImage δ) := by
    calc (markedTorsionPoint D₂.uniformization D₂.lattice_eq (torsionClass (show Unit → 𝔸f (WithPlaceEmbedding E pe₂) from x))).left
        = (markedTorsionPoint D₂.uniformization D₂.lattice_eq (torsionClass (finiteImage δ))).left :=
          congrArg (fun t ↦ (markedTorsionPoint D₂.uniformization D₂.lattice_eq t).left) hδ.symm
      _ = D₂.chart.point (realImage δ) := by
          simpa only [SignedCharts.point, D₂.exp_eq, markedExpMap, markedExpMapOfBaseChange] using hδ_pt
  exact hLHS.trans (hpt.trans (hRHS.symm.trans
    (congrArg (fun y ↦ (markedTorsionPoint D₂.uniformization D₂.lattice_eq (torsionClass y)).left) h1x.symm)))

private lemma pi_single_withPlaceEmbedding {E : Type} [Field E] [CMType E]
    (pe : PlaceEmbedding E) (v : InfinitePlace E) (a : ℂ) :
    (Pi.single (v, ()) a : InfinitePlace (WithPlaceEmbedding E pe) × Unit → ℂ) =
      (Pi.single (v, ()) a : InfinitePlace E × Unit → ℂ) := by
  funext ⟨p, u⟩
  cases u
  by_cases h : (p : InfinitePlace E) = v
  · have h1 : ((p, ()) : InfinitePlace (WithPlaceEmbedding E pe) × Unit) = (v, ()) :=
      Prod.ext h rfl
    have h2 : ((p, ()) : InfinitePlace E × Unit) = (v, ()) := Prod.ext h rfl
    calc (Pi.single (v, ()) a : InfinitePlace (WithPlaceEmbedding E pe) × Unit → ℂ) (p, ())
        = (Pi.single (v, ()) a : InfinitePlace (WithPlaceEmbedding E pe) × Unit → ℂ) (v, ()) :=
          congrArg _ h1
      _ = a := by rw [Pi.single_eq_same]
      _ = (Pi.single (v, ()) a : InfinitePlace E × Unit → ℂ) (v, ()) := by rw [Pi.single_eq_same]
      _ = (Pi.single (v, ()) a : InfinitePlace E × Unit → ℂ) (p, ()) := congrArg _ h2.symm
  · calc (Pi.single (v, ()) a : InfinitePlace (WithPlaceEmbedding E pe) × Unit → ℂ) (p, ())
        = 0 := by
          rw [Pi.single_apply]
          split_ifs with h0
          · exact False.elim (h (congrArg (fun x ↦ (x.1 : InfinitePlace E)) h0))
          · rfl
      _ = (Pi.single (v, ()) a : InfinitePlace E × Unit → ℂ) (p, ()) := by
          rw [Pi.single_apply]
          split_ifs with h0
          · exact False.elim (h (congrArg (fun x ↦ (x.1 : InfinitePlace E)) h0))
          · rfl

private lemma coordinateDeriv_eq_of_expMap_eq
    {E : Type} [Field E] [CMType E]
    (pe₁ pe₂ : PlaceEmbedding E)
    (pe₂' : PlaceEmbedding (WithPlaceEmbedding E pe₁))
    {η : K →+* ℂ}
    [W₂ : WeilData (WithPlaceEmbedding E pe₂)]
    [W₂' : WeilData (WithPlaceEmbedding (WithPlaceEmbedding E pe₁) pe₂')]
    (D₂ : SignedCharts η M (WithPlaceEmbedding E pe₂))
    (D₂' : SignedCharts η M (WithPlaceEmbedding (WithPlaceEmbedding E pe₁) pe₂'))
    (hD₂_exp : ∀ z : InfinitePlace E × Unit → ℂ, D₂.expMap z = D₂'.expMap z)
    {U : M.group.left.Opens} {m : Type} (z : m → Γ(M.group.left, U))
    (v : InfinitePlace E × Unit → ℂ) :
    D₂.coordinateDeriv z v = D₂'.coordinateDeriv z v := by
  funext j
  have hfn : (fun w : InfinitePlace E × Unit → ℂ ↦
        PointFn.ofSection (z j) (CommRingCat.of ℂ) (D₂.point w)) =
      (fun w : InfinitePlace E × Unit → ℂ ↦
        PointFn.ofSection (z j) (CommRingCat.of ℂ) (D₂'.point w)) :=
    funext fun w ↦ congrArg (PointFn.ofSection (z j) (CommRingCat.of ℂ))
      (congrArg Over.Hom.left (hD₂_exp w))
  exact congrFun (congrArg (fun f ↦ (fderiv ℂ f 0 : (InfinitePlace E × Unit → ℂ) → ℂ)) hfn) v

private lemma coordinateDeriv_comp_cmTangentMarking
    {F₁ : Type} [Field F₁] [CMType F₁] [WeilData F₁]
    {η : K →+* ℂ} (τ : ℂ ≃+* ℂ)
    [WeilData (WithPlaceEmbedding F₁ (CMType.conjBy τ).toPlaceEmbedding)]
    [ModuleObj (𝓞 F₁) M.group]
    {U : M.group.left.Opens} {m : Type} (z : m → Γ(M.group.left, U))
    (X : SignedCharts η M F₁)
    (Y : SignedCharts (τ.toRingHom.comp η) M (WithPlaceEmbedding F₁ (CMType.conjBy τ).toPlaceEmbedding))
    (hUX : LandsIn (X.point 0) U) (A : X.CMTangentMarking τ Y)
    (t : InfinitePlace F₁ → ℂ) (p : InfinitePlace F₁) :
    τ.toRingHom ∘ X.coordinateDeriv z (Pi.single (p, ()) (t p)) =
      Y.coordinateDeriv z (Pi.single (placeEquivOfRingEquiv F₁ τ p, ()) (A.scale t (placeEquivOfRingEquiv F₁ τ p))) := by
  let eτ := placeEquivOfRingEquiv F₁ τ
  let F_sc := X.exists_cm_tangent_scales τ Y A.source_immersive A.target_immersive
    A.source_action A.target_action A.dimension
  let w : InfinitePlace F₁ × Unit → ℂ := Pi.single (p, ()) (t p)
  have hfirst := X.map_coordinateDeriv_of_first τ.toRingHom Y z hUX w _ (F_sc.choose_spec.2 w)
  have hv_eq : (fun q : InfinitePlace F₁ × Unit ↦ τ (w (eτ.symm q.1, q.2)) * F_sc.choose (eτ.symm q.1)) =
      Pi.single (eτ p, ()) (A.scale t (eτ p)) := by
    ext ⟨q, ⟨⟩⟩
    by_cases hq : q = eτ p
    · subst hq; simp [w, SignedCharts.CMTangentMarking.scale, eτ]
    · have hq' : eτ.symm q ≠ p := fun hh ↦ hq (eτ.symm_apply_eq.mp hh)
      simp [w, hq, hq']
  rw [hv_eq] at hfirst
  exact hfirst

private lemma scale_eq_of_coordinateDeriv_comp_pe
    (σ₁ σ₂ : ℂ ≃+* ℂ)
    (pe₁ pe₂ : PlaceEmbedding E)
    (pe₂' : PlaceEmbedding (WithPlaceEmbedding E pe₁))
    [W₁ : WeilData (WithPlaceEmbedding E pe₁)]
    [W₂ : WeilData (WithPlaceEmbedding E pe₂)]
    [W₂' : WeilData (WithPlaceEmbedding (WithPlaceEmbedding E pe₁) pe₂')]
    (C : SignedCharts ι M E)
    (D₁ : SignedCharts (σ₁.toRingHom.comp ι) M (WithPlaceEmbedding E pe₁))
    (D₂ : SignedCharts ((σ₂ * σ₁).toRingHom.comp ι) M (WithPlaceEmbedding E pe₂))
    (D₂' : SignedCharts (σ₂.toRingHom.comp (σ₁.toRingHom.comp ι)) M
      (WithPlaceEmbedding (WithPlaceEmbedding E pe₁) pe₂'))
    (hD₂_exp : ∀ z : InfinitePlace E × Unit → ℂ, D₂.expMap z = D₂'.expMap z)
    {U : M.group.left.Opens} {m : Type} (z : m → Γ(M.group.left, U))
    {B₂ : (InfinitePlace (WithPlaceEmbedding E pe₂) × Unit → ℂ) → (m → ℂ)}
    (hB₂_inj : Function.Injective B₂)
    (hB₂ : ∀ v, B₂ v = D₂.coordinateDeriv z v)
    (i : InfinitePlace E)
    (v₁ : InfinitePlace (WithPlaceEmbedding E pe₁))
    (v₁₂ : InfinitePlace (WithPlaceEmbedding E pe₂))
    (v₂' : InfinitePlace (WithPlaceEmbedding (WithPlaceEmbedding E pe₁) pe₂'))
    (he_eq : (v₂' : InfinitePlace E) = v₁₂)
    (a₀ a₁ a₂ a₁₂ : ℂ)
    (h1 : σ₁.toRingHom ∘ C.coordinateDeriv z (Pi.single (i, ()) a₀) =
      D₁.coordinateDeriv z (Pi.single (v₁, ()) a₁))
    (h2 : σ₂.toRingHom ∘ D₁.coordinateDeriv z (Pi.single (v₁, ()) a₁) =
      D₂'.coordinateDeriv z (Pi.single (v₂', ()) a₂))
    (h12 : (σ₂ * σ₁ : ℂ ≃+* ℂ).toRingHom ∘ C.coordinateDeriv z (Pi.single (i, ()) a₀) =
      D₂.coordinateDeriv z (Pi.single (v₁₂, ()) a₁₂)) :
    a₁₂ = a₂ := by
  let E₁ := WithPlaceEmbedding E pe₁
  let E₂ := WithPlaceEmbedding E pe₂
  let v₂ : InfinitePlace E := v₁₂
  have hpt₁₂ : (Pi.single (v₁₂, ()) a₁₂ : InfinitePlace E₂ × Unit → ℂ) =
      (Pi.single (v₂, ()) a₁₂ : InfinitePlace E × Unit → ℂ) :=
    pi_single_withPlaceEmbedding pe₂ v₂ a₁₂
  have hpt₂ : (Pi.single (v₂', ()) a₂ : InfinitePlace (WithPlaceEmbedding E₁ pe₂') × Unit → ℂ) =
      (Pi.single (v₂, ()) a₂ : InfinitePlace E × Unit → ℂ) := by
    have h1_p := pi_single_withPlaceEmbedding (E := E₁) pe₂' v₂' a₂
    have h2_p := pi_single_withPlaceEmbedding (E := E) pe₁ v₂' a₂
    have h3_p : (Pi.single ((v₂' : InfinitePlace E), ()) a₂ : InfinitePlace E × Unit → ℂ) =
        Pi.single (v₂, ()) a₂ := by
      ext ⟨p, ⟨⟩⟩
      simp [v₂, he_eq]
    exact h1_p.trans (h2_p.trans h3_p)
  have hcomp_deriv :
      D₂.coordinateDeriv z (Pi.single (v₂, ()) a₁₂) =
        D₂.coordinateDeriv z (Pi.single (v₂, ()) a₂) := by
    calc D₂.coordinateDeriv z (Pi.single (v₂, ()) a₁₂)
        = D₂.coordinateDeriv z (Pi.single (v₁₂, ()) a₁₂) :=
          congrArg (D₂.coordinateDeriv z) hpt₁₂.symm
      _ = (σ₂ * σ₁ : ℂ ≃+* ℂ).toRingHom ∘ C.coordinateDeriv z (Pi.single (i, ()) a₀) := h12.symm
      _ = σ₂.toRingHom ∘ D₁.coordinateDeriv z (Pi.single (v₁, ()) a₁) := by
          funext j; exact congrArg σ₂ (congrFun h1 j)
      _ = D₂'.coordinateDeriv z (Pi.single (v₂', ()) a₂) := h2
      _ = D₂'.coordinateDeriv z (Pi.single (v₂, ()) a₂) :=
          congrArg (D₂'.coordinateDeriv z) hpt₂
      _ = D₂.coordinateDeriv z (Pi.single (v₂, ()) a₂) :=
          (coordinateDeriv_eq_of_expMap_eq pe₁ pe₂ pe₂' D₂ D₂' hD₂_exp z _).symm
  have hvec_eq :
      (Pi.single (v₂, ()) a₁₂ : InfinitePlace E × Unit → ℂ) =
        Pi.single (v₂, ()) a₂ :=
    hB₂_inj ((hB₂ _).trans (hcomp_deriv.trans (hB₂ _).symm))
  have hval := congrFun hvec_eq (v₂, ())
  simpa only [Pi.single_eq_same] using hval

/-- **Exact chosen-frame tangent-scale composition (reframe-invariant, zero `HEq`):**
Whenever `D₂` and `D₂'` share the same exponential map (`∀ z, D₂.expMap z = D₂'.expMap z`, e.g.,
identical underlying geometric chart after `reframe` / `conjBy_mul` retyping), the composite
`CMTangentMarking.scale` equals the exact two-step composition `A₂.scale (A₁.scale s)`. -/
theorem cmTangentMarking_scale_comp_of_expMap_eq [NumberField K] [ModuleObj (𝓞 E) M.group]
    (σ₁ σ₂ : ℂ ≃+* ℂ)
    [W₁ : WeilData (WithPlaceEmbedding E (CMType.conjBy σ₁).toPlaceEmbedding)]
    [W₂ : WeilData (WithPlaceEmbedding E (CMType.conjBy (σ₂ * σ₁)).toPlaceEmbedding)]
    [W₂' : WeilData (WithPlaceEmbedding (WithPlaceEmbedding E (CMType.conjBy σ₁).toPlaceEmbedding)
      (CMType.conjBy (E := WithPlaceEmbedding E (CMType.conjBy σ₁).toPlaceEmbedding) σ₂).toPlaceEmbedding)]
    (C : SignedCharts ι M E)
    (D₁ : SignedCharts (σ₁.toRingHom.comp ι) M (WithPlaceEmbedding E (CMType.conjBy σ₁).toPlaceEmbedding))
    (D₂ : SignedCharts ((σ₂ * σ₁).toRingHom.comp ι) M (WithPlaceEmbedding E (CMType.conjBy (σ₂ * σ₁)).toPlaceEmbedding))
    (D₂' : SignedCharts (σ₂.toRingHom.comp (σ₁.toRingHom.comp ι)) M
      (WithPlaceEmbedding (WithPlaceEmbedding E (CMType.conjBy σ₁).toPlaceEmbedding)
        (CMType.conjBy (E := WithPlaceEmbedding E (CMType.conjBy σ₁).toPlaceEmbedding) σ₂).toPlaceEmbedding))
    (hD₂_exp : ∀ z : InfinitePlace E × Unit → ℂ, D₂.expMap z = D₂'.expMap z)
    (A₁ : C.CMTangentMarking σ₁ D₁)
    (A₂ : letI : ModuleObj (𝓞 (WithPlaceEmbedding E (CMType.conjBy σ₁).toPlaceEmbedding)) M.group :=
        ‹ModuleObj (𝓞 E) M.group›
      D₁.CMTangentMarking σ₂ D₂')
    (A₁₂ : C.CMTangentMarking (σ₂ * σ₁) D₂)
    (s : InfinitePlace E → ℂ) (i : InfinitePlace E) :
    A₁₂.scale s (placeEquivOfRingEquiv E (σ₂ * σ₁) i) =
      A₂.scale (A₁.scale s)
        (placeEquivOfRingEquiv (WithPlaceEmbedding E (CMType.conjBy σ₁).toPlaceEmbedding) σ₂
          (placeEquivOfRingEquiv E σ₁ i)) := by
  let E₁ := WithPlaceEmbedding E (CMType.conjBy σ₁).toPlaceEmbedding
  let : ModuleObj (𝓞 E₁) M.group := ‹ModuleObj (𝓞 E) M.group›
  let base := specMap (algebraMap (𝓞 K) K)
  obtain ⟨U, z, m, lie⟩ := exists_isLieChart (O := 𝓞 E) A₁.dimension base
  have hbase : specMap ι ≫ base = complexBase ι := (Spec.map_comp _ _).symm
  have hbase₁ : specMap (σ₁.toRingHom.comp ι) ≫ base = complexBase (σ₁.toRingHom.comp ι) :=
    (Spec.map_comp _ _).symm
  have hbase₂ : specMap ((σ₂ * σ₁).toRingHom.comp ι) ≫ base = complexBase ((σ₂ * σ₁).toRingHom.comp ι) :=
    (Spec.map_comp _ _).symm
  have hL := lie hbase
  have hL₁ := lie hbase₁
  have hL₂ := lie hbase₂
  have hU : LandsIn (C.point 0) U := by
    change LandsIn (C.expMap 0).left U
    rw [map_zero]
    exact (hL.2 (φ := 𝟙 _) (t := complexBase ι) (by simp)).1
  have hU₁ : LandsIn (D₁.point 0) U := by
    change LandsIn (D₁.expMap 0).left U
    rw [map_zero]
    exact (hL₁.2 (φ := 𝟙 _) (t := complexBase (σ₁.toRingHom.comp ι)) (by simp)).1
  obtain ⟨B₂, hB₂, -⟩ := D₂.exists_coordinateEquiv A₁₂.target_immersive A₁₂.target_action (by simp; rfl) hL₂
  let e₁ := placeEquivOfRingEquiv E σ₁
  let e₂ := placeEquivOfRingEquiv E₁ σ₂
  let e₁₂ := placeEquivOfRingEquiv E (σ₂ * σ₁)
  exact scale_eq_of_coordinateDeriv_comp_pe σ₁ σ₂
    (CMType.conjBy σ₁).toPlaceEmbedding (CMType.conjBy (σ₂ * σ₁)).toPlaceEmbedding
    (CMType.conjBy (E := E₁) σ₂).toPlaceEmbedding
    C D₁ D₂ D₂' hD₂_exp z B₂.injective hB₂ i (e₁ i) (e₁₂ i) (e₂ (e₁ i))
    (placeEquivOfRingEquiv_mul σ₁ σ₂ i)
    (s i) (A₁.scale s (e₁ i)) (A₂.scale (A₁.scale s) (e₂ (e₁ i))) (A₁₂.scale s (e₁₂ i))
    (coordinateDeriv_comp_cmTangentMarking σ₁ z C D₁ hU A₁ s i)
    (coordinateDeriv_comp_cmTangentMarking σ₂ z D₁ D₂' hU₁ A₂ (A₁.scale s) (e₁ i))
    (coordinateDeriv_comp_cmTangentMarking (σ₂ * σ₁) z C D₂ hU A₁₂ s i)

/-- **Exact Chosen-Frame Cocycle Coherence (`u₁₂ = u₂`, matching centres, & `erh-22` characters):**
Whenever `D₁` is already calibrated against `G` at `σ₁` (`G.chart.MatchesDivisionCentres σ₁ D₁.chart`),
reframing ANY CM-marked Leg-2 chart `B₂` at `σ₂ * σ₁` by its relative torsion unit `u₂(D₁, B₂)` is
IDENTICAL to reframing `B₂` directly by `u₁₂(G, B₂)`, and simultaneously yields matching division
centres, `selfDualAddChar`, and all-rank `semichar` on the composite `G →_{σ₂ * σ₁} D₂` AND on the
relative leg `D₁ →_{σ₂} D₂`! -/
theorem chosenFrame_cocycle_coherence [ModuleObj (𝓞 E) M.group]
    (law : M.line.picClass.ParallelogramLaw)
    (σ₁ σ₂ : ℂ ≃+* ℂ) (pe₁ pe₂ : PlaceEmbedding E)
    (W₁ : WeilData (WithPlaceEmbedding E pe₁))
    (W₂ : WeilData (WithPlaceEmbedding E pe₂))
    (G : GeometricFibreChart ι M E)
    (D₁ : letI := W₁; GeometricFibreChart (σ₁.toRingHom.comp ι) M (WithPlaceEmbedding E pe₁))
    (B₂ : letI := W₂; GeometricFibreChart ((σ₂ * σ₁).toRingHom.comp ι) M (WithPlaceEmbedding E pe₂))
    (hG : G.IsCMMarked)
    (hD₁ : letI := W₁; D₁.IsCMMarked)
    (hB₂ : letI := W₂; B₂.IsCMMarked)
    (hcal₁ : letI := W₁; G.chart.MatchesDivisionCentres σ₁ D₁.chart) :
    letI : ModuleObj (𝓞 (WithPlaceEmbedding E pe₁)) M.group := ‹ModuleObj (𝓞 E) M.group›
    letI : WeilData (WithPlaceEmbedding E pe₁) := W₁
    letI : WeilData (WithPlaceEmbedding E pe₂) := W₂
    letI : WeilData (WithPlaceEmbedding (WithPlaceEmbedding E pe₁)
        (nestPlaceEmbedding pe₁ pe₂)) := nestWeilData pe₁ W₂
    let u₁₂ := (existsUnique_conjugateTorsionUnit (σ₂ * σ₁) G B₂ hG hB₂).choose
    let u₂ : (Ô E)ˣ :=
      (existsUnique_conjugateTorsionUnit (pe := nestPlaceEmbedding pe₁ pe₂) σ₂ D₁ B₂ hD₁ hB₂).choose
    let D₂ := (letI := W₂; B₂.reframe u₂)
    u₁₂ = u₂ ∧
    (letI : WeilData (WithPlaceEmbedding E pe₂) := W₂.reframe u₂;
      G.chart.MatchesDivisionCentres (σ₂ * σ₁) D₂.chart) ∧
    (letI : WeilData (WithPlaceEmbedding E pe₂) := W₂.reframe u₂;
      letI : WeilData (WithPlaceEmbedding (WithPlaceEmbedding E pe₁)
        (nestPlaceEmbedding pe₁ pe₂)) := nestWeilData pe₁ (W₂.reframe u₂);
      D₁.chart.MatchesDivisionCentres (pe := nestPlaceEmbedding pe₁ pe₂) σ₂ D₂.chart) ∧
    (∀ z : 𝔸f E,
      (σ₂ * σ₁ : ℂ ≃+* ℂ) (stdLattice.selfDualAddChar E z) =
        @stdLattice.selfDualAddChar (WithPlaceEmbedding E pe₂) _ _ (W₂.reframe u₂) z) ∧
    (∀ {n : Type*} [Fintype n] (x : n → 𝔸f E), x ∈ stdLattice E n →
      (σ₂ * σ₁ : ℂ ≃+* ℂ) (stdLattice.semichar (E := E) x) =
        @stdLattice.semichar (WithPlaceEmbedding E pe₂) n _ _ (W₂.reframe u₂) _ x) := by
  let : ModuleObj (𝓞 (WithPlaceEmbedding E pe₁)) M.group := ‹ModuleObj (𝓞 E) M.group›
  let : WeilData (WithPlaceEmbedding E pe₁) := W₁
  let : WeilData (WithPlaceEmbedding (WithPlaceEmbedding E pe₁)
      (nestPlaceEmbedding pe₁ pe₂)) := nestWeilData pe₁ W₂
  let u₁ := (letI := W₁; existsUnique_conjugateTorsionUnit σ₁ G D₁ hG hD₁).choose
  let u₁₂ := (letI := W₂; existsUnique_conjugateTorsionUnit (σ₂ * σ₁) G B₂ hG hB₂).choose
  let u₂ : (Ô E)ˣ :=
    (existsUnique_conjugateTorsionUnit (pe := nestPlaceEmbedding pe₁ pe₂) σ₂ D₁ B₂ hD₁ hB₂).choose
  have hu₁ : u₁ = 1 := by
    symm
    apply (letI := W₁; existsUnique_conjugateTorsionUnit σ₁ G D₁ hG hD₁).choose_spec.2
    intro x
    obtain ⟨γ, hγ⟩ := exists_markedLabel (E := E) (torsionClass x)
    obtain ⟨δ, hδ⟩ := exists_markedLabel (E := WithPlaceEmbedding E pe₁) (torsionClass x)
    have hpt := hcal₁ γ δ (torsionClass_eq_iff.mp (hγ.trans hδ.symm))
    have hγ_pt := congrArg Over.Hom.left (markedTorsionPoint_apply (E := E) G.uniformization G.lattice_eq γ)
    have hδ_pt := congrArg Over.Hom.left
      (markedTorsionPoint_apply (E := WithPlaceEmbedding E pe₁) D₁.uniformization D₁.lattice_eq δ)
    have h1x : ((1 : (Ô E)ˣ).val.val • x) = x := one_smul _ x
    have hLHS : specMap σ₁.toRingHom ≫ (markedTorsionPoint G.uniformization G.lattice_eq (torsionClass x)).left =
        specMap σ₁.toRingHom ≫ G.chart.point (realImage γ) := by
      calc specMap σ₁.toRingHom ≫ (markedTorsionPoint G.uniformization G.lattice_eq (torsionClass x)).left
          = specMap σ₁.toRingHom ≫
              (markedTorsionPoint G.uniformization G.lattice_eq (torsionClass (finiteImage γ))).left :=
            congrArg (fun t ↦ specMap σ₁.toRingHom ≫
              (markedTorsionPoint G.uniformization G.lattice_eq t).left) hγ.symm
        _ = specMap σ₁.toRingHom ≫ G.chart.point (realImage γ) := by
            simpa only [SignedCharts.point, G.exp_eq, markedExpMap, markedExpMapOfBaseChange] using
              congrArg (specMap σ₁.toRingHom ≫ ·) hγ_pt
    have hRHS : (markedTorsionPoint D₁.uniformization D₁.lattice_eq
          (torsionClass (show Unit → 𝔸f (WithPlaceEmbedding E pe₁) from x))).left =
        D₁.chart.point (realImage δ) := by
      calc (markedTorsionPoint D₁.uniformization D₁.lattice_eq
            (torsionClass (show Unit → 𝔸f (WithPlaceEmbedding E pe₁) from x))).left
          = (markedTorsionPoint D₁.uniformization D₁.lattice_eq (torsionClass (finiteImage δ))).left :=
            congrArg (fun t ↦ (markedTorsionPoint D₁.uniformization D₁.lattice_eq t).left) hδ.symm
        _ = D₁.chart.point (realImage δ) := by
            simpa only [SignedCharts.point, D₁.exp_eq, markedExpMap, markedExpMapOfBaseChange] using hδ_pt
    exact hLHS.trans (hpt.trans (hRHS.symm.trans
      (congrArg (fun y ↦ (markedTorsionPoint D₁.uniformization D₁.lattice_eq (torsionClass y)).left) h1x.symm)))
  have hu_eq : u₁₂ = u₂ := by
    have hcomp : u₁₂ = u₂ * u₁ :=
      letI := W₂; conjugateTorsionUnit_comp σ₁ σ₂ pe₁ pe₂ G D₁ B₂ hG hD₁ hB₂
    exact hcomp.trans ((congrArg (u₂ * ·) hu₁).trans (mul_one u₂))
  let D₂ := (letI := W₂; B₂.reframe u₂)
  have hrel : letI : WeilData (WithPlaceEmbedding E pe₂) := W₂.reframe u₂
      letI : WeilData (WithPlaceEmbedding (WithPlaceEmbedding E pe₁)
        (nestPlaceEmbedding pe₁ pe₂)) := nestWeilData pe₁ (W₂.reframe u₂)
      D₁.chart.MatchesDivisionCentres (pe := nestPlaceEmbedding pe₁ pe₂) σ₂ D₂.chart :=
    calibrated_division_centres (E := WithPlaceEmbedding E pe₁) (pe := nestPlaceEmbedding pe₁ pe₂)
      (W := nestWeilData pe₁ W₂) σ₂ D₁ B₂ hD₁ hB₂
  have hcomp_c : letI : WeilData (WithPlaceEmbedding E pe₂) := W₂.reframe u₂
      G.chart.MatchesDivisionCentres (σ₂ * σ₁) D₂.chart :=
    letI : WeilData (WithPlaceEmbedding E pe₂) := W₂.reframe u₂
    matchesDivisionCentres_comp σ₁ σ₂ pe₁ pe₂ G.chart D₁.chart D₂.chart hcal₁ hrel
  obtain ⟨hsd, hsemi⟩ := SignedCharts.MatchesDivisionCentres.map_characters
    (E := E) (pe := pe₂) (W := W₂.reframe u₂) G (σ₂ * σ₁) D₂ hcomp_c law
  exact ⟨hu_eq, hcomp_c, hrel, hsd, fun x hx ↦ hsemi x hx⟩

private lemma chosenFrame_cocycle_unit_eq_pe [ModuleObj (𝓞 E) M.group]
    (law : M.line.picClass.ParallelogramLaw)
    (σ₁ σ₂ : ℂ ≃+* ℂ) (pe₁ pe₂ : PlaceEmbedding E)
    (W₁ : WeilData (WithPlaceEmbedding E pe₁))
    (W₂ : WeilData (WithPlaceEmbedding E pe₂))
    (G : GeometricFibreChart ι M E)
    (D₁ : letI := W₁; GeometricFibreChart (σ₁.toRingHom.comp ι) M (WithPlaceEmbedding E pe₁))
    (B₂ : letI := W₂; GeometricFibreChart ((σ₂ * σ₁).toRingHom.comp ι) M (WithPlaceEmbedding E pe₂))
    (hG : G.IsCMMarked)
    (hD₁ : letI := W₁; D₁.IsCMMarked)
    (hB₂ : letI := W₂; B₂.IsCMMarked)
    (hcal₁ : letI := W₁; G.chart.MatchesDivisionCentres σ₁ D₁.chart) :
    let E₁ := WithPlaceEmbedding E pe₁
    let E₂ := WithPlaceEmbedding E pe₂
    letI : ModuleObj (𝓞 E₁) M.group := ‹ModuleObj (𝓞 E) M.group›
    letI : WeilData E₁ := W₁
    letI : WeilData (WithPlaceEmbedding E₁ (nestPlaceEmbedding pe₁ pe₂)) := nestWeilData pe₁ W₂
    let u₁₂ := (letI := W₂; existsUnique_conjugateTorsionUnit (σ₂ * σ₁) G B₂ hG hB₂).choose
    let u₂ := (existsUnique_conjugateTorsionUnit (pe := nestPlaceEmbedding pe₁ pe₂) σ₂ D₁
      (nestGeometricFibreChart pe₁ B₂) hD₁ (nestIsCMMarked pe₁ hB₂)).choose
    (u₁₂ : (Ô E)ˣ) = (u₂ : (Ô E)ˣ) ∧ (u₁₂ : (Ô E₂)ˣ) = reindexUnit pe₂ u₂ := by
  have h := (chosenFrame_cocycle_coherence.{0} law σ₁ σ₂ pe₁ pe₂ W₁ W₂ G D₁ B₂ hG hD₁ hB₂ hcal₁).1
  exact ⟨h, h⟩

end GeometricCocycle

/-! ## Bottom-descent-free chosen-frame `IsExistentialCosetTransition` & geometric composition -/

section GeometricExistentialCocycle

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- **Unconditional trace-one separation on ANY CM field with ANY `WeilData`:**
`(Φ v (traceOneStarInt E)).im < 0` at every infinite place `v`, so `Φ v a + Φ w a ≠ 1`. -/
theorem traceOneStarInt_separates {E : Type} [Field E] [CMType E] [WeilData E]
    (v w : InfinitePlace E) :
    Φ v (traceOneStarInt E : E) + Φ w (traceOneStarInt E : E) ≠ 1 := by
  have him_neg (u : InfinitePlace E) : (Φ u (traceOneStarInt E : E)).im < 0 := by
    have hpos : 0 < (Φ u (WeilData.j : E)).im := WeilData.im_pos u
    have hnorm : 0 < Complex.normSq (Φ u (WeilData.j : E)) :=
      Complex.normSq_pos.mpr (fun h ↦ by simp [h] at hpos)
    have hinv_im : (Φ u ((WeilData.j : E)⁻¹)).im < 0 := by
      rw [map_inv₀, Complex.inv_im]
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hpos) hnorm
    rw [coe_traceOneStarInt, map_star_complex]
    change (star (Φ u ((1 - (WeilData.j : E)⁻¹) / 2))).im < 0
    simp only [map_div₀, map_sub, map_one, map_ofNat, Complex.star_def, Complex.conj_im,
      Complex.div_ofNat_im, Complex.sub_im, Complex.one_im, zero_sub]
    linarith
  intro h
  have him := congrArg Complex.im h
  simp only [Complex.add_im, Complex.one_im] at him
  linarith [him_neg v, him_neg w]

/-- **Trace-one separation on ANY conjugate CM type `WithPlaceEmbedding (P.E s) (CMType.conjBy σ₁)`
for the base stage's `traceOneStarInt (P.E s)`:** -/
theorem markedTraceOne_separates_on_conjBy (P : Parameters k) (s : ℕ) (σ₁ : ℂ ≃+* ℂ)
    (v w : InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₁).toPlaceEmbedding)) :
    @PlaceEmbedding.Φ (P.E s) _ (CMType.conjBy σ₁).toPlaceEmbedding v (traceOneStarInt (P.E s) : P.E s) +
      @PlaceEmbedding.Φ (P.E s) _ (CMType.conjBy σ₁).toPlaceEmbedding w (traceOneStarInt (P.E s) : P.E s) ≠ 1 := by
  let e₁ := placeEquivOfRingEquiv (P.E s) σ₁
  obtain ⟨v₀, rfl⟩ := e₁.surjective v
  obtain ⟨w₀, rfl⟩ := e₁.surjective w
  rw [← CMType.conjBy_Phi σ₁ v₀, ← CMType.conjBy_Phi σ₁ w₀, ← map_add]
  intro h
  exact markedTraceOne_separates P s v₀ w₀ (σ₁.injective (h.trans (map_one σ₁).symm))

/-- **Bottom-descent-free chosen-frame `IsExistentialCosetTransition` constructor (ZERO
`geometricFrame_descends`, ZERO `bottomCMTransport`, ZERO `(π₀, b₀, q₀)`, ZERO `hsd`):**
Constructs `IsExistentialCosetTransition P s TM.s_upper σ (T.reframe u) (A.scale TM.s_upper)`
directly from one calibrated `GeometricFibreChart` pair `(G, B)` + `HasMarkedThetaPowers`,
discharging BOTH `selfDualAddChar` and all-rank `semichar` via `erh-22`'s
`SignedCharts.MatchesDivisionCentres.map_characters` (`PKT-q202`). -/
theorem isExistentialCosetTransition_of_calibrated_chart
    {P : Parameters k} {s : ℕ} (TM : ERH.ThetaModel P s)
    {D₀ : PrincipalThetaModel TM.K} (law : D₀.line.picClass.ParallelogramLaw)
    (G : GeometricFibreChart TM.K.val.toRingHom (D₀.model law) (P.E s))
    {S : D₀.chart → PointFn D₀.group.left} (hS : D₀.line.IsSection S)
    (hsrc : G.chart.sectionFunction S = TM.F_vac)
    (powers : HasMarkedThetaPowers (E := P.E s) D₀ G.uniformization)
    [ModuleObj (𝓞 (P.E s)) (D₀.model law).group] (hG : G.IsCMMarked)
    (σ : ℂ ≃+* ℂ)
    (T : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding))
    (B : letI := T
      GeometricFibreChart (σ.toRingHom.comp TM.K.val.toRingHom) (D₀.model law)
        (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding))
    (hB : letI := T; B.IsCMMarked) :
    let u := (letI := T; existsUnique_conjugateTorsionUnit σ G B hG hB).choose
    let A := (letI := T; G.tangentMarking_reframe σ B hG hB u powers.relativeDimension)
    letI := T.reframe u
    IsExistentialCosetTransition P s TM.s_upper σ (T.reframe u) (A.scale TM.s_upper) := by
  let u := (letI := T; existsUnique_conjugateTorsionUnit σ G B hG hB).choose
  let D := (letI := T; B.reframe u)
  let A := (letI := T; G.tangentMarking_reframe σ B hG hB u powers.relativeDimension)
  let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
  have centres : letI := T.reframe u; G.chart.MatchesDivisionCentres σ D.chart :=
    letI := T; calibrated_division_centres σ G B hG hB
  let : WeilData E' := T.reframe u
  obtain ⟨hsd, signs⟩ := SignedCharts.MatchesDivisionCentres.map_characters
    (E := P.E s) (pe := (CMType.conjBy σ).toPlaceEmbedding) (W := T.reframe u) G σ D centres law
  refine ⟨hsd, fun z hz ↦ signs (fun _ : Unit ↦ z) (fun _ ↦ hz),
    A.scale_ne TM.hs_upper_ne, ?_⟩
  obtain ⟨i, hi⟩ := D₀.line.exists_landsIn (G.chart.point 0)
  have hq : ∀ n : P.Φ s × Unit → ℕ,
      σ (PowerSeries.coeff 2 (G.chart.basisTaylor i (jetRay TM.s_upper n))) =
        PowerSeries.coeff 2 (D.chart.basisTaylor i
          (jetRay (A.scale TM.s_upper) (fun q ↦ n ((placeEquivOfRingEquiv (P.E s) σ).symm q.1, q.2)))) := by
    intro n
    let e := placeEquivOfRingEquiv (P.E s) σ
    let v : P.Φ s × Unit → ℂ := fun p ↦ TM.s_upper p.1 * n p
    let scales := G.chart.exists_cm_tangent_scales σ D.chart A.source_immersive A.target_immersive
      A.source_action A.target_action A.dimension
    have hD : D.IsCMMarked := hB
    have he := G.map_basisTaylor_of_traceOne P s σ D hG hD powers.1 scales.choose hi scales.choose_spec.2 v
    have srcRay : (fun z : ℂ ↦ z • v) = jetRay TM.s_upper n := by
      ext z p; dsimp [v, jetRay]; ring
    have dstRay : (fun z : ℂ ↦ z • (fun p : P.Φ s × Unit ↦
        σ (v (e.symm p.1, p.2)) * scales.choose (e.symm p.1))) =
        jetRay (A.scale TM.s_upper) (fun q ↦ n (e.symm q.1, q.2)) := by
      ext z p
      simp only [jetRay, SignedCharts.CMTangentMarking.scale, v, map_mul, map_natCast,
        Pi.smul_apply, smul_eq_mul]
      change z * (σ _ * _ * scales.choose _) = σ _ * scales.choose _ * (z * _)
      ring
    have basisEq := (congrArg (fun ray ↦ PowerSeries.map σ.toRingHom
      (G.chart.basisTaylor i ray)) srcRay.symm).trans (he.trans
        (congrArg (D.chart.basisTaylor i) dstRay))
    exact congrArg (PowerSeries.coeff 2) basisEq
  exact ERH.ConjugateDatum.exists_finitePart_of_marked_section hS G.chart σ D.chart TM.ha_ne hsrc
    _ _ _ (β := AddMonoidHom.id (𝔸f (P.E s))) continuous_id
    (A.originRays TM.s_upper hi hq) (centres.phases G.chart σ D.chart)

/-- **Bottom-descent-free `ERH.ConjugateDatum.ExistentialCMThetaConjugation` directly from
`ERH.IntrinsicWeil.HasMarkedConjugateSections`** (drop-in companion to `carbon-30`'s
`rawOneSidedCMThetaConjugation_of_marked_sections`, completely dropping `geometricFrame_descends`
and `exists_bottomCMTransport_of_signedFrame` via `erh-22`'s `map_characters`!). -/
theorem existentialCMThetaConjugation_of_marked_sections
    {P : Parameters k} {s : ℕ} (TM : ERH.ThetaModel P s)
    {D₀ : PrincipalThetaModel TM.K} (law : D₀.line.picClass.ParallelogramLaw)
    (G : GeometricFibreChart TM.K.val.toRingHom (D₀.model law) (P.E s))
    (F : IntermediateField ℚ ℂ) [NumberField F]
    (μ : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    {S : D₀.chart → PointFn D₀.group.left} (hS : D₀.line.IsSection S)
    (hsrc : G.chart.sectionFunction S = TM.F_vac)
    (powers : HasMarkedThetaPowers (E := P.E s) D₀ G.uniformization)
    (hphysical : ERH.IntrinsicWeil.HasMarkedConjugateSections TM G F μ powers.relativeDimension) :
    ERH.ConjugateDatum.ExistentialCMThetaConjugation P s TM.s_upper F μ := by
  intro σ
  obtain ⟨action, T, B, hG, hB, hμ⟩ := hphysical σ
  let : ModuleObj (𝓞 (P.E s)) (D₀.model law).group := action
  let u := (letI := T; existsUnique_conjugateTorsionUnit σ G B hG hB).choose
  let A := (letI := T; G.tangentMarking_reframe σ B hG hB u powers.relativeDimension)
  have htr := isExistentialCosetTransition_of_calibrated_chart TM law G hS hsrc powers hG σ T B hB
  let : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding) := T.reframe u
  exact ⟨T.reframe u, A.scale TM.s_upper, htr.1, htr.2.1, htr.2.2.1, hμ, htr.2.2.2⟩

private theorem map_basisTaylor_of_traceOne_on_pe
    {P : Parameters k} {s : ℕ} {K : Type} [Field K] [NumberField K] {ι : K →+* ℂ}
    {D₀ : PrincipalThetaModel K} (law : D₀.line.picClass.ParallelogramLaw)
    [ModuleObj (𝓞 (P.E s)) (D₀.model law).group]
    (G : GeometricFibreChart ι (D₀.model law) (P.E s)) (hG : G.IsCMMarked)
    (powers : HasMarkedThetaPowers (E := P.E s) D₀ G.uniformization)
    (σ₁ σ₂ : ℂ ≃+* ℂ)
    (pe₁ : PlaceEmbedding (P.E s))
    (hsep : ∀ v w : InfinitePlace (WithPlaceEmbedding (P.E s) pe₁),
      pe₁.Φ v (traceOneStarInt (P.E s) : P.E s) + pe₁.Φ w (traceOneStarInt (P.E s) : P.E s) ≠ 1)
    [W₁ : WeilData (WithPlaceEmbedding (P.E s) pe₁)]
    [W₂ : WeilData (WithPlaceEmbedding (WithPlaceEmbedding (P.E s) pe₁)
      (CMType.conjBy (E := WithPlaceEmbedding (P.E s) pe₁) σ₂).toPlaceEmbedding)]
    (D₁ : GeometricFibreChart (σ₁.toRingHom.comp ι) (D₀.model law)
      (WithPlaceEmbedding (P.E s) pe₁))
    (D₂ : GeometricFibreChart (σ₂.toRingHom.comp (σ₁.toRingHom.comp ι)) (D₀.model law)
      (WithPlaceEmbedding (WithPlaceEmbedding (P.E s) pe₁)
        (CMType.conjBy (E := WithPlaceEmbedding (P.E s) pe₁) σ₂).toPlaceEmbedding))
    (hD₁ : D₁.IsCMMarked) (hD₂ : D₂.IsCMMarked)
    (d : InfinitePlace (WithPlaceEmbedding (P.E s) pe₁) → ℂ)
    {i : (D₀.model law).chart} (hi : LandsIn (D₁.chart.point 0) ((D₀.model law).line.opens i)) :
    let E₁ := WithPlaceEmbedding (P.E s) pe₁
    let e := placeEquivOfRingEquiv E₁ σ₂
    let transport := fun (v : InfinitePlace E₁ × Unit → ℂ) p ↦
      σ₂ (v (e.symm p.1, p.2)) * d (e.symm p.1)
    (∀ v t u, IsTaylorArc (fun z : ℂ ↦ D₁.chart.point (z • v)) t →
      IsTaylorArc (fun z : ℂ ↦ D₂.chart.point (z • transport v)) u →
      specMap (FormalRay.trunc 2) ≫ specMap (PowerSeries.map σ₂.toRingHom) ≫ t =
        specMap (FormalRay.trunc 2) ≫ u) →
    ∀ v, PowerSeries.map σ₂.toRingHom (D₁.chart.basisTaylor i (fun z ↦ z • v)) =
      D₂.chart.basisTaylor i (fun z ↦ z • transport v) := by
  intro E₁ e transport first
  let M := D₀.model law
  let E₂ := WithPlaceEmbedding E₁ (CMType.conjBy (E := E₁) σ₂).toPlaceEmbedding
  let a : 𝓞 E₁ := traceOneStarInt (P.E s)
  let b : InfinitePlace E₁ × Unit → ℂ := fun p ↦ Φ p.1 (a : E₁)
  let : ModuleObj (𝓞 E₁) M.group := ‹ModuleObj (𝓞 (P.E s)) M.group›
  let : ModuleObj (𝓞 E₁) D₀.group := ‹ModuleObj (𝓞 (P.E s)) (D₀.model law).group›
  let : IsAbelianScheme D₀.group := D₀.abelian
  have hG_fib := cm_on_fibre (M := M) G.uniformization (traceOneStarInt (P.E s)) _ (hG (traceOneStarInt (P.E s)))
  have hD₁_fib := cm_on_fibre (M := M) D₁.uniformization a _ (hD₁ a)
  obtain ⟨bf, cf, hbf, hcf, hpic⟩ := conjugate_scalar_graph D₀.line σ₁ rfl G.uniformization D₁.uniformization
    a (cmActionFock (P.E s) Unit (traceOneStarInt (P.E s))) (cmActionFock E₁ Unit a) hG_fib hD₁_fib powers.1
  let L : (InfinitePlace E₁ × Unit → ℂ) →L[ℂ] (InfinitePlace E₂ × Unit → ℂ) :=
    ContinuousLinearMap.pi fun p ↦ d (e.symm p.1) • ContinuousLinearMap.proj (e.symm p.1, p.2)
  let F (z) := D₁.chart.basis z i / D₁.chart.basis 0 i
  let H (z) := D₂.chart.basis (L z) i / D₂.chart.basis 0 i
  have hzero {F_t : Type} [Field F_t] [CMType F_t] [WeilData F_t] {η : K →+* ℂ}
      (X : SignedCharts η M F_t) : X.point 0 = complexBase η ≫ M.origin := by
    let π0 : Over.mk (complexBase η) ⟶ Over.mk (𝟙 _) := Over.homMk (complexBase η)
    have h0 : π0 ≫ (0 : Over.mk (𝟙 _) ⟶ M.group) = 0 := by simp
    change (X.expMap 0).left = (π0 ≫ (0 : Over.mk (𝟙 _) ⟶ M.group)).left
    rw [map_zero, h0]
  have ho : specMap σ₂.toRingHom ≫ D₁.chart.point 0 = D₂.chart.point 0 := by
    rw [hzero D₁.chart, hzero D₂.chart, ← Category.assoc, ← Spec.map_comp]; rfl
  have hi' : LandsIn (D₂.chart.point 0) (M.line.opens i) := ho ▸ hi.comp _
  have h₁ : AnalyticAt ℂ F 0 := (D₁.chart.analytic 0 i hi).div_const
  have h₂ : AnalyticAt ℂ H 0 :=
    ((D₂.chart.analytic 0 i hi').comp_of_eq (L.analyticAt 0) L.map_zero).div_const
  have F₀ : F 0 = 1 := div_self (D₁.chart.nonzero 0 i hi)
  have H₀ : H 0 = 1 := by simpa only [H, L.map_zero] using div_self (D₂.chart.nonzero 0 i hi')
  let C (v : InfinitePlace E₁ × Unit → ℂ) := D₁.chart.basisTaylor i (fun z ↦ z • v)
  let B (v : InfinitePlace E₁ × Unit → ℂ) := D₂.chart.basisTaylor i (fun z ↦ z • transport v)
  have line (v : InfinitePlace E₁ × Unit → ℂ) :
      (taylorAtZero fun z : ℂ ↦ H (z • (σ₂ ∘ v))) = B v := by
    apply congrArg taylorAtZero
    funext z
    change D₂.chart.basis (L (z • _)) i / _ = D₂.chart.basis (z • _) i / _
    rw [map_smul]
    have eq : L (σ₂ ∘ v) = transport v := funext fun p ↦ mul_comm _ _
    rw [eq]
  let a₂ : 𝓞 E₂ := a
  have beta_a (v : InfinitePlace E₁ × Unit → ℂ) :
      transport (b * v) = cmActionFock E₂ Unit a₂ (transport v) := by
    funext p
    change σ₂ (Φ (e.symm p.1) (a : E₁) * v (e.symm p.1, p.2)) * d (e.symm p.1) =
      σ₂ (Φ (e.symm p.1) (a : E₁)) * (σ₂ (v (e.symm p.1, p.2)) * d (e.symm p.1))
    rw [map_mul, mul_assoc]
  have beta_1a (v : InfinitePlace E₁ × Unit → ℂ) :
      transport ((1 + b) * v) = cmActionFock E₂ Unit (1 + a₂) (transport v) := by
    funext p
    change σ₂ ((1 + Φ (e.symm p.1) (a : E₁)) * v (e.symm p.1, p.2)) * d (e.symm p.1) =
      σ₂ (Φ (e.symm p.1) (1 + (a : E₁))) * (σ₂ (v (e.symm p.1, p.2)) * d (e.symm p.1))
    rw [map_add, map_one, map_mul, mul_assoc]
  have twice (v : InfinitePlace E₁ × Unit → ℂ) : transport (2 • v) = 2 • transport v := by
    ext p
    simp only [transport, two_nsmul, Pi.add_apply, map_add, add_mul]
  have beta₁ (v : InfinitePlace E₁ × Unit → ℂ) : cmActionFock E₁ Unit a v = b * v := rfl
  have beta₂ (v : InfinitePlace E₁ × Unit → ℂ) : cmActionFock E₁ Unit (1 + a) v = (1 + b) * v := by
    ext p; simp [b, cmActionFock_apply, add_mul]
  let A_rd := D₁.nativeReading
  let B_rd := D₂.conjugateReading σ₂
  let π₁ := Limits.pullback.fst M.group.hom (complexBase (σ₁.toRingHom.comp ι))
  let L₁ := M.line.pull π₁
  have hp_tr : ((L₁.mul L₁).mul (L₁.pull bf)).picClass = (L₁.pull cf).picClass := hpic
  obtain ⟨rf, hrf⟩ := LineBundle.picClass_eq_iff.mp hp_tr
  have hbc : ∀ z, A_rd.point (cmActionFock E₁ Unit a z) = A_rd.point z ≫ bf := hbf
  have hcc (z : InfinitePlace E₁ × Unit → ℂ) : A_rd.point (cmActionFock E₁ Unit (1 + a) z) = A_rd.point z ≫ cf := by
    have he_add : cmActionFock E₁ Unit (1 + a) z = z + cmActionFock E₁ Unit a z := by simp
    exact he_add ▸ hcf z
  have src_act (r : 𝓞 E₁) (z : InfinitePlace E₁ × Unit → ℂ) :
      D₁.chart.expMap (cmActionFock E₁ Unit r z) = r • D₁.chart.expMap z := by
    rw [D₁.exp_eq]; exact hD₁ r z
  have dst_act (r : 𝓞 E₁) (z : InfinitePlace E₂ × Unit → ℂ) :
      D₂.chart.expMap (cmActionFock E₂ Unit (show 𝓞 E₂ from r) z) = r • D₂.chart.expMap z := by
    rw [D₂.exp_eq]; exact hD₂ r z
  have hb' : ∀ z, B_rd.point (cmActionFock E₂ Unit a₂ z) = B_rd.point z ≫ bf :=
    B_rd.transport_scalar a (src_act a) (dst_act a) bf hbc
  have hc' : ∀ z, B_rd.point (cmActionFock E₂ Unit (1 + a₂) z) = B_rd.point z ≫ cf :=
    B_rd.transport_scalar (1 + a) (src_act (1 + a)) (dst_act (1 + a)) cf hcc
  have tr : a + star a = 1 := by
    change traceOneStarInt (P.E s) + star (traceOneStarInt (P.E s)) = 1
    rw [star_traceOneStarInt]; abel
  have tr₂ : a₂ + star a₂ = 1 := tr
  have pair (v : InfinitePlace E₁ × Unit → ℂ) :
      (∃ r : PowerSeries ℂ, C (2 • v) = C v ^ 4 * r ∧ B (2 • v) = B v ^ 4 * PowerSeries.map σ₂.toRingHom r) ∧
      (∃ r : PowerSeries ℂ, C ((1 + b) * v) = C v ^ 2 * C (b * v) * r ∧
        B ((1 + b) * v) = B v ^ 2 * B (b * v) * PowerSeries.map σ₂.toRingHom r) := by
    have scale_fn {J : Type} (w : J → ℂ) (z : ℂ) : (2 * z) • w = 2 • (z • w) := by
      ext j; simp [two_mul, add_mul]
    let vv : ℂ → InfinitePlace E₁ × Unit → ℂ := fun z ↦ z • v
    let ww : ℂ → InfinitePlace E₂ × Unit → ℂ := fun z ↦ z • transport v
    have hvv : AnalyticAt ℂ vv 0 := analyticAt_id.smul analyticAt_const
    have hww : AnalyticAt ℂ ww 0 := analyticAt_id.smul analyticAt_const
    have hv₀ : vv 0 = 0 := zero_smul ..
    have hw₀ : ww 0 = 0 := zero_smul ..
    obtain ⟨x, hx⟩ := exists_taylorArc ((A_rd.holo (vv 0)).comp hvv)
    obtain ⟨y, hy⟩ := exists_taylorArc ((B_rd.holo (ww 0)).comp hww)
    have hx' : IsTaylorArc (fun z ↦ D₁.chart.point (vv z)) (x ≫ π₁) :=
      (show (fun z ↦ A_rd.point (vv z) ≫ π₁) = (fun z ↦ D₁.chart.point (vv z)) from
        funext fun z ↦ A_rd.project (vv z)) ▸ hx.comp π₁
    have hy' : IsTaylorArc (fun z ↦ D₂.chart.point (ww z)) (y ≫ π₁) :=
      (show (fun z ↦ B_rd.point (ww z) ≫ π₁) = (fun z ↦ D₂.chart.point (ww z)) from
        funext fun z ↦ B_rd.project (ww z)) ▸ hy.comp π₁
    have eqn : specMap (PowerSeries.map σ₂.toRingHom) ≫ (x ≫ π₁) = y ≫ π₁ :=
      D₁.chart.map_originTaylorArc_of_tangent σ₂.toRingHom D₂.chart
        (scale_fn v) (scale_fn _) hv₀ hw₀ hx' hy' (first v _ _ hx' hy')
    have eF : specMap (PowerSeries.map σ₂.toRingHom) ≫ x = y :=
      FibreReading.map_arc A_rd B_rd hx hy eqn
    have regFactor {Y : Scheme.{0}} {U : Y.Opens} (r : PointFn Y) (hr : r.IsRegularOn U)
        {v_f w_f : ℂ → (Spec (CommRingCat.of ℂ) ⟶ Y)} {x_a y_a}
        (hx_a : IsTaylorArc v_f x_a) (hy_a : IsTaylorArc w_f y_a) (hU : LandsIn (v_f 0) U)
        (heqn : specMap (PowerSeries.map σ₂.toRingHom) ≫ x_a = y_a) :
        PowerSeries.map σ₂.toRingHom (PowerSeries.C (r _ (v_f 0))⁻¹ * r _ x_a) =
          PowerSeries.C (r _ (w_f 0))⁻¹ * r _ y_a := by
      let m := PowerSeries.map σ₂.toRingHom
      have comm : specMap PowerSeries.constantCoeff ≫ specMap m =
          specMap σ₂.toRingHom ≫ specMap PowerSeries.constantCoeff := by
        rw [← Spec.map_comp, ← Spec.map_comp]; apply congrArg Spec.map; ext; rfl
      have centre : specMap σ₂.toRingHom ≫ v_f 0 = w_f 0 := by
        rw [← hx_a.at_zero, ← Category.assoc, ← comm, Category.assoc, heqn, hy_a.at_zero]
      have hc := hr (CommRingCat.ofHom σ₂.toRingHom) _ hU
      have ht := hr (CommRingCat.ofHom m) _ (hx_a _ _ hr hU).1
      rw [centre] at hc; rw [heqn] at ht
      rw [ht, hc, map_mul, PowerSeries.map_C, map_inv₀]; rfl
    constructor
    · let f2 := M.frame 2 (fun _ ↦ i, i)
      have hf2 := (M.cubical 2).1.1 (fun _ ↦ i, i)
      have hU2 := D₁.chart.frame_lands (N := 2) hi (by simpa using hi)
      have hmap2 := regFactor f2 hf2 hx' hy' (hv₀ ▸ hU2) eqn
      simp only [hv₀, hw₀] at hmap2
      have h1_dbl := D₁.chart.basisTaylor_double i hi hvv hv₀ hx'
      have h2_dbl := D₂.chart.basisTaylor_double i hi' hww hw₀ hy'
      refine ⟨PowerSeries.C (f2 _ (D₁.chart.point 0))⁻¹ * f2 _ (x ≫ π₁), ?_, ?_⟩
      · simpa only [C, vv, smul_comm (2 : ℕ)] using h1_dbl
      · simpa only [B, ww, twice, smul_comm (2 : ℕ), hmap2] using h2_dbl
    · have e₁_tr := A_rd.traceFactor a tr hbc hcc hrf hi hvv hv₀ hx
      have e₂_tr := B_rd.traceFactor a₂ tr₂ hb' hc' hrf hi' hww hw₀ hy
      let j := (((i, i), i), i)
      have hiA := A_rd.lands.mpr hi
      have hU_tr : LandsIn (A_rd.point 0) ((((L₁.mul L₁).mul (L₁.pull bf)).mul (L₁.pull cf).inv).opens j) :=
        landsIn_inf.mpr ⟨landsIn_inf.mpr ⟨landsIn_inf.mpr ⟨hiA, hiA⟩,
          landsIn_preimage.mpr ((hbc 0) ▸ (by simpa only [map_zero] using hiA))⟩,
          landsIn_preimage.mpr ((hcc 0) ▸ (by simpa only [map_zero] using hiA))⟩
      have hmap_tr := regFactor (rf j) (hrf.1.1 j) hx hy (hv₀ ▸ hU_tr) eF
      simp only [hv₀, hw₀] at hmap_tr
      refine ⟨PowerSeries.C (rf j (CommRingCat.of ℂ) (A_rd.point 0))⁻¹ *
          rf j (CommRingCat.of (PowerSeries ℂ)) x, ?_, ?_⟩
      · simpa only [C, vv, ← beta₁, ← beta₂, map_smul, j] using e₁_tr
      · rw [hmap_tr]
        simpa only [B, ww, beta_a, beta_1a, map_smul, j] using e₂_tr
  have all := map_taylor_of_traceOne_factors σ₂ h₁ h₂ F₀ H₀ b
    (fun p q ↦ hsep p.1 q.1)
  dsimp only at all
  simp only [line] at all
  exact all (fun w ↦ (pair w).1) (fun w ↦ (pair w).2)

/-- **Generalized trace-one basis-Taylor equation on ANY intermediate mixed conjugate CM type**
`E₁ := WithPlaceEmbedding (P.E s) (CMType.conjBy σ₁).toPlaceEmbedding`, using ONLY the native
stage's `powers.1` (`HasTraceOnePicardLaw` on `G` over `P.E s`) transported via
`conjugate_scalar_graph`! -/
theorem map_basisTaylor_of_traceOne_on_conjBy
    {P : Parameters k} {s : ℕ} {K : Type} [Field K] [NumberField K] {ι : K →+* ℂ}
    {D₀ : PrincipalThetaModel K} (law : D₀.line.picClass.ParallelogramLaw)
    [ModuleObj (𝓞 (P.E s)) (D₀.model law).group]
    (G : GeometricFibreChart ι (D₀.model law) (P.E s)) (hG : G.IsCMMarked)
    (powers : HasMarkedThetaPowers (E := P.E s) D₀ G.uniformization)
    (σ₁ σ₂ : ℂ ≃+* ℂ)
    [W₁ : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₁).toPlaceEmbedding)]
    [W₂ : WeilData (WithPlaceEmbedding (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₁).toPlaceEmbedding)
      (CMType.conjBy (E := WithPlaceEmbedding (P.E s) (CMType.conjBy σ₁).toPlaceEmbedding) σ₂).toPlaceEmbedding)]
    (D₁ : GeometricFibreChart (σ₁.toRingHom.comp ι) (D₀.model law)
      (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₁).toPlaceEmbedding))
    (D₂ : GeometricFibreChart (σ₂.toRingHom.comp (σ₁.toRingHom.comp ι)) (D₀.model law)
      (WithPlaceEmbedding (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₁).toPlaceEmbedding)
        (CMType.conjBy (E := WithPlaceEmbedding (P.E s) (CMType.conjBy σ₁).toPlaceEmbedding) σ₂).toPlaceEmbedding))
    (hD₁ : D₁.IsCMMarked) (hD₂ : D₂.IsCMMarked)
    (d : InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₁).toPlaceEmbedding) → ℂ)
    {i : (D₀.model law).chart} (hi : LandsIn (D₁.chart.point 0) ((D₀.model law).line.opens i)) :
    let E₁ := WithPlaceEmbedding (P.E s) (CMType.conjBy σ₁).toPlaceEmbedding
    let e := placeEquivOfRingEquiv E₁ σ₂
    let transport := fun (v : InfinitePlace E₁ × Unit → ℂ) p ↦
      σ₂ (v (e.symm p.1, p.2)) * d (e.symm p.1)
    (∀ v t u, IsTaylorArc (fun z : ℂ ↦ D₁.chart.point (z • v)) t →
      IsTaylorArc (fun z : ℂ ↦ D₂.chart.point (z • transport v)) u →
      specMap (FormalRay.trunc 2) ≫ specMap (PowerSeries.map σ₂.toRingHom) ≫ t =
        specMap (FormalRay.trunc 2) ≫ u) →
    ∀ v, PowerSeries.map σ₂.toRingHom (D₁.chart.basisTaylor i (fun z ↦ z • v)) =
      D₂.chart.basisTaylor i (fun z ↦ z • transport v) :=
  map_basisTaylor_of_traceOne_on_pe law G hG powers σ₁ σ₂ (CMType.conjBy σ₁).toPlaceEmbedding
    (markedTraceOne_separates_on_conjBy P s σ₁) D₁ D₂ hD₁ hD₂ d hi

private lemma unnest_leg2_data
    {E : Type} [Field E] [CMType E]
    (pe₁ pe₂ : PlaceEmbedding E)
    (W₁ : WeilData (WithPlaceEmbedding E pe₁))
    (W₂ : WeilData (WithPlaceEmbedding E pe₂))
    (u : (Ô (WithPlaceEmbedding E pe₁))ˣ)
    (σ₂ : ℂ ≃+* ℂ)
    (t₁ : InfinitePlace (WithPlaceEmbedding E pe₁) → ℂ)
    (t₂ : InfinitePlace (WithPlaceEmbedding (WithPlaceEmbedding E pe₁) (nestPlaceEmbedding pe₁ pe₂)) → ℂ)
    (F₂ : @𝒮 (WithPlaceEmbedding (WithPlaceEmbedding E pe₁) (nestPlaceEmbedding pe₁ pe₂))
      _ _ ((nestWeilData pe₁ W₂).reframe (reindexUnitNest pe₁ pe₂ u)) Unit _ _ 1
      (stdSpace (WithPlaceEmbedding (WithPlaceEmbedding E pe₁) (nestPlaceEmbedding pe₁ pe₂)) Unit))
    (hsd₂ : ∀ z : 𝔸f (WithPlaceEmbedding E pe₁),
      σ₂ (@stdLattice.selfDualAddChar (WithPlaceEmbedding E pe₁) _ _ W₁ z) =
        @stdLattice.selfDualAddChar (WithPlaceEmbedding (WithPlaceEmbedding E pe₁) (nestPlaceEmbedding pe₁ pe₂))
          _ _ ((nestWeilData pe₁ W₂).reframe (reindexUnitNest pe₁ pe₂ u)) z)
    (hsemi₂ : ∀ z : 𝔸f (WithPlaceEmbedding E pe₁), z ∈ Ô (WithPlaceEmbedding E pe₁) →
      σ₂ (@stdLattice.semichar (WithPlaceEmbedding E pe₁) Unit _ _ W₁ _ (fun _ : Unit ↦ z)) =
        @stdLattice.semichar (WithPlaceEmbedding (WithPlaceEmbedding E pe₁) (nestPlaceEmbedding pe₁ pe₂))
          Unit _ _ ((nestWeilData pe₁ W₂).reframe (reindexUnitNest pe₁ pe₂ u)) _ (fun _ : Unit ↦ z))
    (ht₂ : ∀ w, t₂ w ≠ 0)
    (hF₂ : F₂ ∈ @Space.finitePart (WithPlaceEmbedding (WithPlaceEmbedding E pe₁) (nestPlaceEmbedding pe₁ pe₂))
      _ _ ((nestWeilData pe₁ W₂).reframe (reindexUnitNest pe₁ pe₂ u)) Unit _ _ 1
      (stdSpace (WithPlaceEmbedding (WithPlaceEmbedding E pe₁) (nestPlaceEmbedding pe₁ pe₂)) Unit))
    (hJ₂ :
      let E₁ := WithPlaceEmbedding E pe₁
      let E₂_n := WithPlaceEmbedding E₁ (nestPlaceEmbedding pe₁ pe₂)
      ∀ x : Unit → 𝔸f E,
        @Space.IsJetConjugateToPi E₁ _ _ W₁ Unit _ _ 1 (stdSpace E₁ Unit)
          E₂_n _ _ ((nestWeilData pe₁ W₂).reframe (reindexUnitNest pe₁ pe₂ u)) (stdSpace E₂_n Unit) (σ₂ : ℂ →+* ℂ)
          (placeEquivOfRingEquiv E₁ σ₂) t₁ t₂
          (@Space.ϱ E₁ _ _ W₁ Unit _ _ 1 (stdSpace E₁ Unit) (@finVec E₁ _ _ W₁ Unit x)
            (@Space.vacElem E₁ _ _ W₁ Unit _ _ 1 (stdSpace E₁ Unit)))
          (@Space.ϱ E₂_n _ _ ((nestWeilData pe₁ W₂).reframe (reindexUnitNest pe₁ pe₂ u)) Unit _ _ 1 (stdSpace E₂_n Unit)
            (@finVec E₂_n _ _ ((nestWeilData pe₁ W₂).reframe (reindexUnitNest pe₁ pe₂ u)) Unit x) F₂)) :
    let E₁ := WithPlaceEmbedding E pe₁
    let E₂ := WithPlaceEmbedding E pe₂
    ∃ (t₂' : InfinitePlace E₂ → ℂ)
      (F₂' : @𝒮 E₂ _ _ (W₂.reframe (reindexUnit pe₂ u)) Unit _ _ 1 (stdSpace E₂ Unit)),
      (∀ z : 𝔸f E,
        σ₂ (@stdLattice.selfDualAddChar E₁ _ _ W₁ z) =
          @stdLattice.selfDualAddChar E₂ _ _ (W₂.reframe (reindexUnit pe₂ u)) z) ∧
      (∀ z : 𝔸f E, z ∈ Ô E →
        σ₂ (@stdLattice.semichar E₁ Unit _ _ W₁ _ (fun _ : Unit ↦ z)) =
          @stdLattice.semichar E₂ Unit _ _ (W₂.reframe (reindexUnit pe₂ u)) _ (fun _ : Unit ↦ z)) ∧
      (∀ w, t₂' w ≠ 0) ∧
      F₂' ∈ @Space.finitePart E₂ _ _ (W₂.reframe (reindexUnit pe₂ u)) Unit _ _ 1 (stdSpace E₂ Unit) ∧
      (∀ x : Unit → 𝔸f E,
        @Space.IsJetConjugateToPi E₁ _ _ W₁ Unit _ _ 1 (stdSpace E₁ Unit)
          E₂ _ _ (W₂.reframe (reindexUnit pe₂ u)) (stdSpace E₂ Unit) (σ₂ : ℂ →+* ℂ)
          (reindexPlaceEquiv pe₂ (placeEquivOfRingEquiv E₁ σ₂)) t₁ t₂'
          (@Space.ϱ E₁ _ _ W₁ Unit _ _ 1 (stdSpace E₁ Unit) (@finVec E₁ _ _ W₁ Unit x)
            (@Space.vacElem E₁ _ _ W₁ Unit _ _ 1 (stdSpace E₁ Unit)))
          (@Space.ϱ E₂ _ _ (W₂.reframe (reindexUnit pe₂ u)) Unit _ _ 1 (stdSpace E₂ Unit)
            (@finVec E₂ _ _ (W₂.reframe (reindexUnit pe₂ u)) Unit x) F₂')) :=
  ⟨t₂, F₂, hsd₂, hsemi₂, ht₂, hF₂, hJ₂⟩

private theorem leg2_jetConj_of_calibrated_chart_pe
    {P : Parameters k} {s : ℕ} {K : Type} [Field K] [NumberField K] {ι : K →+* ℂ}
    {D₀ : PrincipalThetaModel K} (law : D₀.line.picClass.ParallelogramLaw)
    [ModuleObj (𝓞 (P.E s)) (D₀.model law).group]
    (G : GeometricFibreChart ι (D₀.model law) (P.E s)) (hG : G.IsCMMarked)
    (powers : HasMarkedThetaPowers (E := P.E s) D₀ G.uniformization)
    (σ₁ σ₂ : ℂ ≃+* ℂ)
    (pe₁ : PlaceEmbedding (P.E s))
    (hsep : ∀ v w : InfinitePlace (WithPlaceEmbedding (P.E s) pe₁),
      pe₁.Φ v (traceOneStarInt (P.E s) : P.E s) + pe₁.Φ w (traceOneStarInt (P.E s) : P.E s) ≠ 1)
    (W₁ : WeilData (WithPlaceEmbedding (P.E s) pe₁))
    (t₁ : InfinitePlace (WithPlaceEmbedding (P.E s) pe₁) → ℂ)
    (ht₁ : ∀ w, t₁ w ≠ 0)
    (D₁ : letI := W₁
      GeometricFibreChart (σ₁.toRingHom.comp ι) (D₀.model law) (WithPlaceEmbedding (P.E s) pe₁))
    (hD₁ : letI := W₁; D₁.IsCMMarked)
    (pe_t : PlaceEmbedding (WithPlaceEmbedding (P.E s) pe₁))
    (hpe_t : pe_t = (CMType.conjBy (E := WithPlaceEmbedding (P.E s) pe₁) σ₂).toPlaceEmbedding)
    (W_t : WeilData (WithPlaceEmbedding (WithPlaceEmbedding (P.E s) pe₁) pe_t))
    (D_t : letI := W_t
      GeometricFibreChart (σ₂.toRingHom.comp (σ₁.toRingHom.comp ι))
        (D₀.model law) (WithPlaceEmbedding (WithPlaceEmbedding (P.E s) pe₁) pe_t))
    (hDt : letI := W_t; letI : ModuleObj (𝓞 (WithPlaceEmbedding (P.E s) pe₁)) (D₀.model law).group :=
        ‹ModuleObj (𝓞 (P.E s)) (D₀.model law).group›; D_t.IsCMMarked)
    (hcent_t : letI := W₁; letI := W_t; D₁.chart.MatchesDivisionCentres (pe := pe_t) σ₂ D_t.chart) :
    let E₁ := WithPlaceEmbedding (P.E s) pe₁
    ∃ (t₂ : InfinitePlace (WithPlaceEmbedding E₁ pe_t) → ℂ)
      (F₂ : @𝒮 (WithPlaceEmbedding E₁ pe_t) _ _ W_t Unit _ _ 1
        (stdSpace (WithPlaceEmbedding E₁ pe_t) Unit)),
      (∀ w, t₂ w ≠ 0) ∧
      F₂ ∈ @Space.finitePart (WithPlaceEmbedding E₁ pe_t) _ _ W_t Unit _ _ 1
        (stdSpace (WithPlaceEmbedding E₁ pe_t) Unit) ∧
      (∀ x : Unit → 𝔸f (P.E s),
        @Space.IsJetConjugateToPi E₁ _ _ W₁ Unit _ _ 1 (stdSpace E₁ Unit)
          (WithPlaceEmbedding E₁ pe_t) _ _ W_t (stdSpace (WithPlaceEmbedding E₁ pe_t) Unit)
          (σ₂ : ℂ →+* ℂ) (placeEquivOfRingEquiv E₁ σ₂) t₁ t₂
          (@Space.ϱ E₁ _ _ W₁ Unit _ _ 1 (stdSpace E₁ Unit) (@finVec E₁ _ _ W₁ Unit x)
            (@Space.vacElem E₁ _ _ W₁ Unit _ _ 1 (stdSpace E₁ Unit)))
          (@Space.ϱ (WithPlaceEmbedding E₁ pe_t) _ _ W_t Unit _ _ 1
            (stdSpace (WithPlaceEmbedding E₁ pe_t) Unit)
            (@finVec (WithPlaceEmbedding E₁ pe_t) _ _ W_t Unit x) F₂)) := by
  subst hpe_t
  let E₁ := WithPlaceEmbedding (P.E s) pe₁
  let pe₂' : PlaceEmbedding E₁ := (CMType.conjBy (E := E₁) σ₂).toPlaceEmbedding
  let : ModuleObj (𝓞 E₁) (D₀.model law).group := ‹ModuleObj (𝓞 (P.E s)) (D₀.model law).group›
  let : WeilData E₁ := W₁
  let : WeilData (WithPlaceEmbedding E₁ pe₂') := W_t
  let A₂ : D₁.chart.CMTangentMarking σ₂ D_t.chart :=
    ⟨D₁.immersive_point, D_t.immersive_point,
      fun a z ↦ by rw [D₁.exp_eq]; exact hD₁ a z,
      fun a z ↦ by rw [D_t.exp_eq]; exact hDt a z,
      powers.relativeDimension⟩
  obtain ⟨i, hi⟩ := D₀.line.exists_landsIn (D₁.chart.point 0)
  have hq : ∀ n : InfinitePlace E₁ × Unit → ℕ,
      σ₂ (PowerSeries.coeff 2 (D₁.chart.basisTaylor i (jetRay t₁ n))) =
        PowerSeries.coeff 2 (D_t.chart.basisTaylor i
          (jetRay (A₂.scale t₁) (fun q ↦ n ((placeEquivOfRingEquiv E₁ σ₂).symm q.1, q.2)))) := by
    intro n
    let e₂ := placeEquivOfRingEquiv E₁ σ₂
    let v : InfinitePlace E₁ × Unit → ℂ := fun p ↦ t₁ p.1 * n p
    let scales := D₁.chart.exists_cm_tangent_scales σ₂ D_t.chart A₂.source_immersive A₂.target_immersive
      A₂.source_action A₂.target_action A₂.dimension
    have he := map_basisTaylor_of_traceOne_on_pe law G hG powers σ₁ σ₂ pe₁ hsep D₁ D_t hD₁ hDt
      scales.choose hi scales.choose_spec.2 v
    have srcRay : (fun z : ℂ ↦ z • v) = jetRay t₁ n := by
      ext z p; dsimp [v, jetRay]; ring
    have dstRay : (fun z : ℂ ↦ z • (fun p : InfinitePlace E₁ × Unit ↦
        σ₂ (v (e₂.symm p.1, p.2)) * scales.choose (e₂.symm p.1))) =
        jetRay (A₂.scale t₁) (fun q ↦ n (e₂.symm q.1, q.2)) := by
      ext z p
      simp only [jetRay, SignedCharts.CMTangentMarking.scale, v, map_mul, map_natCast,
        Pi.smul_apply, smul_eq_mul]
      change z * (σ₂ _ * _ * scales.choose _) = σ₂ _ * scales.choose _ * (z * _)
      ring
    have basisEq := (congrArg (fun ray ↦ PowerSeries.map σ₂.toRingHom
      (D₁.chart.basisTaylor i ray)) srcRay.symm).trans (he.trans
        (congrArg (D_t.chart.basisTaylor i) dstRay))
    exact congrArg (PowerSeries.coeff 2) basisEq
  obtain ⟨a_sec, ha_sec⟩ := (stdSpace E₁ Unit).isThetaFunction_iff.mp
    (D₁.chart.isThetaFunction D₀.isSection)
  have ha_ne : a_sec ≠ 0 := by
    intro ha0
    have hsurj := (markedExpMapOfBaseChange_spec (M := D₀.model law)
      (isGroupBaseChange_counit (A := D₀.group) (O := ℤ) (complexBase (σ₁.toRingHom.comp ι)))
      D₁.uniformization).2.2
    obtain ⟨z, j, hj, hv⟩ := D₀.exists_nonzero_complex_reading D₁.chart.expMap (D₁.exp_eq ▸ hsurj)
    have hz := congrFun ha_sec z
    rw [ha0, zero_smul, Pi.zero_apply, D₁.chart.sectionFunction_eq D₀.isSection hj] at hz
    exact mul_ne_zero (D₁.chart.nonzero z j hj) hv hz.symm
  obtain ⟨F₂, hF₂, hJ₂⟩ := ERH.ConjugateDatum.exists_finitePart_of_marked_section D₀.isSection
    D₁.chart σ₂ D_t.chart ha_ne ha_sec.symm (placeEquivOfRingEquiv E₁ σ₂) t₁ (A₂.scale t₁)
    (β := AddMonoidHom.id (𝔸f E₁)) continuous_id
    (A₂.originRays t₁ hi hq) (hcent_t.phases D₁.chart σ₂ D_t.chart)
  exact ⟨A₂.scale t₁, F₂, A₂.scale_ne ht₁, hF₂, hJ₂⟩

private theorem leg2_comp_of_calibrated_chart_pe
    {P : Parameters k} {s : ℕ} {K : Type} [Field K] [NumberField K] {ι : K →+* ℂ}
    {s₀ : P.Φ s → ℂ} (hs₀ : ∀ u : P.Φ s, s₀ u ≠ 0)
    {D₀ : PrincipalThetaModel K} (law : D₀.line.picClass.ParallelogramLaw)
    [ModuleObj (𝓞 (P.E s)) (D₀.model law).group]
    (G : GeometricFibreChart ι (D₀.model law) (P.E s)) (hG : G.IsCMMarked)
    (powers : HasMarkedThetaPowers (E := P.E s) D₀ G.uniformization)
    (σ₁ σ₂ : ℂ ≃+* ℂ)
    (pe₁ pe₂ : PlaceEmbedding (P.E s))
    (e₁ : P.Φ s ≃ InfinitePlace (WithPlaceEmbedding (P.E s) pe₁))
    (e₁₂ : P.Φ s ≃ InfinitePlace (WithPlaceEmbedding (P.E s) pe₂))
    (he_comp : ∀ u : P.Φ s,
      (reindexPlaceEquiv pe₂ (placeEquivOfRingEquiv (WithPlaceEmbedding (P.E s) pe₁) σ₂) (e₁ u) :
        InfinitePlace (P.E s)) = e₁₂ u)
    (hpe : nestPlaceEmbedding pe₁ pe₂ =
      (CMType.conjBy (E := WithPlaceEmbedding (P.E s) pe₁) σ₂).toPlaceEmbedding)
    (hsep : ∀ v w : InfinitePlace (WithPlaceEmbedding (P.E s) pe₁),
      pe₁.Φ v (traceOneStarInt (P.E s) : P.E s) + pe₁.Φ w (traceOneStarInt (P.E s) : P.E s) ≠ 1)
    (W₁ : WeilData (WithPlaceEmbedding (P.E s) pe₁))
    (t₁ : InfinitePlace (WithPlaceEmbedding (P.E s) pe₁) → ℂ)
    (hsd₁ : ∀ z : 𝔸f (P.E s), σ₁ (stdLattice.selfDualAddChar (P.E s) z) =
      @stdLattice.selfDualAddChar (WithPlaceEmbedding (P.E s) pe₁) _ _ W₁ z)
    (hsemi₁ : ∀ z : 𝔸f (P.E s), z ∈ Ô (P.E s) →
      σ₁ (stdLattice.semichar (E := P.E s) (fun _ : Unit ↦ z)) =
        @stdLattice.semichar (WithPlaceEmbedding (P.E s) pe₁) Unit _ _ W₁ _ (fun _ : Unit ↦ z))
    (ht₁ : ∀ w, t₁ w ≠ 0)
    {F₁ : @𝒮 (WithPlaceEmbedding (P.E s) pe₁) _ _ W₁ Unit _ _ 1
      (stdSpace (WithPlaceEmbedding (P.E s) pe₁) Unit)}
    (hF₁ : F₁ ∈ @Space.finitePart (WithPlaceEmbedding (P.E s) pe₁) _ _ W₁ Unit _ _ 1
      (stdSpace (WithPlaceEmbedding (P.E s) pe₁) Unit))
    (hJ₁ : ∀ x : Unit → 𝔸f (P.E s),
      @Space.IsJetConjugateToPi (P.E s) _ _ _ Unit _ _ 1 (stdSpace (P.E s) Unit)
        (WithPlaceEmbedding (P.E s) pe₁) _ _ W₁ (stdSpace (WithPlaceEmbedding (P.E s) pe₁) Unit)
        (σ₁ : ℂ →+* ℂ) e₁ s₀ t₁
        ((stdSpace (P.E s) Unit).ϱ (finVec x) (stdSpace (P.E s) Unit).vacElem)
        (@Space.ϱ (WithPlaceEmbedding (P.E s) pe₁) _ _ W₁ Unit _ _ 1
          (stdSpace (WithPlaceEmbedding (P.E s) pe₁) Unit)
          (@finVec (WithPlaceEmbedding (P.E s) pe₁) _ _ W₁ Unit x) F₁))
    (D₁ : letI := W₁
      GeometricFibreChart (σ₁.toRingHom.comp ι) (D₀.model law) (WithPlaceEmbedding (P.E s) pe₁))
    (hD₁ : letI := W₁; D₁.IsCMMarked)
    (T₂ : WeilData (WithPlaceEmbedding (P.E s) pe₂))
    (B₂ : letI := T₂
      GeometricFibreChart ((σ₂ * σ₁).toRingHom.comp ι) (D₀.model law) (WithPlaceEmbedding (P.E s) pe₂))
    (hB₂ : letI := T₂; B₂.IsCMMarked) :
    let E₁ := WithPlaceEmbedding (P.E s) pe₁
    let E₂ := WithPlaceEmbedding (P.E s) pe₂
    letI : ModuleObj (𝓞 E₁) (D₀.model law).group := ‹ModuleObj (𝓞 (P.E s)) (D₀.model law).group›
    letI : WeilData E₁ := W₁
    letI : WeilData (WithPlaceEmbedding E₁ (nestPlaceEmbedding pe₁ pe₂)) := nestWeilData pe₁ T₂
    let u₂ := (existsUnique_conjugateTorsionUnit (pe := nestPlaceEmbedding pe₁ pe₂) σ₂ D₁
      (nestGeometricFibreChart pe₁ B₂) hD₁ (nestIsCMMarked pe₁ hB₂)).choose
    let W₂ := T₂.reframe (reindexUnit pe₂ u₂)
    ∃ t₂ : InfinitePlace E₂ → ℂ,
      (∀ z : 𝔸f (P.E s),
        (σ₂ * σ₁ : ℂ ≃+* ℂ) (stdLattice.selfDualAddChar (P.E s) z) =
          @stdLattice.selfDualAddChar E₂ _ _ W₂ z) ∧
      (∀ z : 𝔸f (P.E s), z ∈ Ô (P.E s) →
        (σ₂ * σ₁ : ℂ ≃+* ℂ) (stdLattice.semichar (E := P.E s) (fun _ : Unit ↦ z)) =
          @stdLattice.semichar E₂ Unit _ _ W₂ _ (fun _ : Unit ↦ z)) ∧
      (∀ w, t₂ w ≠ 0) ∧
      ∃ F_comp : @𝒮 E₂ _ _ W₂ Unit _ _ 1 (stdSpace E₂ Unit),
        F_comp ∈ @Space.finitePart E₂ _ _ W₂ Unit _ _ 1 (stdSpace E₂ Unit) ∧
        (∀ x : Unit → 𝔸f (P.E s),
          @Space.IsJetConjugateToPi (P.E s) _ _ _ Unit _ _ 1 (stdSpace (P.E s) Unit)
            E₂ _ _ W₂ (stdSpace E₂ Unit) ((σ₂ * σ₁ : ℂ ≃+* ℂ) : ℂ →+* ℂ) e₁₂ s₀ t₂
            ((stdSpace (P.E s) Unit).ϱ (finVec x) (stdSpace (P.E s) Unit).vacElem)
            (@Space.ϱ E₂ _ _ W₂ Unit _ _ 1 (stdSpace E₂ Unit) (@finVec E₂ _ _ W₂ Unit x) F_comp)) := by
  let E₁ := WithPlaceEmbedding (P.E s) pe₁
  let E₂ := WithPlaceEmbedding (P.E s) pe₂
  let pe₂_nest : PlaceEmbedding E₁ := nestPlaceEmbedding pe₁ pe₂
  let : ModuleObj (𝓞 E₁) (D₀.model law).group := ‹ModuleObj (𝓞 (P.E s)) (D₀.model law).group›
  let : WeilData E₁ := W₁
  let B₂_n := nestGeometricFibreChart pe₁ B₂
  have hB₂_n : letI : WeilData (WithPlaceEmbedding E₁ pe₂_nest) := nestWeilData pe₁ T₂; B₂_n.IsCMMarked :=
    nestIsCMMarked pe₁ hB₂
  let u₂ := (letI : WeilData (WithPlaceEmbedding E₁ pe₂_nest) := nestWeilData pe₁ T₂
    existsUnique_conjugateTorsionUnit (pe := pe₂_nest) σ₂ D₁ B₂_n hD₁ hB₂_n).choose
  let D₂ := (letI : WeilData (WithPlaceEmbedding E₁ pe₂_nest) := nestWeilData pe₁ T₂
    B₂_n.reframe (reindexUnitNest pe₁ pe₂ u₂))
  have hcentres := calibrated_division_centres (E := E₁) (pe := pe₂_nest)
    (W := nestWeilData pe₁ T₂) σ₂ D₁ B₂_n hD₁ hB₂_n
  obtain ⟨hsd₂, signs₂⟩ := SignedCharts.MatchesDivisionCentres.map_characters
    (E := E₁) (pe := pe₂_nest) (W := (nestWeilData pe₁ T₂).reframe (reindexUnitNest pe₁ pe₂ u₂))
    D₁ σ₂ D₂ hcentres law
  obtain ⟨t₂_n, F₂_n, ht₂_n, hF₂_n, hJ₂_n⟩ :=
    leg2_jetConj_of_calibrated_chart_pe law G hG powers σ₁ σ₂ pe₁ hsep W₁ t₁ ht₁ D₁ hD₁
      pe₂_nest hpe ((nestWeilData pe₁ T₂).reframe (reindexUnitNest pe₁ pe₂ u₂)) D₂ hB₂_n hcentres
  obtain ⟨t₂, F₂, hsd₂', hsemi₂', ht₂, hF₂, hJ₂⟩ :=
    unnest_leg2_data pe₁ pe₂ W₁ T₂ u₂ σ₂ t₁ t₂_n F₂_n
      hsd₂ (fun z hz ↦ signs₂ (fun _ : Unit ↦ z) (fun _ ↦ hz)) ht₂_n hF₂_n hJ₂_n
  have hsd_c (z : 𝔸f (P.E s)) :
      (σ₂ * σ₁ : ℂ ≃+* ℂ) (stdLattice.selfDualAddChar (P.E s) z) =
        @stdLattice.selfDualAddChar E₂ _ _ (T₂.reframe (reindexUnit pe₂ u₂)) z := by
    change σ₂ (σ₁ (stdLattice.selfDualAddChar (P.E s) z)) = _
    rw [hsd₁ z, hsd₂' z]
  have hsemi_c (z : 𝔸f (P.E s)) (hz : z ∈ Ô (P.E s)) :
      (σ₂ * σ₁ : ℂ ≃+* ℂ) (stdLattice.semichar (E := P.E s) (fun _ : Unit ↦ z)) =
        @stdLattice.semichar E₂ Unit _ _ (T₂.reframe (reindexUnit pe₂ u₂)) _ (fun _ : Unit ↦ z) := by
    change σ₂ (σ₁ (stdLattice.semichar (E := P.E s) (fun _ : Unit ↦ z))) = _
    rw [hsemi₁ z hz, hsemi₂' z hz]
  obtain ⟨F_comp, hF_comp, hJ_comp⟩ :=
    exists_rankOne_vacuum_comp_pe pe₁ pe₂ W₁ (T₂.reframe (reindexUnit pe₂ u₂))
      (e₁ := e₁) (e₂ := reindexPlaceEquiv pe₂ (placeEquivOfRingEquiv E₁ σ₂))
      (e₁₂ := e₁₂) he_comp hs₀ ht₁ ht₂ hsd₁ hsd₂' hsemi₁ hsemi₂' hF₁ hJ₁ hF₂ hJ₂
  exact ⟨t₂, hsd_c, hsemi_c, ht₂, F_comp, hF_comp, hJ_comp⟩

/-- **Two-step chosen-frame composition of a Leg-1 `IsExistentialCosetTransition` with a Leg-2
calibrated geometric chart transition `(D₁ →_{σ₂} D₂)` (ZERO `hsd₂`, ZERO `hq`, ZERO bottom
descent, ZERO `W_tate`):**
Given any Leg-1 `IsExistentialCosetTransition P s s₀ σ₁ W₁ t₁` realized on a CM-marked chart
`D₁` over `E₁`, and any Leg-2 CM-marked chart `B₂` over `E₂`, reframing `B₂` by its unique
relative torsion unit `u₂` produces
`IsExistentialCosetTransition P s s₀ (σ₂ * σ₁) (T₂.reframe u₂) (A₂.scale t₁)` via `erh-22`'s
`SignedCharts.MatchesDivisionCentres.map_characters` (`PKT-q202`)! -/
theorem exists_existentialCosetTransition_comp_calibrated_chart
    {P : Parameters k} {s : ℕ} {K : Type} [Field K] [NumberField K] {ι : K →+* ℂ}
    {s₀ : P.Φ s → ℂ} (hs₀ : ∀ u : P.Φ s, s₀ u ≠ 0)
    {D₀ : PrincipalThetaModel K} (law : D₀.line.picClass.ParallelogramLaw)
    [ModuleObj (𝓞 (P.E s)) (D₀.model law).group]
    (G : GeometricFibreChart ι (D₀.model law) (P.E s)) (hG : G.IsCMMarked)
    (powers : HasMarkedThetaPowers (E := P.E s) D₀ G.uniformization)
    (σ₁ σ₂ : ℂ ≃+* ℂ)
    (W₁ : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₁).toPlaceEmbedding))
    (t₁ : InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₁).toPlaceEmbedding) → ℂ)
    (hleg1 : IsExistentialCosetTransition P s s₀ σ₁ W₁ t₁)
    (D₁ : letI := W₁
      GeometricFibreChart (σ₁.toRingHom.comp ι) (D₀.model law)
        (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₁).toPlaceEmbedding))
    (hD₁ : letI := W₁; D₁.IsCMMarked)
    (T₂ : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy (σ₂ * σ₁)).toPlaceEmbedding))
    (B₂ : letI := T₂
      GeometricFibreChart ((σ₂ * σ₁).toRingHom.comp ι) (D₀.model law)
        (WithPlaceEmbedding (P.E s) (CMType.conjBy (σ₂ * σ₁)).toPlaceEmbedding))
    (hB₂ : letI := T₂; B₂.IsCMMarked) :
    let pe₁ := (CMType.conjBy (E := P.E s) σ₁).toPlaceEmbedding
    let pe₂ := (CMType.conjBy (E := P.E s) (σ₂ * σ₁)).toPlaceEmbedding
    let E₁ := WithPlaceEmbedding (P.E s) pe₁
    let E₂ := WithPlaceEmbedding (P.E s) pe₂
    letI : ModuleObj (𝓞 E₁) (D₀.model law).group := ‹ModuleObj (𝓞 (P.E s)) (D₀.model law).group›
    letI : WeilData E₁ := W₁
    letI : WeilData (WithPlaceEmbedding E₁ (nestPlaceEmbedding pe₁ pe₂)) :=
      nestWeilData pe₁ T₂
    let u₂ := (existsUnique_conjugateTorsionUnit (pe := nestPlaceEmbedding pe₁ pe₂) σ₂ D₁
      (nestGeometricFibreChart pe₁ B₂) hD₁ (nestIsCMMarked pe₁ hB₂)).choose
    ∃ t₂ : InfinitePlace E₂ → ℂ,
      IsExistentialCosetTransition P s s₀ (σ₂ * σ₁) (T₂.reframe (reindexUnit pe₂ u₂)) t₂ := by
  obtain ⟨hsd₁, hsemi₁, ht₁, hJ₁_raw⟩ := hleg1
  obtain ⟨F₁, hF₁, hJ₁⟩ := (isRankOneVacuumJetConj_pe (CMType.conjBy σ₁).toPlaceEmbedding
    (placeEquivOfRingEquiv (P.E s) σ₁) W₁ t₁).1 hJ₁_raw
  obtain ⟨t₂, hsd_c, hsemi_c, ht₂, F_comp, hF_comp, hJ_comp⟩ :=
    leg2_comp_of_calibrated_chart_pe hs₀ law G hG powers σ₁ σ₂
      (CMType.conjBy σ₁).toPlaceEmbedding (CMType.conjBy (σ₂ * σ₁)).toPlaceEmbedding
      (placeEquivOfRingEquiv (P.E s) σ₁) (placeEquivOfRingEquiv (P.E s) (σ₂ * σ₁))
      (fun u ↦ (reindexPlaceEquiv_apply _ _ _).trans (placeEquivOfRingEquiv_mul (E := P.E s) σ₁ σ₂ u))
      (conjBy_mul σ₁ σ₂).symm (markedTraceOne_separates_on_conjBy P s σ₁)
      W₁ t₁ hsd₁ hsemi₁ ht₁ hF₁ hJ₁ D₁ hD₁ T₂ B₂ hB₂
  exact ⟨t₂, hsd_c, hsemi_c, ht₂,
    (isRankOneVacuumJetConj_pe (CMType.conjBy (σ₂ * σ₁)).toPlaceEmbedding
      (placeEquivOfRingEquiv (P.E s) (σ₂ * σ₁)) _ t₂).2 ⟨F_comp, hF_comp, hJ_comp⟩⟩

private theorem isExistentialCosetTransition_comp_calibrated_chart_exact_of_unit
    {P : Parameters k} {s : ℕ} (TM : ERH.ThetaModel P s)
    {D₀ : PrincipalThetaModel TM.K} (law : D₀.line.picClass.ParallelogramLaw)
    (G : GeometricFibreChart TM.K.val.toRingHom (D₀.model law) (P.E s))
    {S : D₀.chart → PointFn D₀.group.left} (hS : D₀.line.IsSection S)
    (hsrc : G.chart.sectionFunction S = TM.F_vac)
    (powers : HasMarkedThetaPowers (E := P.E s) D₀ G.uniformization)
    [ModuleObj (𝓞 (P.E s)) (D₀.model law).group] (hG : G.IsCMMarked)
    (σ₁ σ₂ : ℂ ≃+* ℂ)
    (W₁ : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₁).toPlaceEmbedding))
    (D₁ : letI := W₁
      GeometricFibreChart (σ₁.toRingHom.comp TM.K.val.toRingHom) (D₀.model law)
        (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₁).toPlaceEmbedding))
    (hD₁ : letI := W₁; D₁.IsCMMarked)
    (T₂ : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy (σ₂ * σ₁)).toPlaceEmbedding))
    (B₂ : letI := T₂
      GeometricFibreChart ((σ₂ * σ₁).toRingHom.comp TM.K.val.toRingHom) (D₀.model law)
        (WithPlaceEmbedding (P.E s) (CMType.conjBy (σ₂ * σ₁)).toPlaceEmbedding))
    (hB₂ : letI := T₂; B₂.IsCMMarked)
    (u : (Ô (WithPlaceEmbedding (P.E s) (CMType.conjBy (σ₂ * σ₁)).toPlaceEmbedding))ˣ)
    (hu : ((letI := T₂; existsUnique_conjugateTorsionUnit (σ₂ * σ₁) G B₂ hG hB₂).choose :
      (Ô (WithPlaceEmbedding (P.E s) (CMType.conjBy (σ₂ * σ₁)).toPlaceEmbedding))ˣ) = u) :
    let pe₁ := (CMType.conjBy (E := P.E s) σ₁).toPlaceEmbedding
    let pe₂ := (CMType.conjBy (E := P.E s) (σ₂ * σ₁)).toPlaceEmbedding
    let E₁ := WithPlaceEmbedding (P.E s) pe₁
    let E₂ := WithPlaceEmbedding (P.E s) pe₂
    letI : ModuleObj (𝓞 E₁) (D₀.model law).group := ‹ModuleObj (𝓞 (P.E s)) (D₀.model law).group›
    letI : WeilData E₁ := W₁
    let D₂ := (letI := T₂; B₂.reframe u)
    let A₁ : G.chart.CMTangentMarking σ₁ D₁.chart :=
      ⟨G.immersive_point, D₁.immersive_point,
        fun a z ↦ by rw [G.exp_eq]; exact hG a z,
        fun a z ↦ by rw [D₁.exp_eq]; exact hD₁ a z,
        powers.relativeDimension⟩
    let A₁₂ := (letI := T₂; G.tangentMarking_reframe (σ₂ * σ₁) B₂ hG hB₂ u powers.relativeDimension)
    letI : WeilData E₂ := T₂.reframe u
    IsExistentialCosetTransition P s TM.s_upper (σ₂ * σ₁) (T₂.reframe u) (A₁₂.scale TM.s_upper) ∧
    ∀ [W₂' : WeilData (WithPlaceEmbedding E₁ (CMType.conjBy (E := E₁) σ₂).toPlaceEmbedding)]
      (D₂' : SignedCharts (σ₂.toRingHom.comp (σ₁.toRingHom.comp TM.K.val.toRingHom)) (D₀.model law)
        (WithPlaceEmbedding E₁ (CMType.conjBy (E := E₁) σ₂).toPlaceEmbedding)),
      (∀ z : P.Φ s × Unit → ℂ, D₂.chart.expMap z = D₂'.expMap z) →
      ∀ (A₂ : D₁.chart.CMTangentMarking σ₂ D₂') (i : P.Φ s),
        A₁₂.scale TM.s_upper (placeEquivOfRingEquiv (P.E s) (σ₂ * σ₁) i) =
          A₂.scale (A₁.scale TM.s_upper)
            (placeEquivOfRingEquiv E₁ σ₂ (placeEquivOfRingEquiv (P.E s) σ₁ i)) := by
  subst hu
  let pe₁ := (CMType.conjBy (E := P.E s) σ₁).toPlaceEmbedding
  let pe₂ := (CMType.conjBy (E := P.E s) (σ₂ * σ₁)).toPlaceEmbedding
  let E₁ := WithPlaceEmbedding (P.E s) pe₁
  let E₂ := WithPlaceEmbedding (P.E s) pe₂
  let : ModuleObj (𝓞 E₁) (D₀.model law).group := ‹ModuleObj (𝓞 (P.E s)) (D₀.model law).group›
  let : WeilData E₁ := W₁
  let u₁₂ := (letI := T₂; existsUnique_conjugateTorsionUnit (σ₂ * σ₁) G B₂ hG hB₂).choose
  refine ⟨isExistentialCosetTransition_of_calibrated_chart TM law G hS hsrc powers hG
    (σ₂ * σ₁) T₂ B₂ hB₂, fun D₂' hD₂_exp A₂ i ↦ ?_⟩
  let : WeilData E₂ := T₂.reframe u₁₂
  let D₂ := (letI := T₂; B₂.reframe u₁₂)
  let A₁ : G.chart.CMTangentMarking σ₁ D₁.chart :=
    ⟨G.immersive_point, D₁.immersive_point,
      fun a z ↦ by rw [G.exp_eq]; exact hG a z,
      fun a z ↦ by rw [D₁.exp_eq]; exact hD₁ a z,
      powers.relativeDimension⟩
  let A₁₂ := (letI := T₂; G.tangentMarking_reframe (σ₂ * σ₁) B₂ hG hB₂ u₁₂ powers.relativeDimension)
  exact cmTangentMarking_scale_comp_of_expMap_eq σ₁ σ₂ G.chart D₁.chart D₂.chart D₂' hD₂_exp
    A₁ A₂ A₁₂ TM.s_upper i

/-- **Exact-scale, phase-preserving two-step calibrated composition (ZERO existential phase loss):**
Given a Leg-1 CM-marked chart `D₁` calibrated against `G` at `σ₁` (`G.chart.MatchesDivisionCentres σ₁ D₁.chart`)
and ANY CM-marked Leg-2 chart `B₂` over `E₂` at `σ₂ * σ₁`, reframing `B₂` by its relative torsion
unit `u₂(D₁, B₂)` equals direct reframing `u₁₂(G, B₂)`, supplies `IsExistentialCosetTransition`
at the **EXACT** composite scale & phase `A₁₂.scale TM.s_upper` (NOT an existential `∃ t₂`), AND
matches the two-step scale product `A₂.scale (A₁.scale TM.s_upper)` for any `D₂'` sharing `D₂`'s
exponential map! -/
theorem isExistentialCosetTransition_comp_calibrated_chart_exact
    {P : Parameters k} {s : ℕ} (TM : ERH.ThetaModel P s)
    {D₀ : PrincipalThetaModel TM.K} (law : D₀.line.picClass.ParallelogramLaw)
    (G : GeometricFibreChart TM.K.val.toRingHom (D₀.model law) (P.E s))
    {S : D₀.chart → PointFn D₀.group.left} (hS : D₀.line.IsSection S)
    (hsrc : G.chart.sectionFunction S = TM.F_vac)
    (powers : HasMarkedThetaPowers (E := P.E s) D₀ G.uniformization)
    [ModuleObj (𝓞 (P.E s)) (D₀.model law).group] (hG : G.IsCMMarked)
    (σ₁ σ₂ : ℂ ≃+* ℂ)
    (W₁ : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₁).toPlaceEmbedding))
    (D₁ : letI := W₁
      GeometricFibreChart (σ₁.toRingHom.comp TM.K.val.toRingHom) (D₀.model law)
        (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₁).toPlaceEmbedding))
    (hD₁ : letI := W₁; D₁.IsCMMarked)
    (hcal₁ : letI := W₁; G.chart.MatchesDivisionCentres σ₁ D₁.chart)
    (T₂ : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy (σ₂ * σ₁)).toPlaceEmbedding))
    (B₂ : letI := T₂
      GeometricFibreChart ((σ₂ * σ₁).toRingHom.comp TM.K.val.toRingHom) (D₀.model law)
        (WithPlaceEmbedding (P.E s) (CMType.conjBy (σ₂ * σ₁)).toPlaceEmbedding))
    (hB₂ : letI := T₂; B₂.IsCMMarked) :
    let pe₁ := (CMType.conjBy (E := P.E s) σ₁).toPlaceEmbedding
    let pe₂ := (CMType.conjBy (E := P.E s) (σ₂ * σ₁)).toPlaceEmbedding
    let E₁ := WithPlaceEmbedding (P.E s) pe₁
    let E₂ := WithPlaceEmbedding (P.E s) pe₂
    letI : ModuleObj (𝓞 E₁) (D₀.model law).group := ‹ModuleObj (𝓞 (P.E s)) (D₀.model law).group›
    letI : WeilData E₁ := W₁
    letI : WeilData (WithPlaceEmbedding E₁ (nestPlaceEmbedding pe₁ pe₂)) := nestWeilData pe₁ T₂
    let u₁₂ := (letI := T₂; existsUnique_conjugateTorsionUnit (σ₂ * σ₁) G B₂ hG hB₂).choose
    let u₂ := (existsUnique_conjugateTorsionUnit (pe := nestPlaceEmbedding pe₁ pe₂) σ₂ D₁
      (nestGeometricFibreChart pe₁ B₂) hD₁ (nestIsCMMarked pe₁ hB₂)).choose
    let u₂' := reindexUnit pe₂ u₂
    let D₂ := (letI := T₂; B₂.reframe u₂')
    let A₁ : G.chart.CMTangentMarking σ₁ D₁.chart :=
      ⟨G.immersive_point, D₁.immersive_point,
        fun a z ↦ by rw [G.exp_eq]; exact hG a z,
        fun a z ↦ by rw [D₁.exp_eq]; exact hD₁ a z,
        powers.relativeDimension⟩
    let A₁₂ := (letI := T₂; G.tangentMarking_reframe (σ₂ * σ₁) B₂ hG hB₂ u₂' powers.relativeDimension)
    letI : WeilData E₂ := T₂.reframe u₂'
    (u₁₂ : (Ô (P.E s))ˣ) = (u₂ : (Ô (P.E s))ˣ) ∧
    IsExistentialCosetTransition P s TM.s_upper (σ₂ * σ₁) (T₂.reframe u₂') (A₁₂.scale TM.s_upper) ∧
    ∀ [W₂' : WeilData (WithPlaceEmbedding E₁ (CMType.conjBy (E := E₁) σ₂).toPlaceEmbedding)]
      (D₂' : SignedCharts (σ₂.toRingHom.comp (σ₁.toRingHom.comp TM.K.val.toRingHom)) (D₀.model law)
        (WithPlaceEmbedding E₁ (CMType.conjBy (E := E₁) σ₂).toPlaceEmbedding)),
      (∀ z : P.Φ s × Unit → ℂ, D₂.chart.expMap z = D₂'.expMap z) →
      ∀ (A₂ : D₁.chart.CMTangentMarking σ₂ D₂') (i : P.Φ s),
        A₁₂.scale TM.s_upper (placeEquivOfRingEquiv (P.E s) (σ₂ * σ₁) i) =
          A₂.scale (A₁.scale TM.s_upper)
            (placeEquivOfRingEquiv E₁ σ₂ (placeEquivOfRingEquiv (P.E s) σ₁ i)) := by
  obtain ⟨hu, hu'⟩ := chosenFrame_cocycle_unit_eq_pe law σ₁ σ₂
    (CMType.conjBy σ₁).toPlaceEmbedding (CMType.conjBy (σ₂ * σ₁)).toPlaceEmbedding
    W₁ T₂ G D₁ B₂ hG hD₁ hB₂ hcal₁
  exact ⟨hu, isExistentialCosetTransition_comp_calibrated_chart_exact_of_unit TM law G hS hsrc
    powers hG σ₁ σ₂ W₁ D₁ hD₁ T₂ B₂ hB₂ _ hu'⟩

/-! ## Frozen M1 `ERH.JointStageRealization` chosen-frame cocycle & composition API -/

/-- **M1 `ERH.JointStageRealization` chosen-frame `IsExistentialCosetTransition` constructor**
(ZERO loose `(TM, D₀, law, G, hS, hsrc, powers, action, hG)`, ZERO `hsd`, ZERO `hsemi`, ZERO `hq`,
ZERO bottom descent): builds `IsExistentialCosetTransition P s R.model.s_upper σ (T.reframe u) _`
directly on the single shared stage `R.modelStage`. -/
theorem isExistentialCosetTransition_of_jointStageRealization
    {P : Parameters k} {s : ℕ} (R : ERH.JointStageRealization P s)
    (σ : ℂ ≃+* ℂ)
    (T : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding))
    (B : letI := T
      GeometricFibreChart (σ.toRingHom.comp R.model.K.val.toRingHom)
        (R.modelStage.principal.model R.modelStage.parallelogram)
        (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding))
    (hB : letI := T; letI : ModuleObj (𝓞 (P.E s)) (R.modelStage.principal.model R.modelStage.parallelogram).group :=
        R.modelStage.action; B.IsCMMarked) :
    letI : ModuleObj (𝓞 (P.E s)) (R.modelStage.principal.model R.modelStage.parallelogram).group :=
      R.modelStage.action
    let G := R.modelStage.geometricChart (TM := R.model)
    have hG : G.IsCMMarked := R.modelStage.cm_marked
    let u := (letI := T; existsUnique_conjugateTorsionUnit σ G B hG hB).choose
    let A := (letI := T; G.tangentMarking_reframe σ B hG hB u R.modelStage_powers.relativeDimension)
    letI := T.reframe u
    IsExistentialCosetTransition P s R.model.s_upper σ (T.reframe u) (A.scale R.model.s_upper) := by
  let : ModuleObj (𝓞 (P.E s)) (R.modelStage.principal.model R.modelStage.parallelogram).group :=
    R.modelStage.action
  exact isExistentialCosetTransition_of_calibrated_chart R.model R.modelStage.parallelogram
    (R.modelStage.geometricChart (TM := R.model)) R.modelStage.principal.isSection
    R.hvac_modelStage R.modelStage_powers R.modelStage.cm_marked σ T B hB

/-- **M1 `ERH.JointStageRealization` `ExistentialCMThetaConjugation` directly from
`HasMarkedConjugateSections`** on the single shared stage `R.modelStage` (ZERO bottom descent,
ZERO `hsd`, ZERO `hq`). -/
theorem existentialCMThetaConjugation_of_jointStageRealization_marked_sections
    {P : Parameters k} {s : ℕ} (R : ERH.JointStageRealization P s)
    (F : IntermediateField ℚ ℂ) [NumberField F]
    (μ : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    (hphysical : ERH.IntrinsicWeil.HasMarkedConjugateSections R.model
      (R.modelStage.geometricChart (TM := R.model)) F μ R.modelStage_powers.relativeDimension) :
    ERH.ConjugateDatum.ExistentialCMThetaConjugation P s R.model.s_upper F μ :=
  existentialCMThetaConjugation_of_marked_sections R.model R.modelStage.parallelogram
    (R.modelStage.geometricChart (TM := R.model)) F μ R.modelStage.principal.isSection
    R.hvac_modelStage R.modelStage_powers hphysical

/-- **M1 `ERH.JointStageRealization` two-step chosen-frame composition** (Leg-1
`IsExistentialCosetTransition` + Leg-2 calibrated chart `B₂` on the same shared `R.modelStage`,
ZERO `hsd₂`, ZERO `hq`, ZERO bottom descent). -/
theorem exists_existentialCosetTransition_comp_jointStageRealization
    {P : Parameters k} {s : ℕ} (R : ERH.JointStageRealization P s)
    (σ₁ σ₂ : ℂ ≃+* ℂ)
    (W₁ : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₁).toPlaceEmbedding))
    (t₁ : InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₁).toPlaceEmbedding) → ℂ)
    (hleg1 : IsExistentialCosetTransition P s R.model.s_upper σ₁ W₁ t₁)
    (D₁ : letI := W₁
      GeometricFibreChart (σ₁.toRingHom.comp R.model.K.val.toRingHom)
        (R.modelStage.principal.model R.modelStage.parallelogram)
        (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₁).toPlaceEmbedding))
    (hD₁ : letI := W₁; letI : ModuleObj (𝓞 (P.E s)) (R.modelStage.principal.model R.modelStage.parallelogram).group :=
        R.modelStage.action; D₁.IsCMMarked)
    (T₂ : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy (σ₂ * σ₁)).toPlaceEmbedding))
    (B₂ : letI := T₂
      GeometricFibreChart ((σ₂ * σ₁).toRingHom.comp R.model.K.val.toRingHom)
        (R.modelStage.principal.model R.modelStage.parallelogram)
        (WithPlaceEmbedding (P.E s) (CMType.conjBy (σ₂ * σ₁)).toPlaceEmbedding))
    (hB₂ : letI := T₂; letI : ModuleObj (𝓞 (P.E s)) (R.modelStage.principal.model R.modelStage.parallelogram).group :=
        R.modelStage.action; B₂.IsCMMarked) :
    let pe₁ := (CMType.conjBy (E := P.E s) σ₁).toPlaceEmbedding
    let pe₂ := (CMType.conjBy (E := P.E s) (σ₂ * σ₁)).toPlaceEmbedding
    let E₁ := WithPlaceEmbedding (P.E s) pe₁
    let E₂ := WithPlaceEmbedding (P.E s) pe₂
    letI : ModuleObj (𝓞 E₁) (R.modelStage.principal.model R.modelStage.parallelogram).group :=
      R.modelStage.action
    letI : WeilData E₁ := W₁
    letI : WeilData (WithPlaceEmbedding E₁ (nestPlaceEmbedding pe₁ pe₂)) := nestWeilData pe₁ T₂
    let u₂ := (existsUnique_conjugateTorsionUnit (pe := nestPlaceEmbedding pe₁ pe₂) σ₂ D₁
      (nestGeometricFibreChart pe₁ B₂) hD₁ (nestIsCMMarked pe₁ hB₂)).choose
    ∃ t₂ : InfinitePlace E₂ → ℂ,
      IsExistentialCosetTransition P s R.model.s_upper (σ₂ * σ₁) (T₂.reframe (reindexUnit pe₂ u₂)) t₂ := by
  let : ModuleObj (𝓞 (P.E s)) (R.modelStage.principal.model R.modelStage.parallelogram).group :=
    R.modelStage.action
  exact exists_existentialCosetTransition_comp_calibrated_chart R.model.hs_upper_ne
    R.modelStage.parallelogram (R.modelStage.geometricChart (TM := R.model))
    R.modelStage.cm_marked R.modelStage_powers σ₁ σ₂ W₁ t₁ hleg1 D₁ hD₁ T₂ B₂ hB₂

/-- **M1 `ERH.JointStageRealization` exact-scale, phase-preserving two-step calibrated composition**
on the single shared stage `R.modelStage` (`u₁₂ = u₂`, exact `IsExistentialCosetTransition` at
`A₁₂.scale R.model.s_upper`, and exact scale-composition law `A₁₂.scale = A₂.scale ∘ A₁.scale`). -/
theorem isExistentialCosetTransition_comp_jointStageRealization_exact
    {P : Parameters k} {s : ℕ} (R : ERH.JointStageRealization P s)
    (σ₁ σ₂ : ℂ ≃+* ℂ)
    (W₁ : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₁).toPlaceEmbedding))
    (D₁ : letI := W₁
      GeometricFibreChart (σ₁.toRingHom.comp R.model.K.val.toRingHom)
        (R.modelStage.principal.model R.modelStage.parallelogram)
        (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₁).toPlaceEmbedding))
    (hD₁ : letI := W₁; letI : ModuleObj (𝓞 (P.E s)) (R.modelStage.principal.model R.modelStage.parallelogram).group :=
        R.modelStage.action; D₁.IsCMMarked)
    (hcal₁ : letI := W₁
      (R.modelStage.geometricChart (TM := R.model)).chart.MatchesDivisionCentres σ₁ D₁.chart)
    (T₂ : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy (σ₂ * σ₁)).toPlaceEmbedding))
    (B₂ : letI := T₂
      GeometricFibreChart ((σ₂ * σ₁).toRingHom.comp R.model.K.val.toRingHom)
        (R.modelStage.principal.model R.modelStage.parallelogram)
        (WithPlaceEmbedding (P.E s) (CMType.conjBy (σ₂ * σ₁)).toPlaceEmbedding))
    (hB₂ : letI := T₂; letI : ModuleObj (𝓞 (P.E s)) (R.modelStage.principal.model R.modelStage.parallelogram).group :=
        R.modelStage.action; B₂.IsCMMarked) :
    let pe₁ := (CMType.conjBy (E := P.E s) σ₁).toPlaceEmbedding
    let pe₂ := (CMType.conjBy (E := P.E s) (σ₂ * σ₁)).toPlaceEmbedding
    let E₁ := WithPlaceEmbedding (P.E s) pe₁
    let E₂ := WithPlaceEmbedding (P.E s) pe₂
    let G := R.modelStage.geometricChart (TM := R.model)
    letI : ModuleObj (𝓞 (P.E s)) (R.modelStage.principal.model R.modelStage.parallelogram).group :=
      R.modelStage.action
    letI : ModuleObj (𝓞 E₁) (R.modelStage.principal.model R.modelStage.parallelogram).group :=
      R.modelStage.action
    letI : WeilData E₁ := W₁
    letI : WeilData (WithPlaceEmbedding E₁ (nestPlaceEmbedding pe₁ pe₂)) := nestWeilData pe₁ T₂
    let u₁₂ :=
      (letI := T₂; existsUnique_conjugateTorsionUnit (σ₂ * σ₁) G B₂ R.modelStage.cm_marked hB₂).choose
    let u₂ := (existsUnique_conjugateTorsionUnit (pe := nestPlaceEmbedding pe₁ pe₂) σ₂ D₁
      (nestGeometricFibreChart pe₁ B₂) hD₁ (nestIsCMMarked pe₁ hB₂)).choose
    let u₂' := reindexUnit pe₂ u₂
    let D₂ := (letI := T₂; B₂.reframe u₂')
    let A₁ : G.chart.CMTangentMarking σ₁ D₁.chart :=
      ⟨G.immersive_point, D₁.immersive_point,
        fun a z ↦ by rw [G.exp_eq]; exact R.modelStage.cm_marked a z,
        fun a z ↦ by rw [D₁.exp_eq]; exact hD₁ a z,
        R.modelStage_powers.relativeDimension⟩
    let A₁₂ := (letI := T₂; G.tangentMarking_reframe (σ₂ * σ₁) B₂ R.modelStage.cm_marked hB₂ u₂'
      R.modelStage_powers.relativeDimension)
    letI : WeilData E₂ := T₂.reframe u₂'
    (u₁₂ : (Ô (P.E s))ˣ) = (u₂ : (Ô (P.E s))ˣ) ∧
    IsExistentialCosetTransition P s R.model.s_upper (σ₂ * σ₁) (T₂.reframe u₂') (A₁₂.scale R.model.s_upper) ∧
    ∀ [W₂' : WeilData (WithPlaceEmbedding E₁ (CMType.conjBy (E := E₁) σ₂).toPlaceEmbedding)]
      (D₂' : SignedCharts (σ₂.toRingHom.comp (σ₁.toRingHom.comp R.model.K.val.toRingHom))
        (R.modelStage.principal.model R.modelStage.parallelogram)
        (WithPlaceEmbedding E₁ (CMType.conjBy (E := E₁) σ₂).toPlaceEmbedding)),
      (∀ z : P.Φ s × Unit → ℂ, D₂.chart.expMap z = D₂'.expMap z) →
      ∀ (A₂ : D₁.chart.CMTangentMarking σ₂ D₂') (i : P.Φ s),
        A₁₂.scale R.model.s_upper (placeEquivOfRingEquiv (P.E s) (σ₂ * σ₁) i) =
          A₂.scale (A₁.scale R.model.s_upper)
            (placeEquivOfRingEquiv E₁ σ₂ (placeEquivOfRingEquiv (P.E s) σ₁ i)) := by
  let : ModuleObj (𝓞 (P.E s)) (R.modelStage.principal.model R.modelStage.parallelogram).group :=
    R.modelStage.action
  exact isExistentialCosetTransition_comp_calibrated_chart_exact R.model R.modelStage.parallelogram
    (R.modelStage.geometricChart (TM := R.model)) R.modelStage.principal.isSection
    R.hvac_modelStage R.modelStage_powers R.modelStage.cm_marked σ₁ σ₂ W₁ D₁ hD₁ hcal₁ T₂ B₂ hB₂

/-- **M1 `ERH.JointStageRealization` Milne §4 → Milne §3 aligned-coset reduction** (ONLY
`2 ^ ([k : ℚ] - 1) - 1` aligned calibrated charts on `R.modelStage` [`0` for `k = ℚ`, `1` for
real quadratic `k`] + reflex-fixing Leg-2 `h_milne3` → `ExistentialCMThetaConjugation`, ZERO
`hsd`, ZERO `hq`, ZERO bottom descent). -/
theorem existentialCMThetaConjugation_of_jointStageRealization_tateReflex_and_alignedBottomCosets
    {P : Parameters k} {s : ℕ} [Algebra (P.E s) Ω]
    (R : ERH.JointStageRealization P s)
    {F : IntermediateField ℚ ℂ} [NumberField F] {μ_emb : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ}
    (σ_aligned : P.BottomCMType → (ℂ ≃+* ℂ))
    (hσ_one : σ_aligned P.vacuumBottomCMType = 1)
    (hσ_aligned : ∀ Φ : P.BottomCMType, IsAlignedAtBase P Φ →
      bottomCMTypeOfAut P (σ_aligned Φ) = Φ)
    (b_emb : ∀ Φ : P.BottomCMType,
      let σ₀ := if IsAlignedAtBase P Φ then σ_aligned Φ else starRingAut * σ_aligned (conjBottomCMType P Φ)
      let E₀ := WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding
      E₀ →ₐ[ℚ] galoisClosureC E₀)
    (h_coset : ∀ Φ : P.BottomCMType, IsAlignedAtBase P Φ → Φ ≠ P.vacuumBottomCMType →
      let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy (σ_aligned Φ)).toPlaceEmbedding
      letI : ModuleObj (𝓞 (P.E s)) (R.modelStage.principal.model R.modelStage.parallelogram).group :=
        R.modelStage.action
      ∃ (T : WeilData E')
        (B : GeometricFibreChart ((σ_aligned Φ).toRingHom.comp R.model.K.val.toRingHom)
          (R.modelStage.principal.model R.modelStage.parallelogram) E'),
        B.IsCMMarked)
    (h_milne3 : ∀ (Φ : P.BottomCMType) (τ : ℂ ≃+* ℂ),
      let σ₀ := if IsAlignedAtBase P Φ then σ_aligned Φ else starRingAut * σ_aligned (conjBottomCMType P Φ)
      let E₀ := WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding
      let e₀ : P.Φ s ≃ InfinitePlace E₀ := placeEquivOfRingEquiv (P.E s) σ₀
      let e_τ : InfinitePlace E₀ ≃ InfinitePlace E₀ := placeEquivOfRingEquiv E₀ τ
      (hτ : ∀ x : CMType.reflexField E₀, τ (x.val : ℂ) = (x.val : ℂ)) →
        ∀ (W₀ : WeilData E₀) (t₀ : InfinitePlace E₀ → ℂ),
          IsExistentialCosetTransition P s R.model.s_upper σ₀ W₀ t₀ →
          ∀ (a : (𝔸f (CMType.reflexField E₀))ˣ) (q_τ : ℚˣ) (c_τ : E₀ˣ) (m_τ : ℕ)
            (W_tate : WeilData E₀),
            letI : Algebra E₀ Ω := ‹Algebra (P.E s) Ω›
            let f_norm : (𝔸f E₀)ˣ := principalIdele c_τ * a.map (CMType.reflexFiniteNorm E₀ (b_emb Φ))
            (letI : Algebra (CMType.reflexField E₀) Ω := CMType.tateReflexAlgebra E₀;
              artinMap Gal(Ω / CMType.reflexField E₀) a = CMType.tateRestrictReflex E₀ τ hτ) →
            0 < q_τ.val →
            m_τ % 4 = 1 →
            artinMap Gal(Ω / E₀) f_norm = CMType.tateHalfTransfer E₀ (CMType.tateRestrict τ) →
            (q_τ.val : E₀) * (c_τ.val * star c_τ.val) = (m_τ : E₀) →
            @WeilData.j E₀ _ _ W_tate = (m_τ : E₀)⁻¹ * @WeilData.j E₀ _ _ W₀ →
            @WeilData.α E₀ _ _ W_tate = f_norm * @WeilData.α E₀ _ _ W₀ →
            (∀ z : 𝔸f E₀,
              τ (@stdLattice.selfDualAddChar E₀ _ _ W₀ z) = @stdLattice.selfDualAddChar E₀ _ _ W_tate z) →
            (∀ {n : Type} [Fintype n] (x : n → 𝔸f E₀), x ∈ stdLattice E₀ n →
              τ (@stdLattice.semichar E₀ n _ _ W₀ _ x) = @stdLattice.semichar E₀ n _ _ W_tate _ x) →
            ∃ (t : InfinitePlace E₀ → ℂ)
              (F_τ : @𝒮 E₀ _ _ W_tate Unit _ _ 1 (stdSpace E₀ Unit)),
              (∀ w : InfinitePlace E₀, t w ≠ 0) ∧
              (∀ u : P.Φ s, Real.log (‖t (e_τ (e₀ u))‖ ^ 2) =
                μ_emb ((τ * σ₀ : ℂ ≃+* ℂ).toRingHom.comp F.val.toRingHom).toRatAlgHom u) ∧
              (letI := W_tate; F_τ ∈ (stdSpace E₀ Unit).finitePart) ∧
              (∀ x : Unit → 𝔸f E₀,
                @Space.IsJetConjugateToPi E₀ _ _ W₀ Unit _ _ 1 (stdSpace E₀ Unit)
                  E₀ _ _ W_tate (stdSpace E₀ Unit) (τ : ℂ →+* ℂ) e_τ t₀ t
                  (@Space.ϱ E₀ _ _ W₀ Unit _ _ 1 (stdSpace E₀ Unit) (@finVec E₀ _ _ W₀ Unit x)
                    (@Space.vacElem E₀ _ _ W₀ Unit _ _ 1 (stdSpace E₀ Unit)))
                  (@Space.ϱ E₀ _ _ W_tate Unit _ _ 1 (stdSpace E₀ Unit) (@finVec E₀ _ _ W_tate Unit x) F_τ))) :
    ERH.ConjugateDatum.ExistentialCMThetaConjugation P s R.model.s_upper F μ_emb := by
  have hcoset' : ∀ Φ : P.BottomCMType, IsAlignedAtBase P Φ → Φ ≠ P.vacuumBottomCMType →
      ∃ (W₀ : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy (σ_aligned Φ)).toPlaceEmbedding))
        (t₀ : InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy (σ_aligned Φ)).toPlaceEmbedding) → ℂ),
        IsExistentialCosetTransition P s R.model.s_upper (σ_aligned Φ) W₀ t₀ := by
    intro Φ halign hne
    obtain ⟨T, B, hB⟩ := h_coset Φ halign hne
    let : ModuleObj (𝓞 (P.E s)) (R.modelStage.principal.model R.modelStage.parallelogram).group :=
      R.modelStage.action
    let G := R.modelStage.geometricChart (TM := R.model)
    let u := (letI := T; existsUnique_conjugateTorsionUnit (σ_aligned Φ) G B R.modelStage.cm_marked hB).choose
    let A := (letI := T; G.tangentMarking_reframe (σ_aligned Φ) B R.modelStage.cm_marked hB u
      R.modelStage_powers.relativeDimension)
    let : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy (σ_aligned Φ)).toPlaceEmbedding) :=
      T.reframe u
    exact ⟨T.reframe u, A.scale R.model.s_upper,
      isExistentialCosetTransition_of_jointStageRealization R (σ_aligned Φ) T B hB⟩
  exact existentialCMThetaConjugation_of_tateReflex_and_alignedBottomCosets
    R.model.hs_upper_ne σ_aligned hσ_one hσ_aligned b_emb hcoset' h_milne3

/-- **M1 `ERH.JointStageRealization` eventual-stage `HasOneSidedConjugateDatum` assembly**
directly from `R : ∀ s, ERH.JointStageRealization P s` + aligned calibrated charts + reflex-fixing
Leg-2 `h_milne3` (plugging straight into `ERH.HasOneSidedConjugateDatum P s (R s).model.s_upper`). -/
theorem eventually_hasOneSidedConjugateDatum_of_jointStageRealization_tateReflex_and_alignedBottomCosets
    {P : Parameters k} [∀ s, Algebra (P.E s) Ω]
    (R : ∀ s : ℕ, ERH.JointStageRealization P s)
    (σ_aligned : P.BottomCMType → (ℂ ≃+* ℂ))
    (hσ_one : σ_aligned P.vacuumBottomCMType = 1)
    (hσ_aligned : ∀ Φ : P.BottomCMType, IsAlignedAtBase P Φ →
      bottomCMTypeOfAut P (σ_aligned Φ) = Φ)
    (b_emb : ∀ (s : ℕ) (Φ : P.BottomCMType),
      let σ₀ := if IsAlignedAtBase P Φ then σ_aligned Φ else starRingAut * σ_aligned (conjBottomCMType P Φ)
      let E₀ := WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding
      E₀ →ₐ[ℚ] galoisClosureC E₀)
    (F : ℕ → IntermediateField ℚ ℂ) [∀ s, NumberField (F s)]
    (μ_emb : ∀ s, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    {s₁ : ℕ}
    (hμ_avg : ∀ s, s₁ ≤ s → ∀ τ : P.Φ s,
      New.avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) = -Real.log (P.bigOmega s))
    (h_coset : ∀ s, s₁ ≤ s → ∀ Φ : P.BottomCMType, IsAlignedAtBase P Φ → Φ ≠ P.vacuumBottomCMType →
      let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy (σ_aligned Φ)).toPlaceEmbedding
      letI : ModuleObj (𝓞 (P.E s)) ((R s).modelStage.principal.model (R s).modelStage.parallelogram).group :=
        (R s).modelStage.action
      ∃ (T : WeilData E')
        (B : GeometricFibreChart ((σ_aligned Φ).toRingHom.comp (R s).model.K.val.toRingHom)
          ((R s).modelStage.principal.model (R s).modelStage.parallelogram) E'),
        B.IsCMMarked)
    (h_milne3 : ∀ s, s₁ ≤ s → ∀ (Φ : P.BottomCMType) (τ : ℂ ≃+* ℂ),
      let σ₀ := if IsAlignedAtBase P Φ then σ_aligned Φ else starRingAut * σ_aligned (conjBottomCMType P Φ)
      let E₀ := WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding
      let e₀ : P.Φ s ≃ InfinitePlace E₀ := placeEquivOfRingEquiv (P.E s) σ₀
      let e_τ : InfinitePlace E₀ ≃ InfinitePlace E₀ := placeEquivOfRingEquiv E₀ τ
      (hτ : ∀ x : CMType.reflexField E₀, τ (x.val : ℂ) = (x.val : ℂ)) →
        ∀ (W₀ : WeilData E₀) (t₀ : InfinitePlace E₀ → ℂ),
          IsExistentialCosetTransition P s (R s).model.s_upper σ₀ W₀ t₀ →
          ∀ (a : (𝔸f (CMType.reflexField E₀))ˣ) (q_τ : ℚˣ) (c_τ : E₀ˣ) (m_τ : ℕ)
            (W_tate : WeilData E₀),
            letI : Algebra E₀ Ω := ‹∀ s, Algebra (P.E s) Ω› s
            let f_norm : (𝔸f E₀)ˣ := principalIdele c_τ * a.map (CMType.reflexFiniteNorm E₀ (b_emb s Φ))
            (letI : Algebra (CMType.reflexField E₀) Ω := CMType.tateReflexAlgebra E₀;
              artinMap Gal(Ω / CMType.reflexField E₀) a = CMType.tateRestrictReflex E₀ τ hτ) →
            0 < q_τ.val →
            m_τ % 4 = 1 →
            artinMap Gal(Ω / E₀) f_norm = CMType.tateHalfTransfer E₀ (CMType.tateRestrict τ) →
            (q_τ.val : E₀) * (c_τ.val * star c_τ.val) = (m_τ : E₀) →
            @WeilData.j E₀ _ _ W_tate = (m_τ : E₀)⁻¹ * @WeilData.j E₀ _ _ W₀ →
            @WeilData.α E₀ _ _ W_tate = f_norm * @WeilData.α E₀ _ _ W₀ →
            (∀ z : 𝔸f E₀,
              τ (@stdLattice.selfDualAddChar E₀ _ _ W₀ z) = @stdLattice.selfDualAddChar E₀ _ _ W_tate z) →
            (∀ {n : Type} [Fintype n] (x : n → 𝔸f E₀), x ∈ stdLattice E₀ n →
              τ (@stdLattice.semichar E₀ n _ _ W₀ _ x) = @stdLattice.semichar E₀ n _ _ W_tate _ x) →
            ∃ (t : InfinitePlace E₀ → ℂ)
              (F_τ : @𝒮 E₀ _ _ W_tate Unit _ _ 1 (stdSpace E₀ Unit)),
              (∀ w : InfinitePlace E₀, t w ≠ 0) ∧
              (∀ u : P.Φ s, Real.log (‖t (e_τ (e₀ u))‖ ^ 2) =
                μ_emb s ((τ * σ₀ : ℂ ≃+* ℂ).toRingHom.comp (F s).val.toRingHom).toRatAlgHom u) ∧
              (letI := W_tate; F_τ ∈ (stdSpace E₀ Unit).finitePart) ∧
              (∀ x : Unit → 𝔸f E₀,
                @Space.IsJetConjugateToPi E₀ _ _ W₀ Unit _ _ 1 (stdSpace E₀ Unit)
                  E₀ _ _ W_tate (stdSpace E₀ Unit) (τ : ℂ →+* ℂ) e_τ t₀ t
                  (@Space.ϱ E₀ _ _ W₀ Unit _ _ 1 (stdSpace E₀ Unit) (@finVec E₀ _ _ W₀ Unit x)
                    (@Space.vacElem E₀ _ _ W₀ Unit _ _ 1 (stdSpace E₀ Unit)))
                  (@Space.ϱ E₀ _ _ W_tate Unit _ _ 1 (stdSpace E₀ Unit) (@finVec E₀ _ _ W_tate Unit x) F_τ))) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (R s).model.s_upper :=
  ERH.ConjugateDatum.eventually_hasOneSidedConjugateDatum_of_existential
    (ERH.ThetaModel.sourceProfile (fun s ↦ (R s).model)) F μ_emb hμ_avg fun s hs ↦
      existentialCMThetaConjugation_of_jointStageRealization_tateReflex_and_alignedBottomCosets
        (R s) σ_aligned hσ_one hσ_aligned (b_emb s) (h_coset s hs) (h_milne3 s hs)

/-- **Bottom-descent-free Hamming-weight induction: ALL `2 ^ [k : ℚ]` bottom-CM-type
`IsExistentialCosetTransition`s follow from ONLY single-place sign flips at `ψ ≠ P.basePlace`
(`[k : ℚ] - 1` real places; `0` flips for `k = ℚ`, `1` flip for real quadratic `k`!)** — ZERO
`(π₀, b₀, q₀)` bottom descent, ZERO `uniformGaussianRate`. -/
theorem exists_all_existentialCosetTransitions_of_singlePlaceFlips
    (P : Parameters k) (s : ℕ) {s₀ : P.Φ s → ℂ} (hs₀ : ∀ u : P.Φ s, s₀ u ≠ 0)
    (h_flip : ∀ (Φ : P.BottomCMType) (ψ : InfinitePlace k),
      IsAlignedAtBase P Φ → ψ ≠ P.basePlace →
      ∀ (σ₁ : ℂ ≃+* ℂ)
        (W₁ : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₁).toPlaceEmbedding))
        (t₁ : InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₁).toPlaceEmbedding) → ℂ),
        bottomCMTypeOfAut P σ₁ = Φ →
        IsExistentialCosetTransition P s s₀ σ₁ W₁ t₁ →
        ∃ (σ₂ : ℂ ≃+* ℂ)
          (W₂ : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy (σ₂ * σ₁)).toPlaceEmbedding))
          (t₂ : InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy (σ₂ * σ₁)).toPlaceEmbedding) → ℂ)
          (F₂ : @𝒮 (WithPlaceEmbedding (P.E s) (CMType.conjBy (σ₂ * σ₁)).toPlaceEmbedding)
            _ _ W₂ Unit _ _ 1 (stdSpace (WithPlaceEmbedding (P.E s) (CMType.conjBy (σ₂ * σ₁)).toPlaceEmbedding) Unit)),
          bottomCMTypeOfAut P (σ₂ * σ₁) = flipAtPlace P ψ Φ ∧
          (∀ z : 𝔸f (P.E s),
            σ₂ (@stdLattice.selfDualAddChar (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₁).toPlaceEmbedding)
                _ _ W₁ z) =
              @stdLattice.selfDualAddChar (WithPlaceEmbedding (P.E s) (CMType.conjBy (σ₂ * σ₁)).toPlaceEmbedding)
                _ _ W₂ z) ∧
          (∀ z : 𝔸f (P.E s), z ∈ Ô (P.E s) →
            σ₂ (@stdLattice.semichar (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₁).toPlaceEmbedding)
                Unit _ _ W₁ _ (fun _ : Unit ↦ z)) =
              @stdLattice.semichar (WithPlaceEmbedding (P.E s) (CMType.conjBy (σ₂ * σ₁)).toPlaceEmbedding)
                Unit _ _ W₂ _ (fun _ : Unit ↦ z)) ∧
          (∀ w, t₂ w ≠ 0) ∧
          (letI := W₂; F₂ ∈ (stdSpace (WithPlaceEmbedding (P.E s) (CMType.conjBy (σ₂ * σ₁)).toPlaceEmbedding) Unit).finitePart) ∧
          (let E₁ := WithPlaceEmbedding (P.E s) (CMType.conjBy σ₁).toPlaceEmbedding
          let E₂ := WithPlaceEmbedding (P.E s) (CMType.conjBy (σ₂ * σ₁)).toPlaceEmbedding
          ∀ x : Unit → 𝔸f (P.E s),
            @Space.IsJetConjugateToPi E₁ _ _ W₁ Unit _ _ 1 (stdSpace E₁ Unit)
              E₂ _ _ W₂ (stdSpace E₂ Unit) (σ₂ : ℂ →+* ℂ)
              (reindexPlaceEquiv (CMType.conjBy (σ₂ * σ₁)).toPlaceEmbedding (placeEquivOfRingEquiv E₁ σ₂)) t₁ t₂
              (@Space.ϱ E₁ _ _ W₁ Unit _ _ 1 (stdSpace E₁ Unit) (@finVec E₁ _ _ W₁ Unit x)
                (@Space.vacElem E₁ _ _ W₁ Unit _ _ 1 (stdSpace E₁ Unit)))
              (@Space.ϱ E₂ _ _ W₂ Unit _ _ 1 (stdSpace E₂ Unit) (@finVec E₂ _ _ W₂ Unit x) F₂))) :
    ∀ Φ : P.BottomCMType,
      ∃ (σ₀ : ℂ ≃+* ℂ)
        (W₀ : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding))
        (t₀ : InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding) → ℂ),
        bottomCMTypeOfAut P σ₀ = Φ ∧
        IsExistentialCosetTransition P s s₀ σ₀ W₀ t₀ := by
  have h_aligned : ∀ (n : ℕ) (Φ : P.BottomCMType),
      IsAlignedAtBase P Φ → (flippedPlaces P Φ).card = n →
      ∃ (σ₀ : ℂ ≃+* ℂ)
        (W₀ : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding))
        (t₀ : InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding) → ℂ),
        bottomCMTypeOfAut P σ₀ = Φ ∧
        IsExistentialCosetTransition P s s₀ σ₀ W₀ t₀ := by
    intro n
    induction n with
    | zero =>
      intro Φ _ hcard
      have hΦ : Φ = P.vacuumBottomCMType :=
        (flippedPlaces_eq_empty_iff P Φ).1 (Finset.card_eq_zero.1 hcard)
      subst hΦ
      obtain ⟨W₀, t₀, htr⟩ := exists_existentialCosetTransition_one P s hs₀
      exact ⟨1, W₀, t₀, bottomCMTypeOfAut_one P, htr⟩
    | succ m ih =>
      intro Φ hA hcard
      have hne : (flippedPlaces P Φ).Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨ψ, hψ⟩ := hne
      have hψ_ne_base : ψ ≠ P.basePlace := by
        rintro rfl
        simp only [flippedPlaces, Finset.mem_filter, Finset.mem_univ, true_and] at hψ
        exact hψ hA
      let Φ' := flipAtPlace P ψ Φ
      have hA' : IsAlignedAtBase P Φ' := isAlignedAtBase_flipAtPlace_of_ne P hψ_ne_base hA
      have hcard' : (flippedPlaces P Φ').card = m := by
        rw [flippedPlaces_flipAtPlace_of_mem P hψ, Finset.card_erase_of_mem hψ, hcard]
        omega
      obtain ⟨σ₁, W₁, t₁, hσ₁, hleg1⟩ := ih Φ' hA' hcard'
      obtain ⟨σ₂, W₂, t₂, F₂, hσ₂, hsd₂, hsemi₂, ht₂, hF₂, hJ₂⟩ :=
        h_flip Φ' ψ hA' hψ_ne_base σ₁ W₁ t₁ hσ₁ hleg1
      have hcomp :=
        exists_existentialCosetTransition_comp P s hs₀ σ₁ σ₂ W₁ t₁ hleg1 W₂ hsd₂ hsemi₂ ht₂
          (mem_finitePart_of_letI W₂ hF₂) hJ₂
      refine ⟨σ₂ * σ₁, W₂, t₂, ?_, hcomp⟩
      rw [hσ₂, flipAtPlace_involutive]
  intro Φ
  by_cases hA : IsAlignedAtBase P Φ
  · exact h_aligned (flippedPlaces P Φ).card Φ hA rfl
  · have hAc : IsAlignedAtBase P (conjBottomCMType P Φ) :=
      (isAlignedAtBase_conjBottomCMType_iff P Φ).2 hA
    obtain ⟨σ₀, W₀, t₀, hσ₀, hleg⟩ :=
      h_aligned (flippedPlaces P (conjBottomCMType P Φ)).card (conjBottomCMType P Φ) hAc rfl
    obtain ⟨W₁, t₁, htr⟩ :=
      exists_existentialCosetTransition_starRingAut_mul P s hs₀ σ₀ W₀ t₀ hleg
    refine ⟨starRingAut * σ₀, W₁, t₁, ?_, htr⟩
    rw [bottomCMTypeOfAut_starRingAut_mul, hσ₀, conjBottomCMType_involutive]

end GeometricExistentialCocycle

/-! ## Source-scale regauging & `JointStageRealization` field-extension / axis-rescaling transport -/

section SourceScaleRegauge

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

private lemma coeff_rename_equiv_local {α β A : Type*} [CommRing A] (e : α ≃ β)
    (F : MvPowerSeries α A) (d : β →₀ ℕ) :
    MvPowerSeries.coeff d (MvPowerSeries.rename e F) =
      MvPowerSeries.coeff (d.comapDomain e e.injective.injOn) F := by
  have h_emb : Finsupp.embDomain e.toEmbedding (d.comapDomain e e.injective.injOn) = d := by
    ext x
    rw [Finsupp.embDomain_apply, dite_eq_left ⟨e.symm x, e.apply_symm_apply x⟩,
      Finsupp.comapDomain_apply]
    congr 1
    exact Classical.choose_spec (⟨e.symm x, e.apply_symm_apply x⟩ : ∃ y, e y = x)
  conv_lhs => rw [← h_emb]
  exact MvPowerSeries.coeff_embDomain_rename e.toEmbedding F _

private lemma rename_rescale_equiv {α β A : Type*} [CommRing A] (e : α ≃ β) (a : α → A)
    (F : MvPowerSeries α A) :
    MvPowerSeries.rename e (MvPowerSeries.rescale a F) =
      MvPowerSeries.rescale (fun y ↦ a (e.symm y)) (MvPowerSeries.rename e F) := by
  ext d
  rw [coeff_rename_equiv_local, MvPowerSeries.coeff_rescale,
    MvPowerSeries.coeff_rescale, coeff_rename_equiv_local]
  congr 1
  have hdom : d.comapDomain e e.injective.injOn = Finsupp.embDomain e.symm.toEmbedding d := by
    ext x
    rw [Finsupp.comapDomain_apply]
    conv_rhs => rw [show x = e.symm (e x) from (e.symm_apply_apply x).symm]
    exact (Finsupp.embDomain_apply_self e.symm.toEmbedding d (e x)).symm
  rw [hdom, Finsupp.prod_embDomain]
  rfl

/-- Single-vector regauging for `Space.IsJetConjugateToPi`: multiplying the source scales by any
`u : InfinitePlace E → ℂ` multiplies the target scales by `j ↦ σ (u (e.symm j))`. -/
theorem isJetConjugateToPi_regauge
    {E E' : Type} [Field E] [CMType E] [WeilData E]
    [Field E'] [CMType E'] [WeilData E']
    {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
    {V : Space E n ε} {V' : Space E' n ε}
    {σ : ℂ →+* ℂ} {e : InfinitePlace E ≃ InfinitePlace E'}
    {s : InfinitePlace E → ℂ} {t : InfinitePlace E' → ℂ}
    {f : 𝒮 V} {g : 𝒮 V'}
    (h : Space.IsJetConjugateToPi σ e s t f g) (u : InfinitePlace E → ℂ) :
    Space.IsJetConjugateToPi σ e (fun i ↦ u i * s i) (fun j ↦ σ (u (e.symm j)) * t j) f g := by
  let r := e.symm.prodCongr (Equiv.refl n)
  change (V.jetSeriesPi (fun i ↦ u i * s i) f).map σ =
    MvPowerSeries.rename r (V'.jetSeriesPi (fun j ↦ σ (u (e.symm j)) * t j) g)
  rw [V.jetSeriesPi_mul_eq_rescale, V'.jetSeriesPi_mul_eq_rescale, New.map_rescale, h,
    rename_rescale_equiv r]
  congr 2
  funext x
  simp [r]

/-- Regauging `ERH.IntrinsicWeil.IsRankOneVacuumJetConj` by arbitrary `u : P.Φ s → ℂ`. -/
theorem isRankOneVacuumJetConj_regauge
    {P : Parameters k} {s : ℕ} {s₀ : P.Φ s → ℂ} {σ : ℂ ≃+* ℂ}
    {Φ' : InfinitePlace (P.E s) → (P.E s →+* ℂ)} {hmk' : ∀ v, InfinitePlace.mk (Φ' v) = v}
    {e : P.Φ s ≃ InfinitePlace (WithPlaceEmbedding (P.E s) ⟨Φ', hmk'⟩)}
    {W : WeilData (WithPlaceEmbedding (P.E s) ⟨Φ', hmk'⟩)}
    {t : InfinitePlace (WithPlaceEmbedding (P.E s) ⟨Φ', hmk'⟩) → ℂ}
    (h : @ERH.IntrinsicWeil.IsRankOneVacuumJetConj k _ _ _ P s s₀ σ Φ' hmk' e W t)
    (u : P.Φ s → ℂ) :
    @ERH.IntrinsicWeil.IsRankOneVacuumJetConj k _ _ _ P s (fun i ↦ u i * s₀ i) σ Φ' hmk' e W
      (fun j ↦ σ (u (e.symm j)) * t j) := by
  obtain ⟨F_tgt, hF_tgt, hJ⟩ := h
  exact ⟨F_tgt, hF_tgt, fun x ↦ isJetConjugateToPi_regauge (hJ x) u⟩

/-- Regauging `IsExistentialCosetTransition` by any nonzero `u : P.Φ s → ℂ` (preserving the exact
chosen Weil datum `W`, characters, and finite-part vector). -/
theorem IsExistentialCosetTransition.regauge
    {P : Parameters k} {s : ℕ} {s₀ : P.Φ s → ℂ} {σ₀ : ℂ ≃+* ℂ}
    {W₀ : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding)}
    {t₀ : InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding) → ℂ}
    (h : IsExistentialCosetTransition P s s₀ σ₀ W₀ t₀)
    {u : P.Φ s → ℂ} (hu : ∀ i : P.Φ s, u i ≠ 0) :
    IsExistentialCosetTransition P s (fun i ↦ u i * s₀ i) σ₀ W₀
      (fun j ↦ σ₀ (u ((placeEquivOfRingEquiv (P.E s) σ₀).symm j)) * t₀ j) :=
  ⟨h.1, h.2.1, fun w ↦ mul_ne_zero ((map_ne_zero σ₀).2 (hu _)) (h.2.2.1 w),
    isRankOneVacuumJetConj_regauge h.2.2.2 u⟩

private lemma isRankOneVacuumJetConj_congr
    {P : Parameters k} {s : ℕ} {s₁ s₂ : P.Φ s → ℂ} {σ : ℂ ≃+* ℂ}
    {Φ' : InfinitePlace (P.E s) → (P.E s →+* ℂ)} {hmk' : ∀ v, InfinitePlace.mk (Φ' v) = v}
    {e : P.Φ s ≃ InfinitePlace (WithPlaceEmbedding (P.E s) ⟨Φ', hmk'⟩)}
    {W : WeilData (WithPlaceEmbedding (P.E s) ⟨Φ', hmk'⟩)}
    {t₁ t₂ : InfinitePlace (WithPlaceEmbedding (P.E s) ⟨Φ', hmk'⟩) → ℂ}
    (hs : s₁ = s₂) (ht : t₁ = t₂)
    (h : @ERH.IntrinsicWeil.IsRankOneVacuumJetConj k _ _ _ P s s₁ σ Φ' hmk' e W t₁) :
    @ERH.IntrinsicWeil.IsRankOneVacuumJetConj k _ _ _ P s s₂ σ Φ' hmk' e W t₂ := by
  subst hs; subst ht; exact h

/-- Reversibility of source-scale regauging for `IsExistentialCosetTransition`. -/
theorem isExistentialCosetTransition_regauge_iff
    {P : Parameters k} {s : ℕ} {s₀ : P.Φ s → ℂ} {σ₀ : ℂ ≃+* ℂ}
    {W₀ : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding)}
    {t₀ : InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding) → ℂ}
    {u : P.Φ s → ℂ} (hu : ∀ i : P.Φ s, u i ≠ 0) :
    IsExistentialCosetTransition P s (fun i ↦ u i * s₀ i) σ₀ W₀
      (fun j ↦ σ₀ (u ((placeEquivOfRingEquiv (P.E s) σ₀).symm j)) * t₀ j) ↔
    IsExistentialCosetTransition P s s₀ σ₀ W₀ t₀ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.regauge hu⟩
  have hinv := h.regauge (u := fun i ↦ (u i)⁻¹) (fun i ↦ inv_ne_zero (hu i))
  have hs : (fun i ↦ (u i)⁻¹ * (u i * s₀ i)) = s₀ := by
    funext i; exact inv_mul_cancel_left₀ (hu i) (s₀ i)
  let E₀ := WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding
  have ht : (fun j : InfinitePlace E₀ ↦
      σ₀ ((u ((placeEquivOfRingEquiv (P.E s) σ₀).symm j))⁻¹) *
        (σ₀ (u ((placeEquivOfRingEquiv (P.E s) σ₀).symm j)) * t₀ j)) = t₀ := by
    funext j
    rw [map_inv₀]
    exact inv_mul_cancel_left₀ ((map_ne_zero σ₀).2 (hu _)) (t₀ j)
  exact ⟨h.1, h.2.1, fun w ↦ right_ne_zero_of_mul (h.2.2.1 w),
    isRankOneVacuumJetConj_congr hs ht hinv.2.2.2⟩

/-- Regauging `ERH.ConjugateDatum.ExistentialCMThetaConjugation` by ANY nonzero algebraic scale
vector `u : P.Φ s → L` (`[NumberField L]`, ZERO norm-1 restriction; shifts the log-squared table
by `+ 2 * log ‖ρ (u i)‖` over `F ⊔ L`). -/
theorem existentialCMThetaConjugation_regauge
    {P : Parameters k} {s : ℕ} {s₀ : P.Φ s → ℂ}
    {F : IntermediateField ℚ ℂ} [NumberField F]
    {μ : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ}
    (h : ERH.ConjugateDatum.ExistentialCMThetaConjugation P s s₀ F μ)
    {L : IntermediateField ℚ ℂ} [NumberField L]
    (u : P.Φ s → L) (hu : ∀ i : P.Φ s, u i ≠ 0) :
    letI : NumberField ↥(F ⊔ L) :=
      { to_finiteDimensional := IntermediateField.finiteDimensional_sup F L }
    ERH.ConjugateDatum.ExistentialCMThetaConjugation P s (fun i ↦ L.val (u i) * s₀ i) (F ⊔ L)
      (fun ρ i ↦
        μ (ρ.comp (IntermediateField.inclusion le_sup_left)) i +
          2 * Real.log ‖ρ (IntermediateField.inclusion le_sup_right (u i))‖) := by
  let : NumberField ↥(F ⊔ L) :=
    { to_finiteDimensional := IntermediateField.finiteDimensional_sup F L }
  intro σ
  obtain ⟨W, t, hsd, hsemi, ht, hμ, hJ⟩ := h σ
  let e := placeEquivOfRingEquiv (P.E s) σ
  let uC : P.Φ s → ℂ := fun i ↦ L.val (u i)
  have huC (i : P.Φ s) : uC i ≠ 0 := (map_ne_zero L.val).2 (hu i)
  have hσu (i : P.Φ s) : σ (uC i) ≠ 0 := (map_ne_zero σ).2 (huC i)
  refine ⟨W, fun j ↦ σ (uC (e.symm j)) * t j, hsd, hsemi,
    fun w ↦ mul_ne_zero (hσu _) (ht w), fun τ ↦ ?_, isRankOneVacuumJetConj_regauge hJ uC⟩
  have hcompF :
      ((σ.toRingHom.comp (F ⊔ L).val.toRingHom).toRatAlgHom.comp
        (IntermediateField.inclusion le_sup_left)) =
      (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom := by
    ext x; rfl
  have hlog : Real.log (‖σ (uC τ) * t (e τ)‖ ^ 2) =
      Real.log (‖t (e τ)‖ ^ 2) + 2 * Real.log ‖σ (uC τ)‖ := by
    rw [norm_mul, mul_pow,
      Real.log_mul (pow_ne_zero 2 (norm_ne_zero_iff.2 (hσu τ)))
        (pow_ne_zero 2 (norm_ne_zero_iff.2 (ht (e τ)))),
      Real.log_pow, Nat.cast_ofNat, add_comm]
  exact ((congrArg (fun x ↦ Real.log (‖σ (uC x) * t (e τ)‖ ^ 2)) (e.symm_apply_apply τ)).trans
    hlog).trans (congrArg₂ (· + ·) ((hμ τ).trans (congrArg (fun f ↦ μ f τ) hcompF.symm)) rfl)

/-- Exact invariance of `IsExistentialCosetTransition` under `ERH.JointStageRealization.extendField`. -/
theorem isExistentialCosetTransition_jointStageRealization_extendField_iff
    {P : Parameters k} {s : ℕ} (R : ERH.JointStageRealization P s)
    (M : IntermediateField ℚ ℂ) [NumberField M] (hKM : R.model.K ≤ M)
    (σ₀ : ℂ ≃+* ℂ)
    (W₀ : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding))
    (t₀ : InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding) → ℂ) :
    IsExistentialCosetTransition P s (R.extendField M hKM).model.s_upper σ₀ W₀ t₀ ↔
      IsExistentialCosetTransition P s R.model.s_upper σ₀ W₀ t₀ :=
  Iff.rfl

/-- Transport of `IsExistentialCosetTransition` across any axis-rescaling between two M1
`ERH.JointStageRealization`s (in particular `ERH.ConjugateHostEndpoint.jointStageRealization_rescaleAxes`
and `exists_primitiveAxes_jointStageRealization`). -/
theorem isExistentialCosetTransition_jointStageRealization_regauge_iff
    {P : Parameters k} {s : ℕ} (R R' : ERH.JointStageRealization P s)
    {u : P.Φ s → ℂ} (hu : ∀ i : P.Φ s, u i ≠ 0)
    (hs_eq : ∀ i : P.Φ s, R'.model.s_upper i = u i * R.model.s_upper i)
    (σ₀ : ℂ ≃+* ℂ)
    (W₀ : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding))
    (t₀ : InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding) → ℂ) :
    IsExistentialCosetTransition P s R'.model.s_upper σ₀ W₀
      (fun j ↦ σ₀ (u ((placeEquivOfRingEquiv (P.E s) σ₀).symm j)) * t₀ j) ↔
    IsExistentialCosetTransition P s R.model.s_upper σ₀ W₀ t₀ := by
  rw [show R'.model.s_upper = fun i ↦ u i * R.model.s_upper i from funext hs_eq]
  exact isExistentialCosetTransition_regauge_iff hu

/-- Transport of `ExistentialCMThetaConjugation` across any algebraic axis-rescaling between two M1
`ERH.JointStageRealization`s (directly pairing with `carbon-1`'s `jointStageRealization_rescaleAxes`
and `exists_primitiveAxes_jointStageRealization`). -/
theorem existentialCMThetaConjugation_jointStageRealization_regauge
    {P : Parameters k} {s : ℕ} (R R' : ERH.JointStageRealization P s)
    {F : IntermediateField ℚ ℂ} [NumberField F]
    {μ : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ}
    (h : ERH.ConjugateDatum.ExistentialCMThetaConjugation P s R.model.s_upper F μ)
    {L : IntermediateField ℚ ℂ} [NumberField L]
    (u : P.Φ s → L) (hu : ∀ i : P.Φ s, u i ≠ 0)
    (hs_eq : ∀ i : P.Φ s, R'.model.s_upper i = L.val (u i) * R.model.s_upper i) :
    letI : NumberField ↥(F ⊔ L) :=
      { to_finiteDimensional := IntermediateField.finiteDimensional_sup F L }
    ERH.ConjugateDatum.ExistentialCMThetaConjugation P s R'.model.s_upper (F ⊔ L)
      (fun ρ i ↦
        μ (ρ.comp (IntermediateField.inclusion le_sup_left)) i +
          2 * Real.log ‖ρ (IntermediateField.inclusion le_sup_right (u i))‖) := by
  rw [show R'.model.s_upper = fun i ↦ L.val (u i) * R.model.s_upper i from funext hs_eq]
  exact existentialCMThetaConjugation_regauge h u hu

end SourceScaleRegauge

/-! ## Target-frame principal rescaling (`WeilDataChange` with `D.u = 1`) for `IsExistentialCosetTransition` -/

section TargetPrincipalRescaling

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

private lemma weilDataChange_symm_of_u_eq_one {E : Type*} [Field E] [CMType E]
    {W₁ W₂ : WeilData E} {r : Eˣ} (D : WeilDataChange W₁ W₂ r) (hu : D.u = 1) :
    ∃ D' : WeilDataChange W₂ W₁ r⁻¹,
      D'.u = 1 ∧ ∀ τ : InfinitePlace E, D'.phase τ * D.phase τ = 1 := by
  have hj : W₂.j * (r⁻¹ : Eˣ).val * star (r⁻¹ : Eˣ).val = W₁.j := by
    rw [← D.j_eq, Units.val_inv_eq_inv_val, star_inv₀]
    have hr : (r : E) ≠ 0 := r.ne_zero
    have hrs : star (r : E) ≠ 0 := star_ne_zero.2 hr
    field_simp [hr, hrs]
  have hα : W₂.α.val * (1 : unitary (𝔸f E)).val =
      algebraMap E (𝔸f E) (r⁻¹ : Eˣ).val * W₁.α.val := by
    have h1 : W₁.α.val = algebraMap E (𝔸f E) (r : E) * W₂.α.val := by
      simpa [hu] using D.alpha_eq
    change W₂.α.val * 1 = algebraMap E (𝔸f E) (r⁻¹ : Eˣ).val * W₁.α.val
    rw [mul_one, h1, ← mul_assoc, ← map_mul, Units.val_inv_eq_inv_val, inv_mul_cancel₀ r.ne_zero,
      map_one, one_mul]
  let D' : WeilDataChange W₂ W₁ r⁻¹ :=
    { j_eq := hj
      u := 1
      alpha_eq := hα
      selfDualAddChar_eq := fun z ↦ (D.selfDualAddChar_eq z).symm
      semichar_eq := fun z hz ↦ (D.semichar_eq z hz).symm }
  refine ⟨D', rfl, fun τ ↦ ?_⟩
  change (Φ τ (r⁻¹ : Eˣ).val / (‖Φ τ (r⁻¹ : Eˣ).val‖ : ℂ)) *
      (Φ τ (r : E) / (‖Φ τ (r : E)‖ : ℂ)) = 1
  have hnz : Φ τ (r : E) ≠ 0 := (map_ne_zero (Φ τ)).2 r.ne_zero
  have hnn : (‖Φ τ (r : E)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hnz)
  rw [Units.val_inv_eq_inv_val, map_inv₀, norm_inv, Complex.ofReal_inv]
  field_simp [hnz, hnn]

/-- **Target-frame principal rescaling of `IsExistentialCosetTransition` (`D.u = 1`):**
Any principal `WeilDataChange W₁ W₂ r` with `D.u = 1` (e.g. passing from a calibrated period frame
`W₂` to a bounded normalized Weil datum `W₁` via `r = d_E / q`) transports
`IsExistentialCosetTransition P s s₀ σ W₂ t₂` to `W₁` at the phased target scale
`fun w ↦ D.phase w * t₂ w`, preserving BOTH finite characters AND exact scale norms
`‖D.phase w * t₂ w‖ = ‖t₂ w‖`. -/
theorem IsExistentialCosetTransition.transport_principalRescaling
    {P : Parameters k} {s : ℕ} {s₀ : P.Φ s → ℂ} {σ : ℂ ≃+* ℂ}
    {W₁ W₂ : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding)}
    {r : (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding)ˣ}
    (D : WeilDataChange W₁ W₂ r) (hu : D.u = 1)
    {t₂ : InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding) → ℂ}
    (h : IsExistentialCosetTransition P s s₀ σ W₂ t₂) :
    IsExistentialCosetTransition P s s₀ σ W₁ (fun w ↦ D.phase w * t₂ w) :=
  ⟨fun z ↦ (h.1 z).trans (D.selfDualAddChar_eq z).symm,
    fun z hz ↦ (h.2.1 z hz).trans (D.semichar_eq z hz).symm,
    fun w ↦ mul_ne_zero (D.phase_ne_zero w) (h.2.2.1 w),
    TateReciprocity.transport_rankOneVacuumJetConj_of_u_eq_one D hu h.2.2.2⟩

/-- Reversibility of target-frame principal rescaling (`D.u = 1`) for `IsExistentialCosetTransition`. -/
theorem isExistentialCosetTransition_transport_principalRescaling_iff
    {P : Parameters k} {s : ℕ} {s₀ : P.Φ s → ℂ} {σ : ℂ ≃+* ℂ}
    {W₁ W₂ : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding)}
    {r : (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding)ˣ}
    (D : WeilDataChange W₁ W₂ r) (hu : D.u = 1)
    {t₂ : InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding) → ℂ} :
    IsExistentialCosetTransition P s s₀ σ W₁ (fun w ↦ D.phase w * t₂ w) ↔
      IsExistentialCosetTransition P s s₀ σ W₂ t₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.transport_principalRescaling D hu⟩
  obtain ⟨D', hu', hph⟩ := weilDataChange_symm_of_u_eq_one D hu
  have hback := h.transport_principalRescaling D' hu'
  have ht_eq : (fun w ↦ D'.phase w * (D.phase w * t₂ w)) = t₂ := by
    funext w
    rw [← mul_assoc, hph w, one_mul]
  rw [ht_eq] at hback
  exact hback

/-- **Normalized-frame `ExistentialCMThetaConjugation` via target principal rescaling (`D.u = 1`):**
Given, for each `σ : ℂ ≃+* ℂ`, an `IsExistentialCosetTransition` on `(W₂, t₂)` with logarithmic
table `μ` and a principal change `D : WeilDataChange W₁ W₂ r` (`D.u = 1`), the normalized Weil
datum `W₁` at the unit-modulus phased scale `fun w ↦ D.phase w * t₂ w` witnesses
`ERH.ConjugateDatum.ExistentialCMThetaConjugation P s s₀ F μ` with the exact same table `μ`. -/
theorem existentialCMThetaConjugation_of_principalRescaling
    {P : Parameters k} {s : ℕ} {s₀ : P.Φ s → ℂ}
    {F : IntermediateField ℚ ℂ} [NumberField F]
    {μ : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ}
    (h : ∀ σ : ℂ ≃+* ℂ,
      let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
      let e := placeEquivOfRingEquiv (P.E s) σ
      ∃ (W₁ W₂ : WeilData E') (r : E'ˣ) (D : WeilDataChange W₁ W₂ r) (t₂ : InfinitePlace E' → ℂ),
        D.u = 1 ∧
        IsExistentialCosetTransition P s s₀ σ W₂ t₂ ∧
        (∀ τ : P.Φ s, Real.log (‖t₂ (e τ)‖ ^ 2) =
          μ (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom τ)) :
    ERH.ConjugateDatum.ExistentialCMThetaConjugation P s s₀ F μ := by
  intro σ
  obtain ⟨W₁, W₂, r, D, t₂, hu, htr, hμ⟩ := h σ
  have htr₁ := htr.transport_principalRescaling D hu
  refine ⟨W₁, fun w ↦ D.phase w * t₂ w, htr₁.1, htr₁.2.1, htr₁.2.2.1, fun τ ↦ ?_, htr₁.2.2.2⟩
  rw [norm_mul, D.norm_phase, one_mul]
  exact hμ τ

end TargetPrincipalRescaling

end ChosenFrameComposition

end ERH.CMReciprocityTransport

end
