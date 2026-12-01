import New.Derivatives.Vacuum.ConjugateDatum
import New.Derivatives.Vacuum.CubicalSteinitz
import New.Derivatives.Vacuum.FirstMapVacuumBound
import New.Derivatives.Vacuum.IntrinsicWeilObstructions
import New.Derivatives.Vacuum.MarkedRosatiGerms
import New.Derivatives.Vacuum.TateReciprocityWeilData

/-!
# Milne §4 → Milne §3 Cocycle Reduction for `RawOneSidedCMThetaConjugation`

This file proves the exact `Aut(ℂ)` cocycle and composition laws for two-space per-place jet
conjugations `New.Space.IsJetConjugationToPi`, connects them directly to Team E T10's genuine
arithmetic CM-reciprocity producers (`CMType.reflexField`, `CMType.reflexFiniteNorm`,
`CMType.reflexFiniteNorm_represents_tate`, `CMType.exists_reflex_representative`,
`ERH.TateReciprocity.exists_pos_rat_of_reflex_tate`,
`ERH.TateReciprocity.exists_norm_eq_nat_modFour_of_pos_rat`), and reduces the live non-vacuous
flagship target `ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s s₀ F μ_emb` (existential
`W_raw`; the universal-`W` form `SingleSigmaCMThetaConjugation` is refuted in
`SingleSigmaFrameObstruction` and `PhysicalThetaTransport §11`) — and from some stage on,
`ERH.HasOneSidedConjugateDatum P s (S.val s)` — to:

1. **Milne §3 (reflex-field-fixing automorphisms only):** `τ : ℂ ≃+* ℂ` preserving the conjugate CM
   type `(CMType.conjBy (E := E₀) τ).toPlaceEmbedding = (CMType.conjBy (E := P.E s) σ₀).toPlaceEmbedding`
   (proved equivalent to fixing `CMType.reflexField E₀` pointwise), with the first-leg principal
   coset transition and rank-1 jet conjugation witness `IsRankOneVacuumJetConj` supplied
   (incorporating `erh-22`'s `erh-22-cm-reflex-caller` design directly on the non-vacuous existential
   target), and with bottom-field descent of `CMType.reflexFiniteNorm E₀` + canonical reflex-Tate
   `WeilData` (`exists_reflex_tate_weilData_on_conjBy`) + Milne 10.9 principal-rescaling transport
   (`D.u = 1`) discharging every arithmetic norm, positivity, `selfDualAddChar`, and `semichar`
   obligation automatically; and
2. **At most `2 ^ [k : ℚ] - 2` nontrivial stage-independent bottom-CM-type coset transitions:**
   both the identity coset `P.vacuumBottomCMType` (`σ₀ = 1`) AND the complex-conjugation coset
   `bottomCMTypeOfAut P starRingAut` (`σ₀ = starRingAut`, with bottom-field multiplier
   `π_star = -1 ∈ P.Fˣ`, `b_star = 1 ∈ (𝔸f P.F)ˣ`, `q_star = 1 - ζ₃ ∈ (P.E s)ˣ`,
   `q_star * star q_star = 3`) are discharged unconditionally for every totally real `k`
   (eliminating ALL bottom-CM-type coset transitions when `k = ℚ`).
-/

noncomputable section

namespace ERH.CMReciprocityTransport

open New NumberField InfinitePlace Complex Space WeilData stdLattice

/-! ## §1. `Aut(ℂ)` cocycle law for `placeEquivOfRingEquiv` and `CMType.conjBy` -/

section CocycleLaw

/-- Exact `Aut(ℂ)` composition law for `placeEquivOfRingEquiv` on `WithPlaceEmbedding`. -/
lemma placeEquivOfRingEquiv_mul {E : Type*} [Field E] [cE : CMType E]
    (σ₁ σ₂ : ℂ ≃+* ℂ) (v : InfinitePlace E) :
    placeEquivOfRingEquiv (WithPlaceEmbedding E (cE.conjBy σ₁).toPlaceEmbedding) σ₂
        (placeEquivOfRingEquiv E σ₁ v) =
      placeEquivOfRingEquiv E (σ₂ * σ₁) v := by
  let E₁ := WithPlaceEmbedding E (cE.conjBy σ₁).toPlaceEmbedding
  change InfinitePlace.mk ((σ₂ : ℂ →+* ℂ).comp
      (@PlaceEmbedding.Φ E₁ _ (cE.conjBy σ₁).toPlaceEmbedding (placeEquivOfRingEquiv E σ₁ v))) =
    InfinitePlace.mk (((σ₂ * σ₁ : ℂ ≃+* ℂ) : ℂ →+* ℂ).comp (Φ v))
  congr 1
  ext x
  change σ₂ (@PlaceEmbedding.Φ E _ (cE.conjBy σ₁).toPlaceEmbedding
      (placeEquivOfRingEquiv E σ₁ v) x) = σ₂ (σ₁ (Φ v x))
  rw [← cE.conjBy_Phi σ₁ v x]

/-- Exact `Aut(ℂ)` composition law for `CMType.conjBy` on `PlaceEmbedding`:
conjugating `CMType.conjBy σ₁` by `σ₂` gives the exact `PlaceEmbedding` of `CMType.conjBy (σ₂ * σ₁)`. -/
lemma conjBy_mul {E : Type*} [Field E] [cE : CMType E] (σ₁ σ₂ : ℂ ≃+* ℂ) :
    (CMType.conjBy (E := WithPlaceEmbedding E (cE.conjBy σ₁).toPlaceEmbedding) σ₂).toPlaceEmbedding =
      (cE.conjBy (σ₂ * σ₁)).toPlaceEmbedding := by
  let E₁ := WithPlaceEmbedding E (cE.conjBy σ₁).toPlaceEmbedding
  have hΦ :
      (CMType.conjBy (E := E₁) σ₂).toPlaceEmbedding.Φ = (cE.conjBy (σ₂ * σ₁)).toPlaceEmbedding.Φ := by
    funext w
    ext x
    obtain ⟨v, rfl⟩ := (placeEquivOfRingEquiv E (σ₂ * σ₁)).surjective w
    let v₁ : InfinitePlace E₁ := placeEquivOfRingEquiv E σ₁ v
    have hv₁ : placeEquivOfRingEquiv E₁ σ₂ v₁ = placeEquivOfRingEquiv E (σ₂ * σ₁) v :=
      placeEquivOfRingEquiv_mul σ₁ σ₂ v
    have hL :
        (CMType.conjBy (E := E₁) σ₂).toPlaceEmbedding.Φ (placeEquivOfRingEquiv E (σ₂ * σ₁) v) x =
          σ₂ (σ₁ (Φ v x)) := by
      rw [← hv₁, ← CMType.conjBy_Phi (E := E₁) σ₂ v₁ x]
      change σ₂ (@PlaceEmbedding.Φ E _ (cE.conjBy σ₁).toPlaceEmbedding
        (placeEquivOfRingEquiv E σ₁ v) x) = σ₂ (σ₁ (Φ v x))
      rw [← cE.conjBy_Phi σ₁ v x]
    have hR : (cE.conjBy (σ₂ * σ₁)).toPlaceEmbedding.Φ (placeEquivOfRingEquiv E (σ₂ * σ₁) v) x =
        σ₂ (σ₁ (Φ v x)) :=
      (cE.conjBy_Phi (σ₂ * σ₁) v x).symm
    exact hL.trans hR.symm
  rcases h1 : (CMType.conjBy (E := E₁) σ₂).toPlaceEmbedding with ⟨Φ₁, mk₁⟩
  rcases h2 : (cE.conjBy (σ₂ * σ₁)).toPlaceEmbedding with ⟨Φ₂, mk₂⟩
  rw [h1, h2] at hΦ
  dsimp only at hΦ
  subst hΦ
  rfl

/-- `CMType.conjBy 1` is the original `PlaceEmbedding`. -/
lemma conjBy_one {E : Type*} [Field E] [cE : CMType E] :
    (cE.conjBy (1 : ℂ ≃+* ℂ)).toPlaceEmbedding = cE.toPlaceEmbedding := by
  have he : placeEquivOfRingEquiv E (1 : ℂ ≃+* ℂ) = Equiv.refl (InfinitePlace E) :=
    Equiv.ext fun v ↦ by
      change InfinitePlace.mk ((RingHom.id ℂ).comp (Φ v)) = v
      simp
  have hΦ : (cE.conjBy (1 : ℂ ≃+* ℂ)).toPlaceEmbedding.Φ = cE.toPlaceEmbedding.Φ := by
    funext w
    ext x
    change (1 : ℂ ≃+* ℂ) (Φ ((placeEquivOfRingEquiv E (1 : ℂ ≃+* ℂ)).symm w) x) = Φ w x
    rw [he]
    rfl
  rcases h1 : (cE.conjBy (1 : ℂ ≃+* ℂ)).toPlaceEmbedding with ⟨Φ₁, mk₁⟩
  rcases h2 : cE.toPlaceEmbedding with ⟨Φ₂, mk₂⟩
  rw [h1, h2] at hΦ
  dsimp only at hΦ
  subst hΦ
  rfl

/-- An automorphism `τ : ℂ ≃+* ℂ` leaves `cE.toPlaceEmbedding` fixed under `CMType.conjBy` if and
only if `τ` permutes the set of CM-type embeddings `{Φ v | v : InfinitePlace E}` into itself
(equivalently, `τ` fixes the reflex field `E*` pointwise). -/
lemma conjBy_toPlaceEmbedding_eq_self_iff {E : Type*} [Field E] [cE : CMType E] (τ : ℂ ≃+* ℂ) :
    (cE.conjBy τ).toPlaceEmbedding = cE.toPlaceEmbedding ↔
      ∀ v : InfinitePlace E, ∃ w : InfinitePlace E, (τ : ℂ →+* ℂ).comp (Φ v) = Φ w := by
  constructor
  · intro h v
    refine ⟨placeEquivOfRingEquiv E τ v, RingHom.ext fun x ↦ ?_⟩
    change τ (Φ v x) = Φ (placeEquivOfRingEquiv E τ v) x
    rw [cE.conjBy_Phi τ v x]
    exact congrArg (fun pe : PlaceEmbedding E ↦ pe.Φ (placeEquivOfRingEquiv E τ v) x) h
  · intro h
    have hΦ : (cE.conjBy τ).toPlaceEmbedding.Φ = cE.toPlaceEmbedding.Φ := by
      funext u
      let v : InfinitePlace E := (placeEquivOfRingEquiv E τ).symm u
      have hv : placeEquivOfRingEquiv E τ v = u := (placeEquivOfRingEquiv E τ).apply_symm_apply u
      obtain ⟨w, hw⟩ := h v
      have hwu : w = u := by
        rw [← hv]
        change w = InfinitePlace.mk ((τ : ℂ →+* ℂ).comp (Φ v))
        rw [hw, mk_Φ]
      subst hwu
      ext x
      rw [← hv, ← cE.conjBy_Phi τ v x]
      change ((τ : ℂ →+* ℂ).comp (Φ v)) x = Φ ((placeEquivOfRingEquiv E τ) v) x
      rw [hv]
      exact RingHom.congr_fun hw x
    rcases h1 : (cE.conjBy τ).toPlaceEmbedding with ⟨Φ₁, mk₁⟩
    rcases h2 : cE.toPlaceEmbedding with ⟨Φ₂, mk₂⟩
    rw [h1, h2] at hΦ
    dsimp only at hΦ
    subst hΦ
    rfl

/-- If `σ` and `σ₀` induce the same conjugate `PlaceEmbedding` on `E`, then `τ = σ * σ₀⁻¹`
preserves the CM type of `WithPlaceEmbedding E (cE.conjBy σ₀).toPlaceEmbedding` (i.e., fixes its
reflex field pointwise). -/
lemma conjBy_mul_inv_eq_self {E : Type*} [Field E] [cE : CMType E] {σ σ₀ : ℂ ≃+* ℂ}
    (h : (cE.conjBy σ).toPlaceEmbedding = (cE.conjBy σ₀).toPlaceEmbedding) :
    (CMType.conjBy (E := WithPlaceEmbedding E (cE.conjBy σ₀).toPlaceEmbedding)
      (σ * σ₀⁻¹)).toPlaceEmbedding = (cE.conjBy σ₀).toPlaceEmbedding := by
  rw [conjBy_mul σ₀ (σ * σ₀⁻¹), mul_assoc, inv_mul_cancel, mul_one, h]

/-- Multiplicativity of the canonical adelic cyclotomic unit `ERH.IntrinsicWeil.cyclotomicUnit`. -/
lemma cyclotomicUnit_mul (σ₁ σ₂ : ℂ ≃+* ℂ) :
    ERH.IntrinsicWeil.cyclotomicUnit (σ₂ * σ₁) =
      ERH.IntrinsicWeil.cyclotomicUnit σ₂ * ERH.IntrinsicWeil.cyclotomicUnit σ₁ := by
  apply Units.ext
  apply Subtype.ext
  refine eq_of_forall_ψf_mul_eq fun t ↦ Subtype.ext ?_
  have hid (z : 𝔸f ℚ) : finAdeleIncl ℚ ℚ z = z := adeleMap_id z
  have h12 := ERH.IntrinsicWeil.map_ψf_eq_cyclotomicUnit (σ₂ * σ₁) ℚ t
  have h1 := ERH.IntrinsicWeil.map_ψf_eq_cyclotomicUnit σ₁ ℚ t
  have h2 := ERH.IntrinsicWeil.map_ψf_eq_cyclotomicUnit σ₂ ℚ
    ((ERH.IntrinsicWeil.cyclotomicUnit σ₁).val.val * t)
  rw [hid] at h12 h1 h2
  have hL : (ψf ℚ (t * (ERH.IntrinsicWeil.cyclotomicUnit (σ₂ * σ₁)).val.val) : ℂ) =
      (σ₂ * σ₁ : ℂ ≃+* ℂ) (ψf ℚ t) := by
    rw [mul_comm, h12]
  have hR : (ψf ℚ (t * (ERH.IntrinsicWeil.cyclotomicUnit σ₂ *
      ERH.IntrinsicWeil.cyclotomicUnit σ₁).val.val) : ℂ) = (σ₂ * σ₁ : ℂ ≃+* ℂ) (ψf ℚ t) := by
    change (ψf ℚ (t * ((ERH.IntrinsicWeil.cyclotomicUnit σ₂).val.val *
      (ERH.IntrinsicWeil.cyclotomicUnit σ₁).val.val)) : ℂ) = σ₂ (σ₁ (ψf ℚ t))
    rw [h1, h2]
    congr 2
    ring
  exact hL.trans hR.symm

/-- On the identity automorphism `1`, the adelic cyclotomic unit is `1`. -/
lemma cyclotomicUnit_one :
    ERH.IntrinsicWeil.cyclotomicUnit (1 : ℂ ≃+* ℂ) = 1 := by
  have h := cyclotomicUnit_mul (1 : ℂ ≃+* ℂ) 1
  rw [mul_one] at h
  exact mul_left_cancel (a := ERH.IntrinsicWeil.cyclotomicUnit (1 : ℂ ≃+* ℂ))
    (h.symm.trans (mul_one _).symm)

/-- On complex conjugation `starRingAut`, the adelic cyclotomic unit is `-1`. -/
lemma cyclotomicUnit_starRingAut :
    ERH.IntrinsicWeil.cyclotomicUnit starRingAut = -1 := by
  apply Units.ext
  apply Subtype.ext
  refine eq_of_forall_ψf_mul_eq fun t ↦ Subtype.ext ?_
  have hid (z : 𝔸f ℚ) : finAdeleIncl ℚ ℚ z = z := adeleMap_id z
  have h := ERH.IntrinsicWeil.map_ψf_eq_cyclotomicUnit starRingAut ℚ t
  rw [hid] at h
  change (ψf ℚ (t * (ERH.IntrinsicWeil.cyclotomicUnit starRingAut).val.val) : ℂ) =
    (ψf ℚ (t * (-1 : 𝔸f ℚ)) : ℂ)
  rw [mul_comm t _, ← h, mul_neg, mul_one]
  change star (ψf ℚ t : ℂ) = (ψf ℚ (-t) : ℂ)
  rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj, Complex.star_def]

/-- **Exact equivalence between CM-type preservation and pointwise fixation of T10's embedded
reflex field `CMType.reflexField E`:**
for every CM field `E` and every `τ : ℂ ≃+* ℂ`,
`(cE.conjBy τ).toPlaceEmbedding = cE.toPlaceEmbedding ↔ ∀ x : CMType.reflexField E, τ x = x`. -/
theorem conjBy_toPlaceEmbedding_eq_self_iff_fixes_reflexField {E : Type} [Field E] [cE : CMType E]
    (τ : ℂ ≃+* ℂ) :
    (cE.conjBy τ).toPlaceEmbedding = cE.toPlaceEmbedding ↔
      ∀ x : CMType.reflexField E, τ (x.val : ℂ) = (x.val : ℂ) := by
  classical
  constructor
  · intro h x
    have hperm := (conjBy_toPlaceEmbedding_eq_self_iff τ).1 h
    let L := galoisClosureC E
    let g : Gal(L / ℚ) := τ.toRatAlgEquiv.restrictNormal L
    have hg_val (y : L) : (g y : ℂ) = τ (y : ℂ) :=
      τ.toRatAlgEquiv.restrictNormal_commutes L y
    have h_maps_marks (j : E →ₐ[ℚ] L) (hj : j ∈ CMType.marks E) :
        g.toAlgHom.comp j ∈ CMType.marks E := by
      rcases hj with ⟨v, rfl⟩
      obtain ⟨w, hw⟩ := hperm v
      refine ⟨w, AlgHom.ext fun a ↦ Subtype.ext ?_⟩
      change Φ w a = (g (toGaloisClosureC E (Φ v) a) : ℂ)
      rw [hg_val]
      exact (RingHom.congr_fun hw a).symm
    have hg_mem : g ∈ CMType.reflexStabilizer E := by
      intro j
      refine ⟨fun hj ↦ ?_, h_maps_marks j⟩
      let S : Finset (E →ₐ[ℚ] L) := Finset.univ.filter (fun k ↦ k ∈ CMType.marks E)
      let f : (E →ₐ[ℚ] L) → (E →ₐ[ℚ] L) := fun k ↦ g.toAlgHom.comp k
      have hf_inj : Function.Injective f := fun k₁ k₂ hk ↦
        AlgHom.ext fun a ↦ g.injective (congrArg (fun m : E →ₐ[ℚ] L ↦ m a) hk)
      have hf_sub : S.image f ⊆ S := by
        intro k hk
        obtain ⟨k₀, hk₀, rfl⟩ := Finset.mem_image.1 hk
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h_maps_marks k₀ (Finset.mem_filter.1 hk₀).2⟩
      have hf_eq : S.image f = S :=
        Finset.eq_of_subset_of_card_le hf_sub (by rw [Finset.card_image_of_injective S hf_inj])
      have hmem_im : f j ∈ S.image f := by
        rw [hf_eq]
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩
      obtain ⟨k₀, hk₀, hk₀_eq⟩ := Finset.mem_image.1 hmem_im
      have hj_eq : j = k₀ := hf_inj hk₀_eq.symm
      rw [hj_eq]
      exact (Finset.mem_filter.1 hk₀).2
    have hgx : g x.val = x.val := x.2 ⟨g, hg_mem⟩
    rw [← hg_val x.val, hgx]
  · intro hτ
    have hΦ : (cE.conjBy τ).toPlaceEmbedding.Φ = cE.toPlaceEmbedding.Φ :=
      funext fun w ↦ ERH.TateReciprocity.conjBy_Phi_eq_of_fixes_reflexField (E := E) τ hτ w
    rcases h1 : (cE.conjBy τ).toPlaceEmbedding with ⟨Φ₁, mk₁⟩
    rcases h2 : cE.toPlaceEmbedding with ⟨Φ₂, mk₂⟩
    rw [h1, h2] at hΦ
    dsimp only at hΦ
    subst hΦ
    rfl

end CocycleLaw

/-! ## §2. General composition of two-space per-place jet conjugations -/

section Composition

/-- **Composition law for two-space per-place jet conjugations:**
composing `L₁ : 𝒮 V →ₛₗ[σ₁] 𝒮 V₁` and `L₂ : 𝒮 V₁ →ₛₗ[σ₂] 𝒮 V₂` yields a `(σ₂.comp σ₁)`-semilinear
jet conjugation `L₂ ∘ₛₗ L₁ : 𝒮 V →ₛₗ[σ₂.comp σ₁] 𝒮 V₂` along `e₁.trans e₂` and `β₂.comp β₁`. -/
theorem isJetConjugationToPi_comp
    {E E₁ E₂ n : Type} [Field E] [CMType E] [WeilData E]
    [Field E₁] [CMType E₁] [WeilData E₁] [Field E₂] [CMType E₂] [WeilData E₂]
    [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
    {V : Space E n ε} {V₁ : Space E₁ n ε} {V₂ : Space E₂ n ε}
    {σ₁ σ₂ σ₁₂ : ℂ →+* ℂ} [RingHomCompTriple σ₁ σ₂ σ₁₂]
    {e₁ : InfinitePlace E ≃ InfinitePlace E₁} {e₂ : InfinitePlace E₁ ≃ InfinitePlace E₂}
    {s₀ : InfinitePlace E → ℂ} {t₁ : InfinitePlace E₁ → ℂ} {t₂ : InfinitePlace E₂ → ℂ}
    {β₁ : 𝔸f E →+ 𝔸f E₁} {β₂ : 𝔸f E₁ →+ 𝔸f E₂}
    {L₁ : 𝒮 V →ₛₗ[σ₁] 𝒮 V₁} {L₂ : 𝒮 V₁ →ₛₗ[σ₂] 𝒮 V₂}
    (hL₁ : V.IsJetConjugationToPi V₁ σ₁ e₁ s₀ t₁ β₁ L₁)
    (hL₂ : V₁.IsJetConjugationToPi V₂ σ₂ e₂ t₁ t₂ β₂ L₂)
    (h_semi : ∀ {x : n → 𝔸f E}, x ∈ stdLattice E n →
      σ₁₂ (stdLattice.semichar x) = stdLattice.semichar ((β₂.comp β₁) ∘ x)) :
    V.IsJetConjugationToPi V₂ σ₁₂ (e₁.trans e₂) s₀ t₂ (β₂.comp β₁)
      (L₂.comp L₁) := by
  have hcomp : σ₂.comp σ₁ = σ₁₂ := RingHomCompTriple.comp_eq
  refine ⟨⟨h_semi, fun {f} hf ↦ hL₂.scalesTranslations.map_mem (hL₁.scalesTranslations.map_mem hf),
    fun {f} hf x ↦ ?_⟩, fun f hf ↦ ?_⟩
  · change L₂ (L₁ (V.ϱ (finVec x) f)) = V₂.ϱ (finVec (β₂ ∘ (β₁ ∘ x))) (L₂ (L₁ f))
    rw [hL₁.scalesTranslations.map_rho hf x,
      hL₂.scalesTranslations.map_rho (hL₁.scalesTranslations.map_mem hf) (β₁ ∘ x)]
  · change (V.jetSeriesPi s₀ f).map σ₁₂ =
      (V₂.jetSeriesPi t₂ (L₂ (L₁ f))).rename (Prod.map (e₁.trans e₂).symm id)
    rw [← hcomp, ← MvPowerSeries.map_map, hL₁.isJetConjugate f hf]
    have h_map_ren :
        ((V₁.jetSeriesPi t₁ (L₁ f)).rename (Prod.map e₁.symm id)).map σ₂ =
          ((V₁.jetSeriesPi t₁ (L₁ f)).map σ₂).rename (Prod.map e₁.symm id) := by
      have h_inj : Function.Injective (Prod.map e₁.symm (id : n → n)) :=
        e₁.symm.injective.prodMap Function.injective_id
      have : Filter.TendstoCofinite (Prod.map e₁.symm (id : n → n)) :=
        ⟨h_inj.tendsto_cofinite⟩
      ext α
      rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_rename, MvPowerSeries.coeff_rename, map_sum]
      refine Finset.sum_congr rfl fun d _ ↦ (MvPowerSeries.coeff_map _ _ _).symm
    rw [h_map_ren, hL₂.isJetConjugate (L₁ f) (hL₁.scalesTranslations.map_mem hf),
      MvPowerSeries.rename_rename]
    congr 1

/-- **Rank-one vacuum-translate composition across three arbitrary CM fields `(E, W) → (E₁, W₁) → (E₂, W₂)`:**
Given rank-1 finite-part jet-conjugate vectors `(F₁, F₂)` for `(σ₁, e₁, β₁)` and `(σ₂, e₂, β₂)`,
builds the composite finite-part vector `F₁₂ ∈ (stdSpace E₂ Unit).finitePart` conjugating all
rank-1 vacuum translates for `(σ₁₂ = σ₂ ∘ σ₁, e₁.trans e₂, β₂.comp β₁)`. -/
theorem exists_rankOne_vacuum_comp
    {E E₁ E₂ : Type} [Field E] [CMType E] [WeilData E]
    [Field E₁] [CMType E₁] [WeilData E₁] [Field E₂] [CMType E₂] [WeilData E₂]
    {σ₁ σ₂ σ₁₂ : ℂ ≃+* ℂ} (hσ : σ₂ * σ₁ = σ₁₂)
    {e₁ : InfinitePlace E ≃ InfinitePlace E₁} {e₂ : InfinitePlace E₁ ≃ InfinitePlace E₂}
    {s₀ : InfinitePlace E → ℂ} (hs₀ : ∀ w, s₀ w ≠ 0)
    {t₁ : InfinitePlace E₁ → ℂ} (ht₁ : ∀ w, t₁ w ≠ 0)
    {t₂ : InfinitePlace E₂ → ℂ} (ht₂ : ∀ w, t₂ w ≠ 0)
    {β₁ : 𝔸f E →+ 𝔸f E₁} {β₂ : 𝔸f E₁ →+ 𝔸f E₂}
    (h_semi₁ : ∀ {x : Unit → 𝔸f E}, x ∈ stdLattice E Unit →
      σ₁ (stdLattice.semichar x) = stdLattice.semichar (β₁ ∘ x))
    (h_coc₁ : ∀ x y : Unit → 𝔸f E,
      σ₁ (stdLattice.selfDualAddChar E (stdLattice.half * star y ⬝ᵥ x)) =
        stdLattice.selfDualAddChar E₁ (stdLattice.half * star (β₁ ∘ y) ⬝ᵥ (β₁ ∘ x)))
    (h_semi₂ : ∀ {x : Unit → 𝔸f E₁}, x ∈ stdLattice E₁ Unit →
      σ₂ (stdLattice.semichar x) = stdLattice.semichar (β₂ ∘ x))
    (h_coc₂ : ∀ x y : Unit → 𝔸f E₁,
      σ₂ (stdLattice.selfDualAddChar E₁ (stdLattice.half * star y ⬝ᵥ x)) =
        stdLattice.selfDualAddChar E₂ (stdLattice.half * star (β₂ ∘ y) ⬝ᵥ (β₂ ∘ x)))
    (h_semi₁₂ : ∀ {x : Unit → 𝔸f E}, x ∈ stdLattice E Unit →
      σ₁₂ (stdLattice.semichar x) = stdLattice.semichar ((β₂.comp β₁) ∘ x))
    {F₁ : 𝒮 (stdSpace E₁ Unit)} (hF₁ : F₁ ∈ (stdSpace E₁ Unit).finitePart)
    (hJ₁ : ∀ x : Unit → 𝔸f E,
      Space.IsJetConjugateToPi (σ₁ : ℂ →+* ℂ) e₁ s₀ t₁
        ((stdSpace E Unit).ϱ (finVec x) (stdSpace E Unit).vacElem)
        ((stdSpace E₁ Unit).ϱ (finVec (β₁ ∘ x)) F₁))
    {F₂ : 𝒮 (stdSpace E₂ Unit)} (hF₂ : F₂ ∈ (stdSpace E₂ Unit).finitePart)
    (hJ₂ : ∀ x : Unit → 𝔸f E₁,
      Space.IsJetConjugateToPi (σ₂ : ℂ →+* ℂ) e₂ t₁ t₂
        ((stdSpace E₁ Unit).ϱ (finVec x) (stdSpace E₁ Unit).vacElem)
        ((stdSpace E₂ Unit).ϱ (finVec (β₂ ∘ x)) F₂)) :
    ∃ F₁₂ : 𝒮 (stdSpace E₂ Unit),
      F₁₂ ∈ (stdSpace E₂ Unit).finitePart ∧
      ∀ x : Unit → 𝔸f E,
        Space.IsJetConjugateToPi (σ₁₂ : ℂ →+* ℂ) (e₁.trans e₂) s₀ t₂
          ((stdSpace E Unit).ϱ (finVec x) (stdSpace E Unit).vacElem)
          ((stdSpace E₂ Unit).ϱ (finVec ((β₂.comp β₁) ∘ x)) F₁₂) := by
  have : RingHomCompTriple (σ₁ : ℂ →+* ℂ) (σ₂ : ℂ →+* ℂ) (σ₁₂ : ℂ →+* ℂ) :=
    ⟨RingHom.ext fun z ↦ by rw [← hσ]; rfl⟩
  obtain ⟨L₁, hL₁, -⟩ := ERH.ConjugateDatum.exists_isJetConjugationToPi_of_vacuum_translates
    (stdSpace E Unit) (stdSpace E₁ Unit) hs₀ ht₁ h_semi₁ h_coc₁ hF₁ hJ₁
  obtain ⟨L₂, hL₂, -⟩ := ERH.ConjugateDatum.exists_isJetConjugationToPi_of_vacuum_translates
    (stdSpace E₁ Unit) (stdSpace E₂ Unit) ht₁ ht₂ h_semi₂ h_coc₂ hF₂ hJ₂
  have hL := isJetConjugationToPi_comp (σ₁₂ := (σ₁₂ : ℂ →+* ℂ)) hL₁ hL₂ h_semi₁₂
  refine ⟨L₂ (L₁ (stdSpace E Unit).vacElem),
    hL.scalesTranslations.map_mem Space.vacElem_mem_finitePart, fun x ↦ ?_⟩
  have h_rho := hL.scalesTranslations.map_rho Space.vacElem_mem_finitePart x
  have h_jc := hL.isJetConjugate ((stdSpace E Unit).ϱ (finVec x) (stdSpace E Unit).vacElem)
    (Space.rho_finVec_mem_finitePart x Space.vacElem_mem_finitePart)
  rwa [h_rho] at h_jc

/-- **Principal-rescaling (`D.u = 1`) transport of a rank-1 vacuum-translate jet conjugation:**
given a `u = 1` `WeilDataChange W₁ W₂ r` (such as `WeilDataChange.ofPrincipalRescaling`), transports
any rank-1 conjugation `(t₂, F₂)` targeting `W₂` to `(fun w ↦ D.phase w * t₂ w, F₁)` targeting `W₁`,
preserving `β` and `‖t w‖` identically at every infinite place `w`. -/
theorem transport_rankOne_of_principalRescaling
    {E₀ E : Type} [Field E₀] [CMType E₀] [WeilData E₀] [Field E] [CMType E]
    {W₁ W₂ : WeilData E} {r : Eˣ} (D : WeilDataChange W₁ W₂ r) (hu : D.u = 1)
    {σ : ℂ ≃+* ℂ} {e : InfinitePlace E₀ ≃ InfinitePlace E}
    {s₀ : InfinitePlace E₀ → ℂ} {t₂ : InfinitePlace E → ℂ} {β : 𝔸f E₀ →+ 𝔸f E}
    {F₂ : @𝒮 E _ _ W₂ Unit _ _ 1 (stdSpace E Unit)}
    (hF₂ : F₂ ∈ @Space.finitePart E _ _ W₂ Unit _ _ 1 (stdSpace E Unit))
    (hJ₂ : ∀ x : Unit → 𝔸f E₀,
      @Space.IsJetConjugateToPi E₀ _ _ _ Unit _ _ 1 (stdSpace E₀ Unit)
        E _ _ W₂ (stdSpace E Unit) (σ : ℂ →+* ℂ) e s₀ t₂
        ((stdSpace E₀ Unit).ϱ (finVec x) (stdSpace E₀ Unit).vacElem)
        (@Space.ϱ E _ _ W₂ Unit _ _ 1 (stdSpace E Unit) (@finVec E _ _ W₂ Unit (β ∘ x)) F₂)) :
    ∃ F₁ : @𝒮 E _ _ W₁ Unit _ _ 1 (stdSpace E Unit),
      F₁ ∈ @Space.finitePart E _ _ W₁ Unit _ _ 1 (stdSpace E Unit) ∧
      ∀ x : Unit → 𝔸f E₀,
        @Space.IsJetConjugateToPi E₀ _ _ _ Unit _ _ 1 (stdSpace E₀ Unit)
          E _ _ W₁ (stdSpace E Unit) (σ : ℂ →+* ℂ) e s₀ (fun w ↦ D.phase w * t₂ w)
          ((stdSpace E₀ Unit).ϱ (finVec x) (stdSpace E₀ Unit).vacElem)
          (@Space.ϱ E _ _ W₁ Unit _ _ 1 (stdSpace E Unit) (@finVec E _ _ W₁ Unit (β ∘ x)) F₁) := by
  let V₁ : Space E Unit 1 := stdSpace E Unit
  let V₂ : Space E Unit 1 := stdSpace E Unit
  obtain ⟨c, -, hjet⟩ := D.exists_jetSeriesPi_eq V₁ V₂
  refine ⟨c • D.modelMap V₁ V₂ F₂,
    (@Space.finitePart E _ _ W₁ Unit _ _ 1 V₁).smul_mem c (D.map_mem_finitePart V₁ V₂ hF₂),
    fun x ↦ ?_⟩
  have hmap := D.map_finVec_of_u_eq_one V₁ V₂ hu (β ∘ x) F₂
  have h_rho :
      @Space.ϱ E _ _ W₁ Unit _ _ 1 V₁ (@finVec E _ _ W₁ Unit (β ∘ x)) (c • D.modelMap V₁ V₂ F₂) =
        c • D.modelMap V₁ V₂
          (@Space.ϱ E _ _ W₂ Unit _ _ 1 V₂ (@finVec E _ _ W₂ Unit (β ∘ x)) F₂) := by
    rw [map_smul, hmap]
  change ((stdSpace E₀ Unit).jetSeriesPi s₀
      ((stdSpace E₀ Unit).ϱ (finVec x) (stdSpace E₀ Unit).vacElem)).map (σ : ℂ →+* ℂ) =
    (@Space.jetSeriesPi E _ _ W₁ Unit _ _ 1 V₁ (fun w ↦ D.phase w * t₂ w)
      (@Space.ϱ E _ _ W₁ Unit _ _ 1 V₁ (@finVec E _ _ W₁ Unit (β ∘ x))
        (c • D.modelMap V₁ V₂ F₂))).rename (Prod.map e.symm id)
  rw [h_rho, map_smul, ← hjet t₂]
  exact hJ₂ x

/-- **Automatic `selfDualAddChar` compatibility from a bottom-field norm equation and stage-level
principal frame:** given `W₀, W₁ : WeilData` on `(E₀, E₁)` with the same underlying field `P.E s`,
if `b_step * star b_step = κ(σ) * π_step` in `𝔸f P.F`,
`W₁.j * (q * star q) = (ι π_step)⁻¹ * W₀.j`, and
`W₁.α = principalIdele q * b_step * W₀.α`, then
`σ (selfDualAddChar W₀ z) = selfDualAddChar W₁ z` for every `z : 𝔸f (P.E s)`. -/
lemma selfDualAddChar_eq_of_principalStageFrame
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ) (σ : ℂ ≃+* ℂ)
    {pe₀ pe₁ : PlaceEmbedding (P.E s)}
    (W₀ : WeilData (WithPlaceEmbedding (P.E s) pe₀))
    (W₁ : WeilData (WithPlaceEmbedding (P.E s) pe₁))
    {π_step : P.Fˣ} {b_step : (𝔸f P.F)ˣ} {q : (P.E s)ˣ}
    (hnorm : b_step.val * star b_step.val =
      finAdeleIncl ℚ P.F (ERH.IntrinsicWeil.cyclotomicUnit σ).val.val *
        algebraMap P.F (𝔸f P.F) π_step.val)
    (hj : (show P.E s from @WeilData.j (WithPlaceEmbedding (P.E s) pe₁) _ _ W₁) * (q.val * star q.val) =
      (algebraMap P.F (P.E s) π_step.val)⁻¹ *
        (show P.E s from @WeilData.j (WithPlaceEmbedding (P.E s) pe₀) _ _ W₀))
    (hα : (show (𝔸f (P.E s))ˣ from @WeilData.α (WithPlaceEmbedding (P.E s) pe₁) _ _ W₁) =
      principalIdele q * Units.map (finAdeleIncl P.F (P.E s)).toMonoidHom b_step *
        (show (𝔸f (P.E s))ˣ from @WeilData.α (WithPlaceEmbedding (P.E s) pe₀) _ _ W₀))
    (z : 𝔸f (P.E s)) :
    σ (@stdLattice.selfDualAddChar (WithPlaceEmbedding (P.E s) pe₀) _ _ W₀ z) =
      @stdLattice.selfDualAddChar (WithPlaceEmbedding (P.E s) pe₁) _ _ W₁ z := by
  let E₀ := WithPlaceEmbedding (P.E s) pe₀
  let E₁ := WithPlaceEmbedding (P.E s) pe₁
  let j₀ : P.E s := @WeilData.j E₀ _ _ W₀
  let j₁ : P.E s := @WeilData.j E₁ _ _ W₁
  let α₀ : (𝔸f (P.E s))ˣ := @WeilData.α E₀ _ _ W₀
  let α₁ : (𝔸f (P.E s))ˣ := @WeilData.α E₁ _ _ W₁
  set κ : 𝔸f (P.E s) := finAdeleIncl ℚ (P.E s) (ERH.IntrinsicWeil.cyclotomicUnit σ).val.val
  have hnorm_E :
      finAdeleIncl P.F (P.E s) b_step.val * star (finAdeleIncl P.F (P.E s) b_step.val) =
        κ * algebraMap (P.E s) (𝔸f (P.E s)) (algebraMap P.F (P.E s) π_step.val) := by
    have hcomp : finAdeleIncl P.F (P.E s)
        (finAdeleIncl ℚ P.F (ERH.IntrinsicWeil.cyclotomicUnit σ).val.val) = κ := by
      change adeleMap (algebraMap P.F (P.E s)) (adeleMap (algebraMap ℚ P.F) _) =
        adeleMap (algebraMap ℚ (P.E s)) _
      rw [adeleMap_adeleMap]
      congr 1
    have h1 := congrArg (finAdeleIncl P.F (P.E s)) hnorm
    rw [map_mul, map_mul, adeleMap_star, adeleMap_algebraMap, hcomp] at h1
    exact h1
  have hπ_ne : algebraMap P.F (P.E s) π_step.val ≠ 0 := (map_ne_zero _).2 π_step.ne_zero
  have hπ_inv : algebraMap (P.E s) (𝔸f (P.E s)) (algebraMap P.F (P.E s) π_step.val)⁻¹ *
      algebraMap (P.E s) (𝔸f (P.E s)) (algebraMap P.F (P.E s) π_step.val) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hπ_ne, map_one]
  have hα_val : α₁.val = algebraMap (P.E s) (𝔸f (P.E s)) q.val *
      finAdeleIncl P.F (P.E s) b_step.val * α₀.val := by
    have h1 : α₁.val =
        (principalIdele q * Units.map (finAdeleIncl P.F (P.E s)).toMonoidHom b_step * α₀).val :=
      congrArg Units.val hα
    simpa [principalIdele] using h1
  have h_coeff :
      algebraMap (P.E s) (𝔸f (P.E s)) j₁ * α₁.val * star α₁.val =
        κ * (algebraMap (P.E s) (𝔸f (P.E s)) j₀ * α₀.val * star α₀.val) := by
    rw [hα_val, star_mul', star_mul', star_algebraMap_finAdele]
    calc algebraMap (P.E s) (𝔸f (P.E s)) j₁ *
            (algebraMap (P.E s) (𝔸f (P.E s)) q.val * finAdeleIncl P.F (P.E s) b_step.val * α₀.val) *
            (algebraMap (P.E s) (𝔸f (P.E s)) (star q.val) *
              star (finAdeleIncl P.F (P.E s) b_step.val) * star α₀.val)
        = algebraMap (P.E s) (𝔸f (P.E s)) (j₁ * (q.val * star q.val)) *
            (finAdeleIncl P.F (P.E s) b_step.val * star (finAdeleIncl P.F (P.E s) b_step.val)) *
            (α₀.val * star α₀.val) := by
          simp only [map_mul]
          ring
      _ = (algebraMap (P.E s) (𝔸f (P.E s)) (algebraMap P.F (P.E s) π_step.val)⁻¹ *
            algebraMap (P.E s) (𝔸f (P.E s)) j₀) *
            (κ * algebraMap (P.E s) (𝔸f (P.E s)) (algebraMap P.F (P.E s) π_step.val)) *
            (α₀.val * star α₀.val) := by
          rw [hj, map_mul, hnorm_E]
      _ = (algebraMap (P.E s) (𝔸f (P.E s)) (algebraMap P.F (P.E s) π_step.val)⁻¹ *
            algebraMap (P.E s) (𝔸f (P.E s)) (algebraMap P.F (P.E s) π_step.val)) *
            κ * (algebraMap (P.E s) (𝔸f (P.E s)) j₀ * α₀.val * star α₀.val) := by ring
      _ = κ * (algebraMap (P.E s) (𝔸f (P.E s)) j₀ * α₀.val * star α₀.val) := by
          rw [hπ_inv, one_mul]
  change σ (ψf (P.E s) (algebraMap (P.E s) (𝔸f (P.E s)) j₀ * α₀.val * star α₀.val * z)) =
    (ψf (P.E s) (algebraMap (P.E s) (𝔸f (P.E s)) j₁ * α₁.val * star α₁.val * z) : ℂ)
  rw [ERH.IntrinsicWeil.map_ψf_eq_cyclotomicUnit σ (P.E s), h_coeff]
  congr 2
  ring

/-- **Automatic bottom-field positivity from a stage-level principal frame:**
for any `W_stage : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding)` with
`W_stage.j * (q * star q) = (ι π₀)⁻¹ * ι P.j₀`, the positivity condition
`∀ φF : P.F →+* ℂ, 0 < (φF P.rF).im → 0 < (σ (φF (π₀.val⁻¹ * P.j₀))).im` holds unconditionally
from `W_stage.im_pos`. -/
lemma im_pos_of_principalStageFrame
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ) (σ : ℂ ≃+* ℂ)
    (π₀ : P.Fˣ) (q : (P.E s)ˣ)
    (W_stage : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding))
    (hj_stage : (show P.E s from @WeilData.j (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding) _ _ W_stage) *
        (q.val * star q.val) =
      (algebraMap P.F (P.E s) π₀.val)⁻¹ * algebraMap P.F (P.E s) P.j₀) :
    ∀ φF : P.F →+* ℂ, 0 < (φF P.rF).im → 0 < (σ (φF (π₀.val⁻¹ * P.j₀))).im := by
  intro φF hφ
  let : Algebra P.F ℂ := φF.toAlgebra
  let ρ : P.E s →ₐ[P.F] ℂ := IsAlgClosed.lift
  have hrpos : 0 < (ρ (P.rE s)).im := by
    rw [Parameters.rE, ρ.commutes]
    exact hφ
  have hmark : Φ (InfinitePlace.mk ρ.toRingHom) = ρ.toRingHom :=
    (P.embOfPlace_eq_of_mk_eq s (φ := ρ.toRingHom) rfl hrpos).symm
  let w : InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding) :=
    placeEquivOfRingEquiv (P.E s) σ (InfinitePlace.mk ρ.toRingHom)
  let φ' : P.E s →+* ℂ := (CMType.conjBy σ).toPlaceEmbedding.Φ w
  have hcompat (x : P.F) : φ' (algebraMap P.F (P.E s) x) = σ (φF x) := by
    have h1 : φ' (algebraMap P.F (P.E s) x) =
        σ (Φ (InfinitePlace.mk ρ.toRingHom) (algebraMap P.F (P.E s) x)) :=
      (CMType.conjBy_Phi σ _ _).symm
    rw [h1, hmark]
    exact congrArg σ (ρ.commutes x)
  have h_eq : σ (φF (π₀.val⁻¹ * P.j₀)) =
      φ' (show P.E s from @WeilData.j (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding) _ _ W_stage) *
        ((Complex.normSq (φ' q.val) : ℝ) : ℂ) := by
    rw [← hcompat, map_mul, map_inv₀, ← hj_stage, map_mul, map_mul, map_star_complex,
      Complex.star_def, Complex.mul_conj]
  rw [h_eq, Complex.mul_im]
  have hjpos : 0 < (φ' (show P.E s from @WeilData.j (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding) _ _ W_stage)).im :=
    @WeilData.im_pos (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding) _ _ W_stage w
  have hqpos : 0 < Complex.normSq (φ' q.val) := Complex.normSq_pos.2 ((map_ne_zero φ').2 q.ne_zero)
  simpa only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add] using mul_pos hjpos hqpos

/-- **Principal-stage-frame discharge of `ERH.IntrinsicWeil.IsRawOneSidedCMThetaConjAt`:**
Given a bottom-field reciprocity pair `(π₀ : P.Fˣ, b₀ : (𝔸f P.F)ˣ)` for `σ : ℂ ≃+* ℂ`, a stage-`s`
principal correction `q : (P.E s)ˣ`, and ANY `W_stage : WeilData E'` with
`W_stage.j * (q * star q) = (ι π₀)⁻¹ * ι P.j₀`,
`W_stage.α = principalIdele q * b₀ * P.α s`, matching rank-1 `semichar`, and a rank-1 jet
conjugation `(t, F_stage)`, transports along the exact `D.u = 1` principal rescaling
`WeilDataChange.ofPrincipalRescaling` onto a bottom-field `W₁ : WeilData E'` satisfying
`ERH.IntrinsicWeil.IsRawOneSidedCMThetaConjAt` (preserving `‖t w‖` identically at every place `w`;
bottom-field positivity `him₀` is derived automatically from `W_stage.im_pos`). -/
theorem exists_rawOneSidedCMThetaConjAt_of_principalStageFrame
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ) (s₀ : P.Φ s → ℂ)
    (F : IntermediateField ℚ ℂ) [NumberField F] (μ_emb : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    (σ : ℂ ≃+* ℂ)
    (π₀ : P.Fˣ) (b₀ : (𝔸f P.F)ˣ) (q : (P.E s)ˣ)
    (W_stage : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding))
    (hnorm₀ : b₀.val * star b₀.val =
      finAdeleIncl ℚ P.F (ERH.IntrinsicWeil.cyclotomicUnit σ).val.val *
        algebraMap P.F (𝔸f P.F) π₀.val)
    (hj_stage : (show P.E s from @WeilData.j (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding) _ _ W_stage) *
        (q.val * star q.val) =
      (algebraMap P.F (P.E s) π₀.val)⁻¹ * algebraMap P.F (P.E s) P.j₀)
    (hα_stage : (show (𝔸f (P.E s))ˣ from @WeilData.α (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding) _ _ W_stage) =
      principalIdele q * Units.map (finAdeleIncl P.F (P.E s)).toMonoidHom b₀ * P.α s)
    (hsemi_stage : ∀ z : 𝔸f (P.E s), z ∈ Ô (P.E s) →
      σ (stdLattice.semichar (E := P.E s) (fun _ : Unit ↦ z)) =
        @stdLattice.semichar (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding)
          Unit _ _ W_stage _ (fun _ : Unit ↦ z))
    {t_stage : InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding) → ℂ}
    (ht_stage : ∀ w, t_stage w ≠ 0)
    (hμ_stage : ∀ u : P.Φ s,
      Real.log (‖t_stage (placeEquivOfRingEquiv (P.E s) σ u)‖ ^ 2) =
        μ_emb (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom u)
    (hJ_stage : @ERH.IntrinsicWeil.IsRankOneVacuumJetConj k _ _ _ P s s₀ σ
      (CMType.conjBy σ).toPlaceEmbedding.Φ (CMType.conjBy σ).toPlaceEmbedding.mk_Φ
      (placeEquivOfRingEquiv (P.E s) σ) W_stage t_stage) :
    ∃ (π₁ : P.Fˣ) (b₁ : (𝔸f P.F)ˣ)
      (W₁ : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding)),
      @ERH.IntrinsicWeil.IsRawOneSidedCMThetaConjAt k _ _ _ P s s₀ F _ μ_emb σ
        (CMType.conjBy σ).toPlaceEmbedding.Φ (CMType.conjBy σ).toPlaceEmbedding.mk_Φ
        (placeEquivOfRingEquiv (P.E s) σ) W₁ π₁ b₁ := by
  have him₀ := im_pos_of_principalStageFrame P s σ π₀ q W_stage hj_stage
  let Φ' : InfinitePlace (P.E s) → P.E s →+* ℂ := (CMType.conjBy σ).toPlaceEmbedding.Φ
  have hmk' : ∀ w, InfinitePlace.mk (Φ' w) = w := (CMType.conjBy σ).toPlaceEmbedding.mk_Φ
  let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
  let e : P.Φ s ≃ InfinitePlace E' := placeEquivOfRingEquiv (P.E s) σ
  obtain ⟨b, π_σ, W₁, hπ_eq, -, -, -, hW₁_j, hW₁_α, -, -, hsemi₁, -⟩ :=
    ERH.IntrinsicWeil.exists_explicit_stageUniform_actualClass_weilData_conjBy_of_baseField
      P s σ Φ' hmk' e (CMType.conjBy_Phi σ) hnorm₀ him₀
  have hπ_ne : (π_σ : P.F) ≠ 0 := by
    rw [hπ_eq]
    exact mul_ne_zero (mul_ne_zero π₀.ne_zero b.ne_zero) (star_ne_zero.2 b.ne_zero)
  let π₁ : P.Fˣ := Units.mk0 (π_σ : P.F) hπ_ne
  let b₁ : (𝔸f P.F)ˣ := principalIdele b * b₀
  have hnorm₁ : b₁.val * star b₁.val =
      finAdeleIncl ℚ P.F (ERH.IntrinsicWeil.cyclotomicUnit σ).val.val *
        algebraMap P.F (𝔸f P.F) π₁.val := by
    have hb_princ : (principalIdele b).val * star (principalIdele b).val =
        algebraMap P.F (𝔸f P.F) (b.val * star b.val) := by
      change algebraMap P.F (𝔸f P.F) b.val * star (algebraMap P.F (𝔸f P.F) b.val) = _
      rw [star_algebraMap_finAdele, ← map_mul]
    calc b₁.val * star b₁.val
        = ((principalIdele b).val * star (principalIdele b).val) * (b₀.val * star b₀.val) := by
          simp only [b₁, Units.val_mul, star_mul']
          ring
      _ = algebraMap P.F (𝔸f P.F) (b.val * star b.val) *
            (finAdeleIncl ℚ P.F (ERH.IntrinsicWeil.cyclotomicUnit σ).val.val *
              algebraMap P.F (𝔸f P.F) π₀.val) := by rw [hb_princ, hnorm₀]
      _ = finAdeleIncl ℚ P.F (ERH.IntrinsicWeil.cyclotomicUnit σ).val.val *
            algebraMap P.F (𝔸f P.F) (π₀.val * b.val * star b.val) := by
          simp only [map_mul]
          ring
      _ = finAdeleIncl ℚ P.F (ERH.IntrinsicWeil.cyclotomicUnit σ).val.val *
            algebraMap P.F (𝔸f P.F) π₁.val := by
          change _ = finAdeleIncl ℚ P.F (ERH.IntrinsicWeil.cyclotomicUnit σ).val.val *
            algebraMap P.F (𝔸f P.F) (π_σ : P.F)
          rw [hπ_eq]
  have him₁ (φF : P.F →+* ℂ) (hφ : 0 < (φF P.rF).im) :
      0 < (σ (φF (π₁.val⁻¹ * P.j₀))).im := by
    have h_mul : σ (φF (b.val * star b.val)) = ((‖σ (φF b.val)‖ ^ 2 : ℝ) : ℂ) := by
      have h_st : σ (φF (star b.val)) = star (σ (φF b.val)) := by
        simpa [RingHom.comp_apply] using map_star_complex ((σ : ℂ →+* ℂ).comp φF) b.val
      rw [map_mul, map_mul, h_st, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hbb_pos : 0 < ‖σ (φF b.val)‖ ^ 2 := by
      have hne : σ (φF b.val) ≠ 0 :=
        (map_ne_zero σ.toRingHom).2 ((map_ne_zero φF).2 b.ne_zero)
      exact sq_pos_of_pos (norm_pos_iff.2 hne)
    have h_eq : σ (φF (π₁.val⁻¹ * P.j₀)) =
        (((‖σ (φF b.val)‖ ^ 2)⁻¹ : ℝ) : ℂ) * σ (φF (π₀.val⁻¹ * P.j₀)) := by
      have hπ_inv : π₁.val⁻¹ * P.j₀ = (b.val * star b.val)⁻¹ * (π₀.val⁻¹ * P.j₀) := by
        have hπ' : π₁.val = π₀.val * (b.val * star b.val) := by
          change (π_σ : P.F) = _; rw [hπ_eq, mul_assoc]
        rw [hπ', mul_inv_rev, mul_assoc]
      rw [hπ_inv, map_mul, map_mul, map_inv₀, map_inv₀, h_mul, Complex.ofReal_inv]
    rw [h_eq, Complex.im_ofReal_mul]
    exact mul_pos (inv_pos.2 hbb_pos) (him₀ φF hφ)
  have hW₁_α_bot : @WeilData.α E' _ _ W₁ =
      Units.map (finAdeleIncl P.F (P.E s)).toMonoidHom b₁ * P.α s := by
    rw [hW₁_α]
    congr 1
    apply Units.ext
    change algebraMap (P.E s) (𝔸f (P.E s)) (algebraMap P.F (P.E s) b.val) *
        finAdeleIncl P.F (P.E s) b₀.val =
      finAdeleIncl P.F (P.E s) (algebraMap P.F (𝔸f P.F) b.val * b₀.val)
    rw [map_mul, adeleMap_algebraMap]
  -- Construct `D : WeilDataChange W₁ W_stage r` with `r = ι b * q⁻¹` and `D.u = 1`.
  let ι : P.F →+* P.E s := algebraMap P.F (P.E s)
  let r : E'ˣ := Units.map ι.toMonoidHom b * q⁻¹
  have hj_rel : @WeilData.j E' _ _ W₁ * (r : E') * star (r : E') = @WeilData.j E' _ _ W_stage := by
    have hπ_s : ι (π_σ : P.F) = ι π₀.val * (ι b.val * star (ι b.val)) := by
      rw [hπ_eq, map_mul, map_mul, ← map_star_CM, mul_assoc]
    have hq_ne : q.val ≠ 0 := q.ne_zero
    have hqs_ne : star q.val ≠ 0 := star_ne_zero.2 hq_ne
    have hb_ne : ι b.val ≠ 0 := (map_ne_zero ι).2 b.ne_zero
    have hbs_ne : star (ι b.val) ≠ 0 := star_ne_zero.2 hb_ne
    have hπ₀_ne : ι π₀.val ≠ 0 := (map_ne_zero ι).2 π₀.ne_zero
    have h_jstage_eq : (show P.E s from @WeilData.j E' _ _ W_stage) =
        (q.val * star q.val)⁻¹ * ((ι π₀.val)⁻¹ * ι P.j₀) := by
      apply mul_right_cancel₀ (mul_ne_zero hq_ne hqs_ne)
      dsimp only [ι]
      rw [hj_stage]
      field_simp [hq_ne, hqs_ne]
    let j₁ : P.E s := @WeilData.j E' _ _ W₁
    let j₂ : P.E s := @WeilData.j E' _ _ W_stage
    have hr_val : (r : E') = (ι b.val * q.val⁻¹ : P.E s) := by
      simp [r, Units.val_mul, Units.val_inv_eq_inv_val]; rfl
    have hj_E : j₁ * (ι b.val * q.val⁻¹) * star (ι b.val * q.val⁻¹) = j₂ := by
      change (show P.E s from @WeilData.j E' _ _ W₁) * (ι b.val * q.val⁻¹) *
          star (ι b.val * q.val⁻¹) = (show P.E s from @WeilData.j E' _ _ W_stage)
      rw [hW₁_j, hπ_s, h_jstage_eq, star_mul', star_inv₀]
      dsimp only [ι]
      field_simp [hπ₀_ne, hb_ne, hbs_ne, hq_ne, hqs_ne]
    rw [hr_val]
    exact hj_E
  have hα_rel : (@WeilData.α E' _ _ W₁).val =
      algebraMap E' (𝔸f E') (r : E') * (@WeilData.α E' _ _ W_stage).val := by
    let rE : (P.E s)ˣ := r
    have h1 : (show (𝔸f (P.E s))ˣ from @WeilData.α E' _ _ W₁) =
        principalIdele rE * (show (𝔸f (P.E s))ˣ from @WeilData.α E' _ _ W_stage) := by
      rw [hW₁_α, hα_stage]
      have h_mul : principalIdele rE * principalIdele q =
          principalIdele (Units.map ι.toMonoidHom b) := by
        rw [← map_mul]
        congr 1
        simp [rE, r]
      calc (principalIdele (Units.map ι.toMonoidHom b) *
              Units.map (finAdeleIncl P.F (P.E s)).toMonoidHom b₀) * P.α s
          = (principalIdele rE * principalIdele q) *
              Units.map (finAdeleIncl P.F (P.E s)).toMonoidHom b₀ * P.α s := by rw [h_mul]
        _ = principalIdele rE *
              (principalIdele q * Units.map (finAdeleIncl P.F (P.E s)).toMonoidHom b₀ * P.α s) := by
            simp only [mul_assoc]
    exact congrArg Units.val h1
  have hsemi_eq (z : 𝔸f E') (hz : z ∈ Ô E') :
      @stdLattice.semichar E' Unit _ _ W₁ _ (fun _ ↦ z) =
        @stdLattice.semichar E' Unit _ _ W_stage _ (fun _ ↦ z) :=
    (hsemi₁ (fun _ : Unit ↦ z) (fun _ ↦ hz)).symm.trans (hsemi_stage z hz)
  let D : WeilDataChange W₁ W_stage r :=
    WeilDataChange.ofPrincipalRescaling W₁ W_stage r hj_rel hα_rel hsemi_eq
  obtain ⟨F_stage, hF_stage, hJ_st⟩ := hJ_stage
  obtain ⟨F₁, hF₁, hJ₁⟩ := transport_rankOne_of_principalRescaling (β := AddMonoidHom.id (𝔸f (P.E s)))
    D rfl hF_stage hJ_st
  refine ⟨π₁, b₁, W₁, hnorm₁, him₁, hW₁_j, hW₁_α_bot,
    fun z hz ↦ hsemi₁ (fun _ : Unit ↦ z) (fun _ ↦ hz),
    fun w ↦ D.phase w * t_stage w,
    fun w ↦ mul_ne_zero (D.phase_ne_zero w) (ht_stage w),
    fun u ↦ ?_,
    F₁, hF₁, hJ₁⟩
  have htn : ‖D.phase (e u) * t_stage (e u)‖ = ‖t_stage (e u)‖ := by simp [D.norm_phase]
  rw [htn]
  exact hμ_stage u

end Composition

/-! ## §3. Stage-independent bottom-CM-type orbit on `P.E s` (`≤ 2 ^ [k : ℚ]` cosets) -/

section BottomCMTypeOrbit

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

open scoped Classical in
/-- The bottom CM type `σ ∘ P.vacuumBottomCMType` on `P.F = k(√-δ)` induced by `σ : ℂ ≃+* ℂ`. -/
def bottomCMTypeOfAut (P : Parameters k) (σ : ℂ ≃+* ℂ) : P.BottomCMType :=
  ⟨P.vacuumBottomCMType.1.image (fun φ : P.F →ₐ[ℚ] ℂ ↦ (σ.toRingHom.comp φ.toRingHom).toRatAlgHom),
    fun ψ ↦ by
      have hbij (τ : P.F →ₐ[ℚ] ℂ) :
          τ ∈ P.vacuumBottomCMType.1.image
              (fun φ : P.F →ₐ[ℚ] ℂ ↦ (σ.toRingHom.comp φ.toRingHom).toRatAlgHom) ↔
            (σ.symm.toRingHom.comp τ.toRingHom).toRatAlgHom ∈ P.vacuumBottomCMType.1 := by
        constructor
        · intro h
          obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.1 h
          have h_eq : (σ.symm.toRingHom.comp
              (σ.toRingHom.comp φ.toRingHom).toRatAlgHom.toRingHom).toRatAlgHom = φ :=
            AlgHom.ext fun x ↦ by simp
          rwa [h_eq]
        · intro h
          refine Finset.mem_image.2 ⟨(σ.symm.toRingHom.comp τ.toRingHom).toRatAlgHom, h,
            AlgHom.ext fun x ↦ by simp⟩
      have h_conj :
          (σ.symm.toRingHom.comp (P.conjEmb ψ).toRingHom).toRatAlgHom =
            P.conjEmb (σ.symm.toRingHom.comp ψ.toRingHom).toRatAlgHom := by
        refine AlgHom.ext fun x ↦ ?_
        change σ.symm (star (ψ x)) = star (σ.symm (ψ x))
        have h1 : star (ψ x) = ψ (star x) := (map_star_complex ψ.toRingHom x).symm
        have h2 : star (σ.symm (ψ x)) = σ.symm (ψ (star x)) :=
          (map_star_complex (σ.symm.toRingHom.comp ψ.toRingHom) x).symm
        rw [h1, h2]
      rw [hbij ψ, hbij (P.conjEmb ψ), h_conj]
      exact P.vacuumBottomCMType.2 _⟩

lemma bottomCMTypeOfAut_one (P : Parameters k) :
    bottomCMTypeOfAut P 1 = P.vacuumBottomCMType := by
  have h1 (a : P.F →ₐ[ℚ] ℂ) : ((1 : ℂ ≃+* ℂ).toRingHom.comp a.toRingHom).toRatAlgHom = a :=
    AlgHom.ext fun _ ↦ rfl
  apply Subtype.ext
  ext φ
  simp only [bottomCMTypeOfAut, Finset.mem_image]
  exact ⟨fun ⟨ψ, hψ, h⟩ ↦ by rw [h1 ψ] at h; exact h ▸ hψ, fun h ↦ ⟨φ, h, h1 φ⟩⟩

lemma mem_bottomCMTypeOfAut_iff (P : Parameters k) (σ : ℂ ≃+* ℂ) (φ : P.F →ₐ[ℚ] ℂ) :
    φ ∈ (bottomCMTypeOfAut P σ).1 ↔
      (σ.symm.toRingHom.comp φ.toRingHom).toRatAlgHom ∈ P.vacuumBottomCMType.1 := by
  simp only [bottomCMTypeOfAut, Finset.mem_image]
  constructor
  · rintro ⟨ψ, hψ, rfl⟩
    have h_eq : (σ.symm.toRingHom.comp
        (σ.toRingHom.comp ψ.toRingHom).toRatAlgHom.toRingHom).toRatAlgHom = ψ :=
      AlgHom.ext fun x ↦ by simp
    rwa [h_eq]
  · intro h
    exact ⟨(σ.symm.toRingHom.comp φ.toRingHom).toRatAlgHom, h, AlgHom.ext fun x ↦ by simp⟩

/-- Membership of `φ : P.E s →ₐ[ℚ] ℂ` in the conjugate stage CM type `CMType.conjBy σ` is
determined purely by its restriction to the bottom CM host `P.F = k(√-δ)`. -/
lemma mem_conjBy_iff_restrict_mem_bottomCMTypeOfAut (P : Parameters k) (s : ℕ)
    (σ : ℂ ≃+* ℂ) (φ : P.E s →ₐ[ℚ] ℂ) :
    (∃ w : P.Φ s, φ.toRingHom = @PlaceEmbedding.Φ (P.E s) _ (CMType.conjBy σ).toPlaceEmbedding w) ↔
      φ.comp (IsScalarTower.toAlgHom ℚ P.F (P.E s)) ∈ (bottomCMTypeOfAut P σ).1 := by
  rw [mem_bottomCMTypeOfAut_iff]
  have h_comp :
      (σ.symm.toRingHom.comp (φ.comp (IsScalarTower.toAlgHom ℚ P.F (P.E s))).toRingHom).toRatAlgHom =
        (σ.symm.toRingHom.comp φ.toRingHom).toRatAlgHom.comp (IsScalarTower.toAlgHom ℚ P.F (P.E s)) :=
    AlgHom.ext fun _ ↦ rfl
  rw [h_comp, P.mem_vacuumBottomCMType_iff s]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨(placeEquivOfRingEquiv (P.E s) σ).symm w, RingHom.ext fun x ↦ ?_⟩
    change σ.symm (φ.toRingHom x) = Φ ((placeEquivOfRingEquiv (P.E s) σ).symm w) x
    rw [hw]
    change σ.symm (σ (Φ ((placeEquivOfRingEquiv (P.E s) σ).symm w) x)) = _
    rw [σ.symm_apply_apply]
  · rintro ⟨v, hv⟩
    refine ⟨placeEquivOfRingEquiv (P.E s) σ v, RingHom.ext fun x ↦ ?_⟩
    rw [← CMType.conjBy_Phi σ v x]
    have hx := RingHom.congr_fun hv x
    change σ.symm (φ.toRingHom x) = Φ v x at hx
    rw [← hx, σ.apply_symm_apply]

/-- **Stage-independence of conjugate CM types:**
two automorphisms `σ₁, σ₂ : ℂ ≃+* ℂ` induce the EXACT SAME conjugate `PlaceEmbedding` on `P.E s`
if and only if they induce the EXACT SAME bottom CM type on `P.F = k(√-δ)` (independent of `s`!). -/
theorem conjBy_toPlaceEmbedding_eq_iff_bottomCMTypeOfAut_eq (P : Parameters k) (s : ℕ)
    (σ₁ σ₂ : ℂ ≃+* ℂ) :
    (CMType.conjBy (E := P.E s) σ₁).toPlaceEmbedding =
        (CMType.conjBy (E := P.E s) σ₂).toPlaceEmbedding ↔
      bottomCMTypeOfAut P σ₁ = bottomCMTypeOfAut P σ₂ := by
  constructor
  · intro h
    apply Subtype.ext
    ext φF
    let : Algebra P.F ℂ := φF.toRingHom.toAlgebra
    let φE_F : P.E s →ₐ[P.F] ℂ := IsAlgClosed.lift
    let φE : P.E s →ₐ[ℚ] ℂ := φE_F.toRingHom.toRatAlgHom
    have hres : φE.comp (IsScalarTower.toAlgHom ℚ P.F (P.E s)) = φF :=
      AlgHom.ext fun x ↦ φE_F.commutes x
    rw [← hres, ← mem_conjBy_iff_restrict_mem_bottomCMTypeOfAut P s σ₁ φE,
      ← mem_conjBy_iff_restrict_mem_bottomCMTypeOfAut P s σ₂ φE, h]
  · intro h
    have hΦ :
        (CMType.conjBy (E := P.E s) σ₁).toPlaceEmbedding.Φ =
          (CMType.conjBy (E := P.E s) σ₂).toPlaceEmbedding.Φ := by
      funext w
      let φ₁ : P.E s →ₐ[ℚ] ℂ :=
        ((CMType.conjBy (E := P.E s) σ₁).toPlaceEmbedding.Φ w).toRatAlgHom
      have hmem₁ : φ₁.comp (IsScalarTower.toAlgHom ℚ P.F (P.E s)) ∈ (bottomCMTypeOfAut P σ₁).1 :=
        (mem_conjBy_iff_restrict_mem_bottomCMTypeOfAut P s σ₁ φ₁).1 ⟨w, rfl⟩
      rw [h] at hmem₁
      obtain ⟨w₂, hw₂⟩ := (mem_conjBy_iff_restrict_mem_bottomCMTypeOfAut P s σ₂ φ₁).2 hmem₁
      have hw_eq : w₂ = w := by
        have hmk₁ : InfinitePlace.mk φ₁.toRingHom = w :=
          (CMType.conjBy (E := P.E s) σ₁).toPlaceEmbedding.mk_Φ w
        have hmk₂ : InfinitePlace.mk φ₁.toRingHom = w₂ := by
          rw [hw₂]
          exact (CMType.conjBy (E := P.E s) σ₂).toPlaceEmbedding.mk_Φ w₂
        exact hmk₂.symm.trans hmk₁
      subst hw_eq
      exact hw₂
    rcases h1 : (CMType.conjBy (E := P.E s) σ₁).toPlaceEmbedding with ⟨Φ₁, mk₁⟩
    rcases h2 : (CMType.conjBy (E := P.E s) σ₂).toPlaceEmbedding with ⟨Φ₂, mk₂⟩
    rw [h1, h2] at hΦ
    dsimp only at hΦ
    subst hΦ
    rfl

open scoped Classical in
/-- Exact cardinality of `P.BottomCMType`: `|P.BottomCMType| = 2 ^ [k : ℚ]`. -/
theorem card_bottomCMType (P : Parameters k) :
    Fintype.card P.BottomCMType = 2 ^ Module.finrank ℚ k := by
  let toSign (Φ : P.BottomCMType) (ψ : InfinitePlace k) : Bool :=
    decide ((P.existsUnique_mem_bottomCMType_of_embRow Φ ψ).choose =
      (P.existsUnique_mem_bottomCMType_of_embRow P.vacuumBottomCMType ψ).choose)
  have h_inj : Function.Injective toSign := by
    intro Φ₁ Φ₂ hEq
    apply Subtype.ext
    ext φ
    let ψ := P.embRow φ
    have hψ := congrFun hEq ψ
    dsimp only [toSign] at hψ
    set u₀ := (P.existsUnique_mem_bottomCMType_of_embRow P.vacuumBottomCMType ψ).choose
    set u₁ := (P.existsUnique_mem_bottomCMType_of_embRow Φ₁ ψ).choose
    set u₂ := (P.existsUnique_mem_bottomCMType_of_embRow Φ₂ ψ).choose
    have hu₀ := (P.existsUnique_mem_bottomCMType_of_embRow P.vacuumBottomCMType ψ).choose_spec.1
    have hu₁ := (P.existsUnique_mem_bottomCMType_of_embRow Φ₁ ψ).choose_spec.1
    have hu₂ := (P.existsUnique_mem_bottomCMType_of_embRow Φ₂ ψ).choose_spec.1
    have hu₁₂ : u₁ = u₂ := by
      by_cases h1 : u₁ = u₀
      · have h2 : u₂ = u₀ := by simpa [h1] using hψ.symm
        exact h1.trans h2.symm
      · have h2 : u₂ ≠ u₀ := by simpa [h1] using hψ.symm
        have h1c : u₁ = P.conjEmb u₀ :=
          (P.eq_or_eq_conjEmb_of_embRow_eq (hu₁.2.trans hu₀.2.symm)).resolve_left h1
        have h2c : u₂ = P.conjEmb u₀ :=
          (P.eq_or_eq_conjEmb_of_embRow_eq (hu₂.2.trans hu₀.2.symm)).resolve_left h2
        exact h1c.trans h2c.symm
    constructor
    · intro hφ
      have hφ_eq : φ = u₁ :=
        (P.existsUnique_mem_bottomCMType_of_embRow Φ₁ ψ).choose_spec.2 φ ⟨hφ, rfl⟩
      rw [hφ_eq, hu₁₂]
      exact hu₂.1
    · intro hφ
      have hφ_eq : φ = u₂ :=
        (P.existsUnique_mem_bottomCMType_of_embRow Φ₂ ψ).choose_spec.2 φ ⟨hφ, rfl⟩
      rw [hφ_eq, ← hu₁₂]
      exact hu₁.1
  have h_surj : Function.Surjective toSign := by
    intro b
    let ε : InfinitePlace k → ℤˣ := fun ψ ↦ if b ψ then 1 else -1
    let Φ := P.galActCMType (P.signFlipAut ε) P.vacuumBottomCMType
    refine ⟨Φ, funext fun ψ ↦ ?_⟩
    set u₀ := (P.existsUnique_mem_bottomCMType_of_embRow P.vacuumBottomCMType ψ).choose with hu₀_def
    have hu₀ := (P.existsUnique_mem_bottomCMType_of_embRow P.vacuumBottomCMType ψ).choose_spec.1
    have hu_img : P.galActEmb (P.signFlipAut ε) u₀ ∈ Φ.1 := Finset.mem_image_of_mem _ hu₀.1
    have hu_row : P.embRow (P.galActEmb (P.signFlipAut ε) u₀) = ψ := by
      rw [P.galActEmb_signFlipAut, hu₀.2]
      split_ifs
      · exact hu₀.2
      · rw [P.embRow_conjEmb, hu₀.2]
    have hchoose : (P.existsUnique_mem_bottomCMType_of_embRow Φ ψ).choose =
        P.galActEmb (P.signFlipAut ε) u₀ :=
      ((P.existsUnique_mem_bottomCMType_of_embRow Φ ψ).choose_spec.2 _ ⟨hu_img, hu_row⟩).symm
    dsimp only [toSign]
    rw [hchoose, P.galActEmb_signFlipAut, hu₀.2, ← hu₀_def]
    cases hb : b ψ
    · have hε : ε ψ ≠ 1 := by simp [ε, hb]
      have hne : P.conjEmb u₀ ≠ u₀ := fun h ↦
        (P.vacuumBottomCMType.2 u₀).1 (hu₀_def.symm ▸ hu₀.1) (by rw [h]; exact hu₀_def.symm ▸ hu₀.1)
      simp [hε, hne]
    · have hε : ε ψ = 1 := by simp [ε, hb]
      simp [hε]
  have h_card_inf : Fintype.card (InfinitePlace k) = Module.finrank ℚ k := by
    have h_tot := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank k
    have h_c0 : NumberField.InfinitePlace.nrComplexPlaces k = 0 := by
      unfold NumberField.InfinitePlace.nrComplexPlaces
      rw [Fintype.card_eq_zero_iff]
      exact ⟨fun w ↦ (NumberField.InfinitePlace.not_isReal_iff_isComplex.2 w.2)
        (NumberField.IsTotallyReal.isReal w.1)⟩
    have h_r : NumberField.InfinitePlace.nrRealPlaces k = Fintype.card (InfinitePlace k) := by
      unfold NumberField.InfinitePlace.nrRealPlaces
      exact Fintype.card_congr
        { toFun := Subtype.val
          invFun := fun w ↦ ⟨w, NumberField.IsTotallyReal.isReal w⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    omega
  rw [Fintype.card_congr (Equiv.ofBijective toSign ⟨h_inj, h_surj⟩), Fintype.card_fun,
    Fintype.card_bool, h_card_inf]

open scoped Classical in
/-- Every bottom CM type `Φ : P.BottomCMType` is realized by some `σ : ℂ ≃+* ℂ`
(extending `P.exists_gal_map_bottomCMType P.vacuumBottomCMType Φ`). -/
theorem exists_aut_bottomCMTypeOfAut_eq (P : Parameters k) (Φ : P.BottomCMType) :
    ∃ σ : ℂ ≃+* ℂ, bottomCMTypeOfAut P σ = Φ := by
  obtain ⟨γ, hγ⟩ := P.exists_gal_map_bottomCMType P.vacuumBottomCMType Φ
  let L := New.galoisClosureC P.F
  have h_incl_inj : Function.Injective L.val.toRingHom := L.val.injective
  have h_γ_inj : Function.Injective (L.val.comp γ.toAlgHom).toRingHom :=
    L.val.injective.comp γ.injective
  obtain ⟨σ, hσ_ext⟩ := New.exists_ringEquiv_extend rfl L.val.toRingHom
    (L.val.comp γ.toAlgHom).toRingHom h_incl_inj h_γ_inj
  have hσ_gal (φ : P.F →ₐ[ℚ] ℂ) (x : P.F) : σ (φ x) = P.galActEmb γ φ x :=
    hσ_ext (New.toGaloisClosureC P.F φ.toRingHom x)
  refine ⟨σ, ?_⟩
  rw [← hγ]
  apply Subtype.ext
  ext φ
  simp only [bottomCMTypeOfAut, Parameters.galActCMType, Finset.mem_image]
  constructor
  · rintro ⟨ψ, hψ, rfl⟩
    exact ⟨ψ, hψ, AlgHom.ext fun x ↦ (hσ_gal ψ x).symm⟩
  · rintro ⟨ψ, hψ, rfl⟩
    exact ⟨ψ, hψ, AlgHom.ext fun x ↦ hσ_gal ψ x⟩

open scoped Classical in
/-- The `Aut(ℂ)`-orbit of conjugate `PlaceEmbedding`s on `P.E s` has cardinality at most
`2 ^ [k : ℚ]` (independent of stage `s`), because it factors injectively through `P.BottomCMType`. -/
theorem card_conjBy_orbit_le_two_pow (P : Parameters k) (s : ℕ) :
    let S : Set (PlaceEmbedding (P.E s)) :=
      Set.range fun σ : ℂ ≃+* ℂ ↦ (CMType.conjBy (E := P.E s) σ).toPlaceEmbedding
    Finite S ∧ Nat.card S ≤ 2 ^ Module.finrank ℚ k := by
  intro S
  let f : P.BottomCMType → PlaceEmbedding (P.E s) :=
    fun Φ ↦ (CMType.conjBy (E := P.E s) (exists_aut_bottomCMTypeOfAut_eq P Φ).choose).toPlaceEmbedding
  have hsub : S ⊆ Set.range f := by
    rintro _ ⟨σ, rfl⟩
    refine ⟨bottomCMTypeOfAut P σ, ?_⟩
    dsimp only [f]
    exact (conjBy_toPlaceEmbedding_eq_iff_bottomCMTypeOfAut_eq P s _ σ).2
      (exists_aut_bottomCMTypeOfAut_eq P (bottomCMTypeOfAut P σ)).choose_spec
  have hfin_range : (Set.range f).Finite := Set.finite_range f
  have hfin_S : S.Finite := hfin_range.subset hsub
  refine ⟨hfin_S.to_subtype, ?_⟩
  calc Nat.card S
      ≤ Nat.card (Set.range f) := Nat.card_mono hfin_range hsub
    _ ≤ Nat.card P.BottomCMType :=
        Nat.card_le_card_of_surjective (Set.rangeFactorization f) Set.rangeFactorization_surjective
    _ = Fintype.card P.BottomCMType := Nat.card_eq_fintype_card
    _ = 2 ^ Module.finrank ℚ k := card_bottomCMType P

open scoped Classical in
/-- **For `k = ℚ`, `P.BottomCMType` has cardinality `2` (`{P.vacuumBottomCMType, bottomCMTypeOfAut P starRingAut}`),
so BOTH coset transitions (`1` and `starRingAut`) are discharged unconditionally!** -/
theorem eq_vacuum_or_star_of_rat (P : Parameters ℚ) (Φ : P.BottomCMType) :
    Φ = P.vacuumBottomCMType ∨ Φ = bottomCMTypeOfAut P starRingAut := by
  have hne : P.vacuumBottomCMType ≠ bottomCMTypeOfAut P starRingAut := by
    intro heq
    obtain ⟨ψ, hψ⟩ : ∃ ψ : P.F →ₐ[ℚ] ℂ, ψ ∈ P.vacuumBottomCMType.1 := by
      have hcard : P.vacuumBottomCMType.1.card = 1 := by
        rw [P.card_bottomCMType_val, Module.finrank_self]
      exact Finset.card_pos.1 (by omega)
    have hstar_mem : P.conjEmb ψ ∈ (bottomCMTypeOfAut P starRingAut).1 := by
      rw [mem_bottomCMTypeOfAut_iff]
      have h_id : (starRingAut.symm.toRingHom.comp (P.conjEmb ψ).toRingHom).toRatAlgHom = ψ :=
        AlgHom.ext fun x ↦ by
          change star (star (ψ x)) = ψ x
          exact star_star _
      rwa [h_id]
    rw [← heq] at hstar_mem
    exact (P.vacuumBottomCMType.2 ψ).1 hψ hstar_mem
  have hcard : Fintype.card P.BottomCMType = 2 := by
    rw [card_bottomCMType P, Module.finrank_self, pow_one]
  have huniv : ({P.vacuumBottomCMType, bottomCMTypeOfAut P starRingAut} : Finset P.BottomCMType) =
      Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_pair hne, hcard]
  have hmem : Φ ∈ ({P.vacuumBottomCMType, bottomCMTypeOfAut P starRingAut} : Finset P.BottomCMType) := by
    rw [huniv]; exact Finset.mem_univ Φ
  simpa using hmem

end BottomCMTypeOrbit

/-! ## §4. Bottom-field descent of T10's reflex finite norm on EVERY conjugate CM type -/

section ConjugateReflexTate

open scoped Classical

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

private lemma mem_marks_conjBy_iff_restrict_mem_bottomCMTypeOfAut
    (P : Parameters k) (s : ℕ) (σ₀ : ℂ ≃+* ℂ)
    (j : WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding →ₐ[ℚ]
      galoisClosureC (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding)) :
    j ∈ CMType.marks (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding) ↔
      (((galoisClosureC (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding)).val.toRingHom.comp
        j.toRingHom).comp
          (algebraMap P.F (P.E s) : P.F →+* WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding)).toRatAlgHom ∈
        (bottomCMTypeOfAut P σ₀).1 := by
  let E₀ := WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding
  let φE : P.E s →ₐ[ℚ] ℂ := ((galoisClosureC E₀).val.toRingHom.comp j.toRingHom).toRatAlgHom
  have h1 := mem_conjBy_iff_restrict_mem_bottomCMTypeOfAut P s σ₀ φE
  have hres : φE.comp (IsScalarTower.toAlgHom ℚ P.F (P.E s)) =
      (((galoisClosureC E₀).val.toRingHom.comp j.toRingHom).comp
        (algebraMap P.F (P.E s) : P.F →+* E₀)).toRatAlgHom :=
    AlgHom.ext fun _ ↦ rfl
  rw [← hres, ← h1]
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨w, RingHom.ext fun _ ↦ rfl⟩
  · rintro ⟨w, hw⟩
    refine ⟨w, AlgHom.ext fun x ↦ Subtype.ext ?_⟩
    change @PlaceEmbedding.Φ (P.E s) _ (CMType.conjBy σ₀).toPlaceEmbedding w x = φE x
    exact (RingHom.congr_fun hw x).symm

/-- **Bottom-field descent of T10's reflex finite norm on EVERY conjugate CM type `E₀`:**
generalizing `InducedReflexBottom` from `P.E s` to every
`E₀ := WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding`, the finite reflex norm
`CMType.reflexFiniteNorm E₀ j` lands inside `finAdeleIncl P.F (P.E s)` because the CM type of `E₀`
is induced from `bottomCMTypeOfAut P σ₀` on `P.F`. -/
theorem exists_bottom_finAdeleIncl_eq_reflexFiniteNorm_conjBy
    (P : Parameters k) (s : ℕ) (σ₀ : ℂ ≃+* ℂ)
    (j : WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding →ₐ[ℚ]
      galoisClosureC (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding))
    (x : 𝔸f (CMType.reflexField (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding))) :
    let E₀ := WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding
    ∃ b : 𝔸f P.F, finAdeleIncl P.F (P.E s) b = CMType.reflexFiniteNorm E₀ j x := by
  let E₀ := WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding
  let L := galoisClosureC E₀
  let R := CMType.reflexField E₀
  let ιF : P.F →+* L := j.toRingHom.comp (algebraMap P.F (P.E s))
  let : Algebra P.F L := ιF.toAlgebra
  have : IsGalois P.F L := IsGalois.tower_top_of_isGalois ℚ P.F L
  have h_stable (g : Gal(L / ℚ)) (hg : ∀ y : P.F, g (j (algebraMap P.F (P.E s) y)) = j (algebraMap P.F (P.E s) y))
      (a : R →ₐ[ℚ] L) (ha : a ∈ CMType.inverseMarks E₀ j) :
      g.toAlgHom.comp a ∈ CMType.inverseMarks E₀ j := by
    obtain ⟨t, ht, rfl⟩ := (CMType.mem_inverseMarks E₀ j).1 ha
    refine (CMType.mem_inverseMarks E₀ j).2 ⟨t * g⁻¹, ?_, AlgHom.ext fun _ ↦ rfl⟩
    rw [mem_marks_conjBy_iff_restrict_mem_bottomCMTypeOfAut P s σ₀] at ht ⊢
    have h_eq :
        (((L.val.toRingHom.comp ((t * g⁻¹).toAlgHom.comp j).toRingHom).comp (algebraMap P.F (P.E s))).toRatAlgHom) =
          (((L.val.toRingHom.comp (t.toAlgHom.comp j).toRingHom).comp (algebraMap P.F (P.E s))).toRatAlgHom) := by
      refine AlgHom.ext fun y ↦ ?_
      change (t (g.symm (j (algebraMap P.F (P.E s) y))) : ℂ) = (t (j (algebraMap P.F (P.E s) y)) : ℂ)
      rw [g.symm_apply_eq.2 (hg y).symm]
    rwa [h_eq]
  have h_prod_fixed (g : Gal(L / ℚ))
      (hg : ∀ y : P.F, g (j (algebraMap P.F (P.E s) y)) = j (algebraMap P.F (P.E s) y)) :
      adeleMap g.toRingHom (CMType.reflexFiniteProduct E₀ j x) = CMType.reflexFiniteProduct E₀ j x := by
    let e : (R →ₐ[ℚ] L) ≃ (R →ₐ[ℚ] L) :=
      { toFun := fun a ↦ g.toAlgHom.comp a
        invFun := fun a ↦ g.symm.toAlgHom.comp a
        left_inv := fun _ ↦ AlgHom.ext fun _ ↦ g.symm_apply_apply _
        right_inv := fun _ ↦ AlgHom.ext fun _ ↦ g.apply_symm_apply _ }
    have hg_symm (y : P.F) : g.symm (j (algebraMap P.F (P.E s) y)) = j (algebraMap P.F (P.E s) y) :=
      g.symm_apply_eq.2 (hg y).symm
    simp only [CMType.reflexFiniteProduct, MonoidHom.finsetProd_apply, RingHom.toMonoidHom_eq_coe,
      map_prod]
    exact Finset.prod_equiv e
      (fun a ↦ ⟨h_stable g hg a, fun h ↦ e.left_inv a ▸ h_stable g.symm hg_symm (e a) h⟩)
      (fun a _ ↦ adeleMap_adeleMap g.toRingHom a.toRingHom x)
  have hmem : CMType.reflexFiniteProduct E₀ j x ∈ (finAdeleIncl P.F L).range := by
    apply (mem_range_finAdeleIncl_iff (K := P.F) («L» := L)).2
    intro g
    exact h_prod_fixed (g.restrictScalars ℚ) (fun y ↦ g.commutes y)
  obtain ⟨b, hb⟩ := hmem
  refine ⟨b, adeleMap_injective j.toRingHom ?_⟩
  rw [CMType.apply_reflexFiniteNorm]
  exact (adeleMap_adeleMap j.toRingHom (algebraMap P.F (P.E s)) b).trans hb

/-- The finite reflex norm of `E₀ := WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding`
descended as a multiplicative homomorphism `𝔸f (CMType.reflexField E₀) →* 𝔸f P.F`. -/
def bottomReflexFiniteNormConjBy (P : Parameters k) (s : ℕ) (σ₀ : ℂ ≃+* ℂ)
    (j : WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding →ₐ[ℚ]
      galoisClosureC (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding)) :
    𝔸f (CMType.reflexField (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding)) →*
      𝔸f P.F where
  toFun x := (exists_bottom_finAdeleIncl_eq_reflexFiniteNorm_conjBy P s σ₀ j x).choose
  map_one' := adeleMap_injective (algebraMap P.F (P.E s)) <| by
    change finAdeleIncl P.F (P.E s) _ = finAdeleIncl P.F (P.E s) 1
    rw [(exists_bottom_finAdeleIncl_eq_reflexFiniteNorm_conjBy P s σ₀ j 1).choose_spec,
      map_one, map_one]
    rfl
  map_mul' x y := adeleMap_injective (algebraMap P.F (P.E s)) <| by
    change finAdeleIncl P.F (P.E s) _ = finAdeleIncl P.F (P.E s) (_ * _)
    rw [(exists_bottom_finAdeleIncl_eq_reflexFiniteNorm_conjBy P s σ₀ j (x * y)).choose_spec,
      map_mul, map_mul,
      (exists_bottom_finAdeleIncl_eq_reflexFiniteNorm_conjBy P s σ₀ j x).choose_spec,
      (exists_bottom_finAdeleIncl_eq_reflexFiniteNorm_conjBy P s σ₀ j y).choose_spec]
    rfl

theorem map_bottomReflexFiniteNormConjBy (P : Parameters k) (s : ℕ) (σ₀ : ℂ ≃+* ℂ)
    (j : WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding →ₐ[ℚ]
      galoisClosureC (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding))
    (a : (𝔸f (CMType.reflexField
      (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding)))ˣ) :
    let E₀ := WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding
    (a.map (bottomReflexFiniteNormConjBy P s σ₀ j)).map (finAdeleIncl P.F (P.E s)).toMonoidHom =
      (show (𝔸f (P.E s))ˣ from a.map (CMType.reflexFiniteNorm E₀ j)) :=
  Units.ext (exists_bottom_finAdeleIncl_eq_reflexFiniteNorm_conjBy P s σ₀ j a.val).choose_spec

/-- **Unconditional T10 reflex-norm `WeilData` constructor on EVERY conjugate CM type `E₀` and
EVERY base `W₀ : WeilData E₀`:**
Given `σ₀ : ℂ ≃+* ℂ`, `E₀ := WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding`,
`[Algebra E₀ Ω]`, `W₀ : WeilData E₀`, `b_emb : E₀ →ₐ[ℚ] galoisClosureC E₀`, any `τ : ℂ ≃+* ℂ`
fixing `CMType.reflexField E₀` pointwise (`hτ`), and any Artin preimage `a` over
`CMType.reflexField E₀` of `CMType.tateRestrictReflex E₀ τ hτ`, unconditionally constructs:
- the bottom-field reflex norm `b_τ := a.map (bottomReflexFiniteNormConjBy P s σ₀ b_emb) : (𝔸f P.F)ˣ`,
- a strictly positive rational `q_τ : ℚˣ` (`0 < q_τ.val`) with
  `b_τ * star b_τ = κ(τ) * (q_τ : 𝔸f P.F)`,
- a stage principal correction `c_τ : E₀ˣ` and `m_τ : ℕ` (`m_τ % 4 = 1`) with
  `q_τ * (c_τ * star c_τ) = m_τ`, and
- the canonical reflex-Tate `W_tate : WeilData E₀` with `W_tate.j = m_τ⁻¹ * W₀.j`,
  `W_tate.j * (c_τ * star c_τ) = q_τ⁻¹ * W₀.j`,
  `W_tate.α = principalIdele c_τ * b_τ * W₀.α`, exact Tate half-transfer Artin symbol,
  `selfDualAddChar` compatibility, and ALL-rank `stdLattice.semichar` compatibility! -/
theorem exists_reflex_tate_weilData_on_conjBy
    (P : Parameters k) (s : ℕ) (σ₀ : ℂ ≃+* ℂ)
    [Algebra (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding) Ω]
    (W₀ : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding))
    (b_emb : WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding →ₐ[ℚ]
      galoisClosureC (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding))
    (τ : ℂ ≃+* ℂ)
    (hτ : ∀ x : CMType.reflexField (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding),
      τ (x.val : ℂ) = (x.val : ℂ))
    (a : (𝔸f (CMType.reflexField
      (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding)))ˣ)
    (ha : letI : Algebra (CMType.reflexField
        (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding)) Ω :=
        CMType.tateReflexAlgebra _
      artinMap Gal(Ω / CMType.reflexField
        (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding)) a =
        CMType.tateRestrictReflex
          (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding) τ hτ) :
    let E₀ := WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding
    let b_τ : (𝔸f P.F)ˣ := a.map (bottomReflexFiniteNormConjBy P s σ₀ b_emb)
    ∃ (q_τ : ℚˣ) (c_τ : E₀ˣ) (m_τ : ℕ) (W_tate : WeilData E₀),
      let f_norm : (𝔸f E₀)ˣ := principalIdele c_τ * a.map (CMType.reflexFiniteNorm E₀ b_emb)
      0 < q_τ.val ∧
      m_τ % 4 = 1 ∧
      b_τ.val * star b_τ.val =
        finAdeleIncl ℚ P.F (ERH.IntrinsicWeil.cyclotomicUnit τ).val.val *
          algebraMap P.F (𝔸f P.F) (q_τ.val : P.F) ∧
      artinMap Gal(Ω / E₀) f_norm = CMType.tateHalfTransfer E₀ (CMType.tateRestrict τ) ∧
      (q_τ.val : E₀) * (c_τ.val * star c_τ.val) = (m_τ : E₀) ∧
      @WeilData.j E₀ _ _ W_tate = (m_τ : E₀)⁻¹ * @WeilData.j E₀ _ _ W₀ ∧
      @WeilData.j E₀ _ _ W_tate * (c_τ.val * star c_τ.val) =
        (q_τ.val : E₀)⁻¹ * @WeilData.j E₀ _ _ W₀ ∧
      @WeilData.α E₀ _ _ W_tate = f_norm * @WeilData.α E₀ _ _ W₀ ∧
      (show (𝔸f (P.E s))ˣ from @WeilData.α E₀ _ _ W_tate) =
        principalIdele (show (P.E s)ˣ from c_τ) *
          b_τ.map (finAdeleIncl P.F (P.E s)).toMonoidHom *
          (show (𝔸f (P.E s))ˣ from @WeilData.α E₀ _ _ W₀) ∧
      (∀ z : 𝔸f E₀,
        τ (@stdLattice.selfDualAddChar E₀ _ _ W₀ z) = @stdLattice.selfDualAddChar E₀ _ _ W_tate z) ∧
      (∀ {n : Type} [Fintype n] (x : n → 𝔸f E₀), x ∈ stdLattice E₀ n →
        τ (@stdLattice.semichar E₀ n _ _ W₀ _ x) = @stdLattice.semichar E₀ n _ _ W_tate _ x) := by
  let E₀ := WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding
  let : Algebra (CMType.reflexField E₀) Ω := CMType.tateReflexAlgebra E₀
  let b_τ : (𝔸f P.F)ˣ := a.map (bottomReflexFiniteNormConjBy P s σ₀ b_emb)
  let f : (𝔸f E₀)ˣ := a.map (CMType.reflexFiniteNorm E₀ b_emb)
  have hb_eq : b_τ.map (finAdeleIncl P.F (P.E s)).toMonoidHom = (show (𝔸f (P.E s))ˣ from f) :=
    map_bottomReflexFiniteNormConjBy P s σ₀ b_emb a
  obtain ⟨h_artin_f, -, -⟩ :=
    CMType.reflexFiniteNorm_represents_tate E₀ b_emb τ
      (CMType.tateRestrictReflex E₀ τ hτ) rfl a ha
  obtain ⟨q_τ, hq_pos, hf_q⟩ :=
    ERH.TateReciprocity.exists_pos_rat_of_reflex_tate E₀ b_emb τ hτ a ha
  have hb_norm : b_τ.val * star b_τ.val =
      finAdeleIncl ℚ P.F (ERH.IntrinsicWeil.cyclotomicUnit τ).val.val *
        algebraMap P.F (𝔸f P.F) (q_τ.val : P.F) := by
    apply adeleMap_injective (algebraMap P.F (P.E s))
    have hcomp : finAdeleIncl P.F (P.E s)
        (finAdeleIncl ℚ P.F (ERH.IntrinsicWeil.cyclotomicUnit τ).val.val) =
        finAdeleIncl ℚ E₀ (ERH.IntrinsicWeil.cyclotomicUnit τ).val.val := by
      change adeleMap (algebraMap P.F (P.E s)) (adeleMap (algebraMap ℚ P.F) _) =
        adeleMap (algebraMap ℚ (P.E s)) _
      rw [adeleMap_adeleMap]
      congr 1
    have hq_alg : finAdeleIncl P.F (P.E s) (algebraMap P.F (𝔸f P.F) (q_τ.val : P.F)) =
        (principalIdele (q_τ.map (algebraMap ℚ E₀).toMonoidHom)).val := by
      rw [adeleMap_algebraMap]
      change algebraMap (P.E s) (𝔸f (P.E s)) (algebraMap P.F (P.E s) (q_τ.val : P.F)) =
        algebraMap (P.E s) (𝔸f (P.E s)) (q_τ.val : P.E s)
      rw [map_ratCast]
    have hb_val : finAdeleIncl P.F (P.E s) b_τ.val = f.val := congrArg Units.val hb_eq
    have h_step : finAdeleIncl P.F (P.E s) (b_τ.val * star b_τ.val) =
        finAdeleIncl P.F (P.E s)
          (finAdeleIncl ℚ P.F (ERH.IntrinsicWeil.cyclotomicUnit τ).val.val *
            algebraMap P.F (𝔸f P.F) (q_τ.val : P.F)) := by
      rw [map_mul, map_mul, adeleMap_star, hb_val, hcomp, hq_alg]
      exact hf_q.trans (mul_comm _ _)
    exact h_step
  let : HasPrimitiveRoot5040 E₀ := ⟨HasPrimitiveRoot5040.exists_primitive_root (E := P.E s)⟩
  obtain ⟨c_τ, m_τ, hm_mod4, hqc_eq⟩ :=
    ERH.TateReciprocity.exists_norm_eq_nat_modFour_of_pos_rat (E := E₀) q_τ hq_pos
  have hm_pos : 0 < m_τ := by omega
  have hm_ne : (m_τ : E₀) ≠ 0 := Nat.cast_ne_zero.2 hm_pos.ne'
  have hq_ne : (q_τ.val : E₀) ≠ 0 := Rat.cast_ne_zero.2 q_τ.ne_zero
  let f_norm : (𝔸f E₀)ˣ := principalIdele c_τ * f
  have h_artin_norm :
      artinMap Gal(Ω / E₀) f_norm = CMType.tateHalfTransfer E₀ (CMType.tateRestrict τ) := by
    have hc_mem : principalIdele c_τ ∈ (artinMap Gal(Ω / E₀)).ker := by
      rw [artin_ker_eq_principal_closure E₀]
      exact Subgroup.le_topologicalClosure _ ⟨c_τ, rfl⟩
    rw [show f_norm = principalIdele c_τ * f from rfl, map_mul, MonoidHom.mem_ker.1 hc_mem, one_mul]
    exact h_artin_f
  set κ : 𝔸f E₀ := finAdeleIncl ℚ E₀ (ERH.IntrinsicWeil.cyclotomicUnit τ).val.val
  have hf_norm_eq : f_norm.val * star f_norm.val = (m_τ : 𝔸f E₀) * κ := by
    have hc_star : (principalIdele c_τ).val * star (principalIdele c_τ).val =
        algebraMap E₀ (𝔸f E₀) (c_τ.val * star c_τ.val) := by
      change algebraMap E₀ (𝔸f E₀) c_τ.val * star (algebraMap E₀ (𝔸f E₀) c_τ.val) = _
      rw [star_algebraMap_finAdele, ← map_mul]
    have hqm : algebraMap E₀ (𝔸f E₀) (c_τ.val * star c_τ.val) *
        (principalIdele (q_τ.map (algebraMap ℚ E₀).toMonoidHom)).val = (m_τ : 𝔸f E₀) := by
      change algebraMap E₀ (𝔸f E₀) (c_τ.val * star c_τ.val) *
        algebraMap E₀ (𝔸f E₀) (q_τ.val : E₀) = (m_τ : 𝔸f E₀)
      rw [← map_mul, mul_comm, hqc_eq, map_natCast]
    calc f_norm.val * star f_norm.val
        = ((principalIdele c_τ).val * star (principalIdele c_τ).val) * (f.val * star f.val) := by
          simp only [f_norm, Units.val_mul, star_mul']
          ring
      _ = algebraMap E₀ (𝔸f E₀) (c_τ.val * star c_τ.val) *
            ((principalIdele (q_τ.map (algebraMap ℚ E₀).toMonoidHom)).val * κ) := by
          rw [hc_star, hf_q]
      _ = (algebraMap E₀ (𝔸f E₀) (c_τ.val * star c_τ.val) *
            (principalIdele (q_τ.map (algebraMap ℚ E₀).toMonoidHom)).val) * κ := by ring
      _ = (m_τ : 𝔸f E₀) * κ := by rw [hqm]
  have hκ_val (w : FinPlace E₀) : Valued.v (κ w) = 1 := by
    let κU : (𝔸f E₀)ˣ := (ERH.IntrinsicWeil.cyclotomicUnit τ).map
      ((finAdeleIncl ℚ E₀).comp (Ô ℚ).subtype).toMonoidHom
    have hle : Valued.v (κ w) ≤ 1 :=
      mem_Ô.1 ((adeleMap_mem_Ô (algebraMap ℚ E₀)).2 (ERH.IntrinsicWeil.cyclotomicUnit τ).val.2) w
    have hinv : Valued.v (κU⁻¹.val w) ≤ 1 :=
      mem_Ô.1 ((adeleMap_mem_Ô (algebraMap ℚ E₀)).2 (ERH.IntrinsicWeil.cyclotomicUnit τ)⁻¹.val.2) w
    have hmul : Valued.v (κ w) * Valued.v (κU⁻¹.val w) = 1 := by
      rw [← map_mul]
      change Valued.v ((κU * κU⁻¹).val w) = 1
      rw [mul_inv_cancel]
      exact map_one _
    exact le_antisymm hle (calc (1 : _) = _ := hmul.symm
      _ ≤ Valued.v (κ w) * 1 := mul_le_mul' le_rfl hinv
      _ = Valued.v (κ w) := mul_one _)
  have h_adele_eq :
      algebraMap E₀ (𝔸f E₀) ((m_τ : E₀)⁻¹ * W₀.j) * (f_norm * W₀.α).val * star (f_norm * W₀.α).val =
        κ * (algebraMap E₀ (𝔸f E₀) W₀.j * W₀.α.val * star W₀.α.val) := by
    have hm_inv : algebraMap E₀ (𝔸f E₀) (m_τ : E₀)⁻¹ * (m_τ : 𝔸f E₀) = 1 := by
      rw [← map_natCast (algebraMap E₀ (𝔸f E₀)) m_τ, ← map_mul, inv_mul_cancel₀ hm_ne, map_one]
    calc algebraMap E₀ (𝔸f E₀) ((m_τ : E₀)⁻¹ * W₀.j) *
            (f_norm * W₀.α).val * star (f_norm * W₀.α).val
        = (algebraMap E₀ (𝔸f E₀) (m_τ : E₀)⁻¹ * (f_norm.val * star f_norm.val)) *
            (algebraMap E₀ (𝔸f E₀) W₀.j * W₀.α.val * star W₀.α.val) := by
          simp only [map_mul, Units.val_mul, star_mul']
          ring
      _ = (algebraMap E₀ (𝔸f E₀) (m_τ : E₀)⁻¹ * (m_τ : 𝔸f E₀)) * κ *
            (algebraMap E₀ (𝔸f E₀) W₀.j * W₀.α.val * star W₀.α.val) := by
          rw [hf_norm_eq]
          ring
      _ = κ * (algebraMap E₀ (𝔸f E₀) W₀.j * W₀.α.val * star W₀.α.val) := by
          rw [hm_inv, one_mul]
  let k_q : ℕ := (m_τ - 1) / 4
  have hm_eq : m_τ = 4 * k_q + 1 := by omega
  have h_traceOne_int : IsIntegral ℤ ((1 - ((m_τ : E₀)⁻¹ * W₀.j)⁻¹) / 2) := by
    have h_decomp : (1 - ((m_τ : E₀)⁻¹ * W₀.j)⁻¹) / 2 =
        (m_τ : E₀) * ((1 - W₀.j⁻¹) / 2) - ((2 * k_q : ℕ) : E₀) := by
      have hm_cast : (m_τ : E₀) = 4 * (k_q : E₀) + 1 := by exact_mod_cast hm_eq
      rw [mul_inv, inv_inv, hm_cast]
      push_cast
      ring
    rw [h_decomp]
    exact (IsIntegral.mul (isIntegral_natCast m_τ) W₀.isIntegral_traceOne).sub
      (isIntegral_natCast (2 * k_q))
  let W_tate : WeilData E₀ :=
    { toStablyUnramified := W₀.toStablyUnramified
      toSplittingChar := W₀.toSplittingChar
      j := (m_τ : E₀)⁻¹ * W₀.j
      star_j := by
        have hsm : star (m_τ : E₀) = (m_τ : E₀) := star_natCast (R := P.E s) m_τ
        rw [star_mul', star_inv₀, hsm, W₀.star_j, mul_neg]
      im_pos w := by
        rw [map_mul, map_inv₀, map_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
          Complex.im_ofReal_mul]
        exact mul_pos (inv_pos.2 (Nat.cast_pos.2 hm_pos)) (W₀.im_pos w)
      α := f_norm * W₀.α
      self_dual w := by
        rw [h_adele_eq, finAdele_mul_apply, map_mul, hκ_val w, one_mul]
        exact W₀.self_dual w
      isIntegral_traceOne := h_traceOne_int
      υ_inert := W₀.υ_inert }
  have hj_mul : @WeilData.j E₀ _ _ W_tate * (c_τ.val * star c_τ.val) =
      (q_τ.val : E₀)⁻¹ * @WeilData.j E₀ _ _ W₀ := by
    change ((m_τ : E₀)⁻¹ * W₀.j) * (c_τ.val * star c_τ.val) = (q_τ.val : E₀)⁻¹ * W₀.j
    have hc_eq : c_τ.val * star c_τ.val = (q_τ.val : E₀)⁻¹ * (m_τ : E₀) := by
      apply mul_left_cancel₀ hq_ne
      rw [hqc_eq, ← mul_assoc, mul_inv_cancel₀ hq_ne, one_mul]
    rw [hc_eq]
    field_simp [hm_ne, hq_ne]
  have hα_eq : (show (𝔸f (P.E s))ˣ from @WeilData.α E₀ _ _ W_tate) =
      principalIdele (show (P.E s)ˣ from c_τ) *
        b_τ.map (finAdeleIncl P.F (P.E s)).toMonoidHom *
        (show (𝔸f (P.E s))ˣ from @WeilData.α E₀ _ _ W₀) := by
    rw [hb_eq]
    rfl
  have hsd (z : 𝔸f E₀) :
      τ (@stdLattice.selfDualAddChar E₀ _ _ W₀ z) = @stdLattice.selfDualAddChar E₀ _ _ W_tate z := by
    change τ (ψf E₀ (algebraMap E₀ (𝔸f E₀) W₀.j * W₀.α.val * star W₀.α.val * z)) =
      (ψf E₀ (algebraMap E₀ (𝔸f E₀) ((m_τ : E₀)⁻¹ * W₀.j) *
        (f_norm * W₀.α).val * star (f_norm * W₀.α).val * z) : ℂ)
    rw [ERH.IntrinsicWeil.map_ψf_eq_cyclotomicUnit τ E₀, h_adele_eq]
    congr 2
    ring
  have hsemi : ∀ {n : Type} [Fintype n] (x : n → 𝔸f E₀), x ∈ stdLattice E₀ n →
      τ (@stdLattice.semichar E₀ n _ _ W₀ _ x) = @stdLattice.semichar E₀ n _ _ W_tate _ x := by
    intro n _ x hx
    let trW : E₀ := @WeilData.traceOne E₀ _ _ W_tate
    let trW₀ : E₀ := @WeilData.traceOne E₀ _ _ W₀
    let trWA : 𝔸f E₀ := @stdLattice.traceOneAdele E₀ _ _ W_tate
    let trW₀A : 𝔸f E₀ := @stdLattice.traceOneAdele E₀ _ _ W₀
    have h_tr_diff : trW - trW₀ = -((2 * k_q : ℕ) : E₀) * W₀.j⁻¹ := by
      change (1 - ((m_τ : E₀)⁻¹ * W₀.j)⁻¹) / 2 - (1 - W₀.j⁻¹) / 2 = _
      have hm_cast : (m_τ : E₀) = 4 * (k_q : E₀) + 1 := by exact_mod_cast hm_eq
      rw [mul_inv, inv_inv, hm_cast]
      push_cast
      ring
    have hj_inv_int : IsIntegral ℤ W₀.j⁻¹ := by
      have h1 : W₀.j⁻¹ = 1 - (1 + 1) * ((1 - W₀.j⁻¹) / 2) := by ring
      rw [h1]
      exact isIntegral_one.sub ((isIntegral_one.add isIntegral_one).mul W₀.isIntegral_traceOne)
    have h_diff_mem : (trWA - trW₀A) * stdLattice.half ∈ Ô E₀ := by
      have h_eq : (trWA - trW₀A) * stdLattice.half =
          algebraMap E₀ (𝔸f E₀) (-(k_q : E₀) * W₀.j⁻¹) := by
        change (algebraMap E₀ (𝔸f E₀) trW - algebraMap E₀ (𝔸f E₀) trW₀) *
          algebraMap E₀ (𝔸f E₀) (2⁻¹ : E₀) = _
        rw [← map_sub, ← map_mul, h_tr_diff]
        congr 1
        push_cast
        ring
      rw [h_eq]
      exact algebraMap_mem_Ô.2 (IsIntegral.mul (IsIntegral.neg (isIntegral_natCast k_q)) hj_inv_int)
    have h_dot_mem : star x ⬝ᵥ x ∈ Ô E₀ := stdLattice.star_dotProduct_mem hx hx
    let z_diff : 𝔸f E₀ := (trWA - trW₀A) * stdLattice.half * (star x ⬝ᵥ x)
    let z_src : 𝔸f E₀ := trW₀A * stdLattice.half * (star x ⬝ᵥ x)
    let z_tgt : 𝔸f E₀ := trWA * stdLattice.half * (star x ⬝ᵥ x)
    have h_sd_mem : @stdLattice.selfDualAddChar E₀ _ _ W_tate z_diff = 1 :=
      @stdLattice.selfDualAddChar_eq_one_of_mem E₀ _ _ W_tate _
        ((Ô E₀).mul_mem h_diff_mem h_dot_mem)
    have h_arg : z_tgt = z_src + z_diff := by
      dsimp only [z_tgt, z_src, z_diff]
      ring
    change τ (@stdLattice.selfDualAddChar E₀ _ _ W₀ z_src) =
      @stdLattice.selfDualAddChar E₀ _ _ W_tate z_tgt
    rw [hsd z_src, h_arg, AddChar.map_add_eq_mul, h_sd_mem, mul_one]
  exact ⟨q_τ, c_τ, m_τ, W_tate, hq_pos, hm_mod4, hb_norm, h_artin_norm, hqc_eq, rfl, hj_mul,
    rfl, hα_eq, hsd, hsemi⟩

end ConjugateReflexTate

/-! ## §5. Unconditional `starRingAut` rank-1 jet conjugation (general & bottom-field principal frame) -/

section StarRingAutConjugation

open Matrix Fock Heisenberg IsVacuum MvPolynomial MeasureTheory

/-- Every CM field with `[HasPrimitiveRoot5040 E]` contains a global element `f₃ ∈ E` with
`f₃ * star f₃ = 3` (`f₃ = 1 - ζ ^ 1680` for a primitive `5040`-th root of unity `ζ`). -/
lemma exists_norm_three_of_hasPrimitiveRoot5040 {E : Type*} [Field E] [CMType E]
    [HasPrimitiveRoot5040 E] :
    ∃ f₃ : E, f₃ ≠ 0 ∧ f₃ * star f₃ = 3 := by
  obtain ⟨ζ, hζ⟩ := HasPrimitiveRoot5040.exists_primitive_root (E := E)
  let ζ₃ : E := ζ ^ 1680
  have hζ₃_pow : ζ₃ ^ 3 = 1 := by
    dsimp only [ζ₃]
    rw [← pow_mul]
    exact hζ.pow_eq_one
  have hζ₃_ne_one : ζ₃ ≠ 1 := by
    intro h1
    have hdvd : 5040 ∣ 1680 := hζ.dvd_of_pow_eq_one 1680 h1
    norm_num at hdvd
  have h_cyc : ζ₃ ^ 2 + ζ₃ + 1 = 0 := by
    have hfac : (ζ₃ - 1) * (ζ₃ ^ 2 + ζ₃ + 1) = 0 := by
      calc (ζ₃ - 1) * (ζ₃ ^ 2 + ζ₃ + 1) = ζ₃ ^ 3 - 1 := by ring
        _ = 0 := by rw [hζ₃_pow, sub_self]
    exact (mul_eq_zero.1 hfac).resolve_left (sub_ne_zero.2 hζ₃_ne_one)
  have hζ₃_int : IsIntegral ℤ ζ₃ := by
    refine ⟨Polynomial.X ^ 3 - 1, Polynomial.monic_X_pow_sub_C 1 (by decide), ?_⟩
    simp [hζ₃_pow]
  have hζ₃_prim : IsPrimitiveRoot (⟨ζ₃, hζ₃_int⟩ : 𝓞 E) 3 := by
    have h_prim_E : IsPrimitiveRoot ζ₃ 3 := by
      rw [IsPrimitiveRoot.iff_def]
      refine ⟨hζ₃_pow, fun l hl ↦ ?_⟩
      have hdvd : 5040 ∣ 1680 * l := hζ.dvd_of_pow_eq_one (1680 * l) (by rwa [pow_mul])
      omega
    exact (IsPrimitiveRoot.map_iff_of_injective (FaithfulSMul.algebraMap_injective (𝓞 E) E)).1
      h_prim_E
  have h_star_mul : star ζ₃ * ζ₃ = 1 :=
    congrArg Subtype.val
      (star_mul_self_of_isPrimitiveRoot (by decide : (3 : ℕ) ≠ 0) hζ₃_prim)
  have h_star_eq : star ζ₃ = ζ₃ ^ 2 := by
    have h1 : ζ₃ ^ 2 * ζ₃ = 1 := by rw [← pow_succ, hζ₃_pow]
    have hζ₃_ne : ζ₃ ≠ 0 := fun h0 ↦ by simp [h0] at h_star_mul
    exact mul_right_cancel₀ hζ₃_ne (h_star_mul.trans h1.symm)
  refine ⟨1 - ζ₃, sub_ne_zero.2 hζ₃_ne_one.symm, ?_⟩
  rw [star_sub, star_one, h_star_eq]
  linear_combination -h_cyc + hζ₃_pow

/-- `placeEquivOfRingEquiv E starRingAut` is the identity on `InfinitePlace E`. -/
lemma placeEquivOfRingEquiv_starRingAut {E : Type*} [Field E] [CMType E] :
    placeEquivOfRingEquiv E starRingAut = Equiv.refl (InfinitePlace E) :=
  Equiv.ext fun v ↦ by
    change InfinitePlace.mk ((starRingEnd ℂ).comp (Φ v)) = v
    rw [← mk_Φ v, InfinitePlace.mk_eq_iff]
    exact Or.inr (RingHom.ext fun x ↦ by simp)

/-- Continuous group endomorphism of `(𝔸 E)ˣ` conjugating infinite components and fixing finite ones. -/
private def conjStarInf (E : Type*) [Field E] [CMType E] : (𝔸 E)ˣ →ₜ* (𝔸 E)ˣ where
  toFun x :=
    ⟨(fun w ↦ star (x.val.1 w), x.val.2), (fun w ↦ star (x.inv.1 w), x.inv.2),
      Prod.ext (funext fun w ↦ by
        change star (x.val.1 w) * star (x.inv.1 w) = 1
        rw [← star_mul']
        have h := congrFun (congrArg Prod.fst x.val_inv) w
        change x.val.1 w * x.inv.1 w = 1 at h
        rw [h, star_one])
        (by change x.val.2 * x.inv.2 = 1; exact congrArg Prod.snd x.val_inv),
      Prod.ext (funext fun w ↦ by
        change star (x.inv.1 w) * star (x.val.1 w) = 1
        rw [← star_mul']
        have h := congrFun (congrArg Prod.fst x.inv_val) w
        change x.inv.1 w * x.val.1 w = 1 at h
        rw [h, star_one])
        (by change x.inv.2 * x.val.2 = 1; exact congrArg Prod.snd x.inv_val)⟩
  map_one' := by
    apply Units.ext
    exact Prod.ext (funext fun _ ↦ by change star (1 : ℂ) = 1; exact star_one ℂ) rfl
  map_mul' x y := by
    apply Units.ext
    refine Prod.ext (funext fun w ↦ ?_) rfl
    change star (x.val.1 w * y.val.1 w) = star (x.val.1 w) * star (y.val.1 w)
    exact star_mul' _ _
  continuous_toFun := by
    rw [Units.continuous_iff]
    refine ⟨?_, ?_⟩
    · exact (continuous_pi fun w ↦ continuous_star.comp ((continuous_apply w).comp
        (continuous_fst.comp Units.continuous_val))).prodMk
        (continuous_snd.comp Units.continuous_val)
    · exact (continuous_pi fun w ↦ continuous_star.comp ((continuous_apply w).comp
        (continuous_fst.comp Units.continuous_coe_inv))).prodMk
        (continuous_snd.comp Units.continuous_coe_inv)

private lemma conjStarInf_finIdeleIncl {E : Type*} [Field E] [CMType E] (x : (𝔸f E)ˣ) :
    conjStarInf E (finIdeleIncl x) = finIdeleIncl x := by
  apply Units.ext
  exact Prod.ext (funext fun _ ↦ by change star (1 : ℂ) = 1; exact star_one ℂ) rfl

/-- Complex-conjugating a `SplittingChar E` produces a `SplittingChar` on
`WithPlaceEmbedding E (CMType.conjBy starRingAut).toPlaceEmbedding` with inverted `υ` on finite ideles. -/
@[instance_reducible]
private def conjStarSplittingChar {E : Type*} [Field E] [cE : CMType E] (W : WeilData E) :
    SplittingChar (WithPlaceEmbedding E (cE.conjBy starRingAut).toPlaceEmbedding) := by
  let E' := WithPlaceEmbedding E (cE.conjBy starRingAut).toPlaceEmbedding
  let χ : (𝔸 E')ˣ →ₜ* Circle := (W.υ.1.comp (conjStarInf E))⁻¹
  have hχ_princ : χ ∈ charsTrivialOnPrincipal E' (𝔸 E')ˣ Units.val := by
    rintro x ⟨γ, hγ⟩
    change (W.υ.1 (conjStarInf E x))⁻¹ = 1
    suffices h1 : W.υ.1 (conjStarInf E x) = 1 by rw [h1, inv_one]
    apply W.υ.2 (conjStarInf E x)
    refine ⟨γ, ?_⟩
    refine Prod.ext (funext fun w ↦ ?_) ?_
    · change Φ w γ = star ((x : 𝔸 E').1 w)
      have hw := congrFun (congrArg Prod.fst hγ) w
      change @PlaceEmbedding.Φ E' _ (cE.conjBy starRingAut).toPlaceEmbedding w γ = (x : 𝔸 E').1 w at hw
      have hΦ_eq : @PlaceEmbedding.Φ E' _ (cE.conjBy starRingAut).toPlaceEmbedding w γ =
          star (Φ w γ) := by
        have h := cE.conjBy_Phi starRingAut w γ
        rw [placeEquivOfRingEquiv_starRingAut] at h
        exact h.symm
      rw [← hw, hΦ_eq, star_star]
    · have h2 := congrArg Prod.snd hγ
      exact h2
  refine
    { υ := ⟨χ, hχ_princ⟩
      υ_unit := fun x hx ↦ ?_
      υ_star := fun x ↦ ?_ }
  · have hx' : (conjStarInf E x).map (MonoidHom.snd (InfinitePlace E → ℂ) (𝔸f E)) ∈ (Ô E).units := hx
    have hW := W.υ_unit (conjStarInf E x) hx'
    change (((W.υ.1 (conjStarInf E x))⁻¹ : Circle) : ℂ) = _
    rw [Circle.coe_inv_eq_conj, hW, map_prod]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    change starRingEnd ℂ (star ((x : 𝔸 E').1 w) / (‖star ((x : 𝔸 E').1 w)‖ : ℂ)) =
      (x : 𝔸 E').1 w / (‖(x : 𝔸 E').1 w‖ : ℂ)
    rw [map_div₀, Complex.star_def, starRingEnd_self_apply, Complex.conj_ofReal, Complex.norm_conj]
  · have h_comm : conjStarInf E (star x) = star (conjStarInf E x) := by
      apply Units.ext
      exact Prod.ext (funext fun _ ↦ rfl) rfl
    change (W.υ.1 (conjStarInf E (star x)))⁻¹ = ((W.υ.1 (conjStarInf E x))⁻¹)⁻¹
    rw [h_comm, W.υ_star]

/-- Explicit `WeilData` on `WithPlaceEmbedding E (CMType.conjBy starRingAut).toPlaceEmbedding`
constructed unconditionally from any `W : WeilData E` using `f₃ = 1 - ζ₃` (`f₃ * star f₃ = 3`),
with `j_bar = (-3)⁻¹ * W.j` and `α_bar = f₃ * W.α`. -/
@[instance_reducible]
def conjStarWeilData {E : Type*} [Field E] [cE : CMType E] [HasPrimitiveRoot5040 E]
    (W : WeilData E) :
    WeilData (WithPlaceEmbedding E (cE.conjBy starRingAut).toPlaceEmbedding) :=
  let f₃ : E := (exists_norm_three_of_hasPrimitiveRoot5040 (E := E)).choose
  have hf₃_ne : f₃ ≠ 0 := (exists_norm_three_of_hasPrimitiveRoot5040 (E := E)).choose_spec.1
  have hf₃_mul : f₃ * star f₃ = 3 :=
    (exists_norm_three_of_hasPrimitiveRoot5040 (E := E)).choose_spec.2
  let f₃u : Eˣ := Units.mk0 f₃ hf₃_ne
  let sc := conjStarSplittingChar W
  { toStablyUnramified := W.toStablyUnramified
    toSplittingChar := sc
    j := ((-3 : E)⁻¹ * W.j : E)
    star_j := by
      change star ((-3 : E)⁻¹ * W.j) = -((-3 : E)⁻¹ * W.j)
      rw [star_mul', star_inv₀, star_neg, star_ofNat, W.star_j]
      ring
    im_pos := fun w ↦ by
      let wE : InfinitePlace E := w
      have hΦ_eq (x : E) :
          @PlaceEmbedding.Φ _ _ (cE.conjBy starRingAut).toPlaceEmbedding wE x = star (Φ wE x) := by
        have h := cE.conjBy_Phi starRingAut wE x
        rw [placeEquivOfRingEquiv_starRingAut] at h
        exact h.symm
      change 0 < (@PlaceEmbedding.Φ _ _ (cE.conjBy starRingAut).toPlaceEmbedding wE ((-3 : E)⁻¹ * W.j)).im
      rw [hΦ_eq ((-3 : E)⁻¹ * W.j), map_mul, map_inv₀, map_neg, map_ofNat, Complex.star_def,
        Complex.conj_im]
      have h1 : ((-(3 : ℂ))⁻¹ * Φ wE W.j).im = -(1 / 3 : ℝ) * (Φ wE W.j).im := by
        have h_real : (-(3 : ℂ))⁻¹ = ((-(1 / 3 : ℝ) : ℝ) : ℂ) := by push_cast; ring
        rw [h_real, Complex.im_ofReal_mul]
      rw [h1]
      linarith [W.im_pos wE]
    α := principalIdele f₃u * W.α
    self_dual := fun w ↦ by
      have h_eq :
          algebraMap E (𝔸f E) ((-3 : E)⁻¹ * W.j) * (principalIdele f₃u * W.α).val *
              star (principalIdele f₃u * W.α).val =
            -(algebraMap E (𝔸f E) W.j * W.α.val * star W.α.val) := by
        have h3 : ((-3 : E)⁻¹ : E) * (f₃ * star f₃) = -1 := by
          rw [hf₃_mul]
          have h3_ne : (3 : E) ≠ 0 := by norm_num
          field_simp [h3_ne]
        change algebraMap E (𝔸f E) ((-3 : E)⁻¹ * W.j) *
            (algebraMap E (𝔸f E) f₃ * W.α.val) *
            star (algebraMap E (𝔸f E) f₃ * W.α.val) = _
        rw [star_mul', star_algebraMap_finAdele]
        calc algebraMap E (𝔸f E) ((-3 : E)⁻¹ * W.j) * (algebraMap E (𝔸f E) f₃ * W.α.val) *
              (algebraMap E (𝔸f E) (star f₃) * star W.α.val)
            = algebraMap E (𝔸f E) (((-3 : E)⁻¹ * (f₃ * star f₃)) * W.j) *
                W.α.val * star W.α.val := by simp only [map_mul]; ring
          _ = -(algebraMap E (𝔸f E) W.j * W.α.val * star W.α.val) := by
              rw [h3, neg_one_mul, map_neg]; ring
      let wE : FinPlace E := w
      change Valued.v ((algebraMap E (𝔸f E) ((-3 : E)⁻¹ * W.j) *
        (principalIdele f₃u * W.α).val * star (principalIdele f₃u * W.α).val) wE) = _
      rw [h_eq]
      change Valued.v (-((algebraMap E (𝔸f E) W.j * W.α.val * star W.α.val) wE)) = _
      rw [Valuation.map_neg]
      exact W.self_dual wE
    isIntegral_traceOne := by
      have h_inv_int : IsIntegral ℤ (W.j⁻¹ : E) := by
        have h_eq : (W.j⁻¹ : E) = 1 - (1 + 1) * ((1 - W.j⁻¹) / 2) := by ring
        rw [h_eq]
        exact isIntegral_one.sub ((isIntegral_one.add isIntegral_one).mul W.isIntegral_traceOne)
      have h_int : IsIntegral ℤ ((1 - ((-3 : E)⁻¹ * W.j)⁻¹) / 2) := by
        have h_eq : (1 - ((-3 : E)⁻¹ * W.j)⁻¹) / 2 =
            (1 - W.j⁻¹) / 2 + (1 + 1) * W.j⁻¹ := by
          rw [mul_inv, inv_inv]
          ring
        rw [h_eq]
        exact W.isIntegral_traceOne.add ((isIntegral_one.add isIntegral_one).mul h_inv_int)
      exact h_int
    υ_inert := fun w hw ↦ by
      let wE : FinPlace E := w
      have hW : ((W.υ.1 (finIdeleIncl (locIdele wE (uniformizer wE))) : Circle) : ℂ) = -1 :=
        W.υ_inert wE hw
      change (((W.υ.1 (conjStarInf E (finIdeleIncl (locIdele wE (uniformizer wE)))))⁻¹ : Circle) : ℂ) = -1
      rw [conjStarInf_finIdeleIncl, Circle.coe_inv_eq_conj, hW]
      norm_num }

lemma conjStarWeilData_selfDualAddChar {E : Type*} [Field E] [cE : CMType E]
    [HasPrimitiveRoot5040 E] (W : WeilData E)
    (z : 𝔸f E) :
    starRingAut (@stdLattice.selfDualAddChar E _ _ W z) =
      @stdLattice.selfDualAddChar (WithPlaceEmbedding E (cE.conjBy starRingAut).toPlaceEmbedding)
        _ _ (conjStarWeilData W) z := by
  let f₃ : E := (exists_norm_three_of_hasPrimitiveRoot5040 (E := E)).choose
  have hf₃_mul : f₃ * star f₃ = 3 :=
    (exists_norm_three_of_hasPrimitiveRoot5040 (E := E)).choose_spec.2
  have h3 : ((-3 : E)⁻¹ : E) * (f₃ * star f₃) = -1 := by
    rw [hf₃_mul]
    have h3_ne : (3 : E) ≠ 0 := by norm_num
    field_simp [h3_ne]
  have h_arg :
      algebraMap E (𝔸f E) ((-3 : E)⁻¹ * W.j) *
          (algebraMap E (𝔸f E) f₃ * W.α.val) *
          star (algebraMap E (𝔸f E) f₃ * W.α.val) * z =
        -(algebraMap E (𝔸f E) W.j * W.α.val * star W.α.val * z) := by
    rw [star_mul', star_algebraMap_finAdele]
    calc algebraMap E (𝔸f E) ((-3 : E)⁻¹ * W.j) * (algebraMap E (𝔸f E) f₃ * W.α.val) *
          (algebraMap E (𝔸f E) (star f₃) * star W.α.val) * z
        = algebraMap E (𝔸f E) (((-3 : E)⁻¹ * (f₃ * star f₃)) * W.j) *
            W.α.val * star W.α.val * z := by simp only [map_mul]; ring
      _ = -(algebraMap E (𝔸f E) W.j * W.α.val * star W.α.val * z) := by
          rw [h3, neg_one_mul, map_neg]; ring
  change star (ψf E (algebraMap E (𝔸f E) W.j * W.α.val * star W.α.val * z) : ℂ) =
    (ψf E (algebraMap E (𝔸f E) ((-3 : E)⁻¹ * W.j) *
      (algebraMap E (𝔸f E) f₃ * W.α.val) *
      star (algebraMap E (𝔸f E) f₃ * W.α.val) * z) : ℂ)
  rw [h_arg, Complex.star_def, ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv]

lemma conjStarWeilData_semichar {E n : Type*} [Field E] [cE : CMType E] [HasPrimitiveRoot5040 E]
    [Fintype n]
    (W : WeilData E) {x : n → 𝔸f E} (hx : x ∈ stdLattice E n) :
    starRingAut (@stdLattice.semichar E n _ _ W _ x) =
      @stdLattice.semichar (WithPlaceEmbedding E (cE.conjBy starRingAut).toPlaceEmbedding) n
        _ _ (conjStarWeilData W) _ x := by
  let E' := WithPlaceEmbedding E (cE.conjBy starRingAut).toPlaceEmbedding
  let W' : WeilData E' := conjStarWeilData W
  have h_inv_int : IsIntegral ℤ (W.j⁻¹ : E) := by
    have h_eq : (W.j⁻¹ : E) = 1 - (1 + 1) * ((1 - W.j⁻¹) / 2) := by ring
    rw [h_eq]
    exact isIntegral_one.sub ((isIntegral_one.add isIntegral_one).mul W.isIntegral_traceOne)
  have h_diff_E : (1 - ((-3 : E)⁻¹ * W.j)⁻¹) / 2 - (1 - W.j⁻¹) / 2 = 2 * W.j⁻¹ := by
    rw [mul_inv, inv_inv]
    ring
  let tW' : 𝔸f E := algebraMap E (𝔸f E) ((1 - ((-3 : E)⁻¹ * W.j)⁻¹) / 2)
  let tW : 𝔸f E := algebraMap E (𝔸f E) ((1 - W.j⁻¹) / 2)
  have h_diff_adele : (tW' - tW) * stdLattice.half = algebraMap E (𝔸f E) W.j⁻¹ := by
    dsimp only [tW', tW]
    rw [← map_sub, h_diff_E, map_mul, map_ofNat]
    linear_combination algebraMap E (𝔸f E) W.j⁻¹ * stdLattice.two_mul_half (E := E)
  have h_mem_Ô : (tW' - tW) * stdLattice.half (E := E) * (star x ⬝ᵥ x) ∈ Ô E := by
    rw [h_diff_adele]
    have hj_mem : algebraMap E (𝔸f E) W.j⁻¹ ∈ Ô E := algebraMap_mem_Ô.2 h_inv_int
    have hdot_mem : star x ⬝ᵥ x ∈ Ô E := by
      rw [dotProduct]
      exact (Ô E).sum_mem fun i _ ↦ (Ô E).mul_mem (star_mem_Ô (hx i)) (hx i)
    exact (Ô E).mul_mem hj_mem hdot_mem
  have h_one : @stdLattice.selfDualAddChar E' _ _ W'
      ((tW' - tW) * stdLattice.half (E := E) * (star x ⬝ᵥ x)) = 1 :=
    @stdLattice.selfDualAddChar_eq_one_of_mem E' _ _ W' _ h_mem_Ô
  change starRingAut (@stdLattice.selfDualAddChar E _ _ W
      (tW * stdLattice.half (E := E) * (star x ⬝ᵥ x))) =
    @stdLattice.selfDualAddChar E' _ _ W' (tW' * stdLattice.half (E := E) * (star x ⬝ᵥ x))
  rw [conjStarWeilData_selfDualAddChar W]
  let a₁ : 𝔸f E' := tW * stdLattice.half (E := E) * (star x ⬝ᵥ x)
  let a₂ : 𝔸f E' := (tW' - tW) * stdLattice.half (E := E) * (star x ⬝ᵥ x)
  have h_add : (tW' * stdLattice.half (E := E) * (star x ⬝ᵥ x) : 𝔸f E') = a₁ + a₂ := by
    change tW' * stdLattice.half (E := E) * (star x ⬝ᵥ x) =
      tW * stdLattice.half (E := E) * (star x ⬝ᵥ x) +
        (tW' - tW) * stdLattice.half (E := E) * (star x ⬝ᵥ x)
    ring
  change (@stdLattice.selfDualAddChar E' _ _ W' a₁ : ℂ) =
    (@stdLattice.selfDualAddChar E' _ _ W' (tW' * stdLattice.half (E := E) * (star x ⬝ᵥ x) : 𝔸f E') : ℂ)
  rw [h_add, AddChar.map_add_eq_mul, show @stdLattice.selfDualAddChar E' _ _ W' a₂ = 1 from h_one,
    mul_one]

private lemma semichar_star_eq_self {E n : Type*} [Field E] [CMType E] [Fintype n]
    (W : WeilData E) {x : n → 𝔸f E} (hx : x ∈ stdLattice E n) :
    star (@stdLattice.semichar E n _ _ W _ x) = @stdLattice.semichar E n _ _ W _ x := by
  have h_sq : (@stdLattice.semichar E n _ _ W _ x) ^ 2 = 1 := by
    rw [sq]
    change (@stdLattice.selfDualAddChar E _ _ W
        (@stdLattice.traceOneAdele E _ _ W * stdLattice.half (E := E) * (star x ⬝ᵥ x)) : ℂ) *
      (@stdLattice.selfDualAddChar E _ _ W
        (@stdLattice.traceOneAdele E _ _ W * stdLattice.half (E := E) * (star x ⬝ᵥ x)) : ℂ) = 1
    rw [← AddChar.map_add_eq_mul]
    have h_add :
        @stdLattice.traceOneAdele E _ _ W * stdLattice.half (E := E) * (star x ⬝ᵥ x) +
          @stdLattice.traceOneAdele E _ _ W * stdLattice.half (E := E) * (star x ⬝ᵥ x) =
        @stdLattice.traceOneAdele E _ _ W * (star x ⬝ᵥ x) := by
      linear_combination (@stdLattice.traceOneAdele E _ _ W * (star x ⬝ᵥ x)) *
        stdLattice.two_mul_half (E := E)
    rw [h_add]
    have h_tr_mem : @stdLattice.traceOneAdele E _ _ W ∈ Ô E :=
      algebraMap_mem_Ô.2 W.isIntegral_traceOne
    have h_dot_mem : star x ⬝ᵥ x ∈ Ô E := by
      rw [dotProduct]
      exact (Ô E).sum_mem fun i _ ↦ (Ô E).mul_mem (star_mem_Ô (hx i)) (hx i)
    exact @stdLattice.selfDualAddChar_eq_one_of_mem E _ _ W _ ((Ô E).mul_mem h_tr_mem h_dot_mem)
  rcases sq_eq_one_iff.1 h_sq with h1 | hm1
  · rw [h1, star_one]
  · rw [hm1, star_neg, star_one]

private lemma conjStarWeilData_finVac {E n : Type*} [Field E] [cE : CMType E]
    [HasPrimitiveRoot5040 E] [Fintype n]
    (W : WeilData E) (x : n → 𝔸f E) :
    @stdLattice.finVac E n _ _ W _ x =
      @stdLattice.finVac (WithPlaceEmbedding E (cE.conjBy starRingAut).toPlaceEmbedding) n
        _ _ (conjStarWeilData W) _ x := by
  let E' := WithPlaceEmbedding E (cE.conjBy starRingAut).toPlaceEmbedding
  let W' : WeilData E' := conjStarWeilData W
  let x' : n → 𝔸f E' := x
  by_cases hx : x ∈ stdLattice E n
  · have h1 : @stdLattice.finVac E n _ _ W _ x = @stdLattice.semichar E n _ _ W _ x := by
      unfold stdLattice.finVac; simp only [hx, ↓reduceIte]; rfl
    have hx' : x' ∈ stdLattice E' n := hx
    have h2 : @stdLattice.finVac E' n _ _ W' _ x' = @stdLattice.semichar E' n _ _ W' _ x' := by
      unfold stdLattice.finVac; simp only [hx', ↓reduceIte]; rfl
    have h3 : star (@stdLattice.semichar E n _ _ W _ x) = @stdLattice.semichar E' n _ _ W' _ x' :=
      conjStarWeilData_semichar W hx
    change @stdLattice.finVac E n _ _ W _ x = @stdLattice.finVac E' n _ _ W' _ x'
    rw [h1, h2]
    exact (semichar_star_eq_self W hx).symm.trans h3
  · have h1 : @stdLattice.finVac E n _ _ W _ x = 0 := by
      unfold stdLattice.finVac; simp only [hx, ↓reduceIte]
    have hx' : x' ∉ stdLattice E' n := hx
    have h2 : @stdLattice.finVac E' n _ _ W' _ x' = 0 := by
      unfold stdLattice.finVac; simp only [hx', ↓reduceIte]
    change @stdLattice.finVac E n _ _ W _ x = @stdLattice.finVac E' n _ _ W' _ x'
    rw [h1, h2]

/-- **Unconditional complex-conjugation (`starRingAut`) rank-1 jet conjugation for EVERY CM field
`E` with `[WeilData E]`:**
Constructs `W_bar := conjStarWeilData W` on
`E' := WithPlaceEmbedding E (CMType.conjBy starRingAut).toPlaceEmbedding`, a per-place scale
`t_bar w = (star (Φ w f₃) / √3) * star (s₀ w)` with `‖t_bar w‖ = ‖s₀ w‖`, and a nonzero scalar
multiple `F_bar = c • (stdSpace E' Unit).vacElem ∈ (stdSpace E' Unit).finitePart` conjugating
EVERY rank-1 finite translate `ϱ(finVec x) vacElem` under `starRingAut` with `b = 1`! -/
theorem exists_starRingAut_rankOne_conj {E : Type} [Field E] [cE : CMType E]
    [HasPrimitiveRoot5040 E] [W : WeilData E]
    (s₀ : InfinitePlace E → ℂ) :
    let E' := WithPlaceEmbedding E (cE.conjBy starRingAut).toPlaceEmbedding
    let W_bar : WeilData E' := conjStarWeilData W
    ∃ (t_bar : InfinitePlace E' → ℂ)
      (F_bar : @𝒮 E' _ _ W_bar Unit _ _ 1 (stdSpace E' Unit)),
      (∀ w : InfinitePlace E', ‖t_bar w‖ = ‖s₀ w‖) ∧
      (∀ w : InfinitePlace E', s₀ w ≠ 0 → t_bar w ≠ 0) ∧
      (letI := W_bar; F_bar ∈ (stdSpace E' Unit).finitePart) ∧
      (∀ x : Unit → 𝔸f E,
        @Space.IsJetConjugateToPi E _ _ W Unit _ _ 1 (stdSpace E Unit)
          E' _ _ W_bar (stdSpace E' Unit)
          ((starRingAut : ℂ ≃+* ℂ) : ℂ →+* ℂ) (placeEquivOfRingEquiv E starRingAut) s₀ t_bar
          ((stdSpace E Unit).ϱ (finVec x) (stdSpace E Unit).vacElem)
          (@Space.ϱ E' _ _ W_bar Unit _ _ 1 (stdSpace E' Unit) (@finVec E' _ _ W_bar Unit x) F_bar)) := by
  let E' := WithPlaceEmbedding E (cE.conjBy starRingAut).toPlaceEmbedding
  let W_bar : WeilData E' := conjStarWeilData W
  let f₃ : E := (exists_norm_three_of_hasPrimitiveRoot5040 (E := E)).choose
  have hf₃_ne : f₃ ≠ 0 := (exists_norm_three_of_hasPrimitiveRoot5040 (E := E)).choose_spec.1
  have hf₃_mul : f₃ * star f₃ = 3 :=
    (exists_norm_three_of_hasPrimitiveRoot5040 (E := E)).choose_spec.2
  have hΦ_f₃_ne (w : InfinitePlace E) : Φ w f₃ ≠ 0 :=
    (map_ne_zero (Φ w)).2 hf₃_ne
  have hnorm_f₃_sq (w : InfinitePlace E) : ‖Φ w f₃‖ ^ 2 = 3 := by
    have h1 : Φ w f₃ * starRingEnd ℂ (Φ w f₃) = (3 : ℂ) := by
      rw [← RCLike.star_def, ← map_star_complex, ← map_mul, hf₃_mul, map_ofNat]
    have h2 := congrArg Complex.re h1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re] at h2
    simpa using h2
  have hnorm_f₃ (w : InfinitePlace E) : ‖Φ w f₃‖ = Real.sqrt 3 := by
    rw [← Real.sqrt_sq (norm_nonneg _), hnorm_f₃_sq w]
  have hsqrt3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  let phase (w : InfinitePlace E) : ℂ := star (Φ w f₃) / (Real.sqrt 3 : ℂ)
  have hnorm_phase (w : InfinitePlace E) : ‖phase w‖ = 1 := by
    dsimp only [phase]
    rw [norm_div, norm_star, hnorm_f₃ w, Complex.norm_real,
      Real.norm_of_nonneg hsqrt3_pos.le, div_self hsqrt3_pos.ne']
  have hphase_mul_star (w : InfinitePlace E) : phase w * star (phase w) = 1 := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm_phase w]
    norm_num
  have hΦ'_eq (w : InfinitePlace E) (x : E) :
      @PlaceEmbedding.Φ E' _ (cE.conjBy starRingAut).toPlaceEmbedding w x = star (Φ w x) := by
    have h := cE.conjBy_Phi starRingAut w x
    rw [placeEquivOfRingEquiv_starRingAut] at h
    exact h.symm
  -- Adelic coordinate change `φ : (Unit → 𝔸 E') ≃ₜ+ (Unit → 𝔸 E)` sending
  -- `(x_∞, x_f) ↦ (fun w ↦ Φ w f₃⁻¹ * star (x_∞ w), algebraMap f₃⁻¹ * x_f)`.
  let φ : (Unit → 𝔸 E') ≃ₜ+ (Unit → 𝔸 E) :=
    { toFun := fun x i ↦
        let xf : 𝔸f E := (x i).2
        (fun w ↦ Φ w f₃⁻¹ * star ((x i).1 w), algebraMap E (𝔸f E) f₃⁻¹ * xf)
      invFun := fun x i ↦
        let xf : 𝔸f E := (x i).2
        (fun w : InfinitePlace E' ↦ star (@PlaceEmbedding.Φ E _ cE.toPlaceEmbedding w f₃) * star ((x i).1 w),
          ((algebraMap E (𝔸f E) f₃ * xf : 𝔸f E) : 𝔸f E'))
      left_inv := fun x ↦ funext fun i ↦ Prod.ext
        (funext fun w ↦ by
          dsimp only
          let wE : InfinitePlace E := w
          change star (Φ wE f₃) * star (Φ wE f₃⁻¹ * star ((x i).1 wE)) = (x i).1 wE
          rw [star_mul', star_star, ← mul_assoc, ← star_mul', ← map_mul, mul_inv_cancel₀ hf₃_ne,
            map_one, star_one, one_mul])
        (by
          dsimp only
          let xf : 𝔸f E := (x i).2
          change algebraMap E (𝔸f E) f₃ * (algebraMap E (𝔸f E) f₃⁻¹ * xf) = xf
          rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hf₃_ne, map_one, one_mul])
      right_inv := fun x ↦ funext fun i ↦ Prod.ext
        (funext fun w ↦ by
          dsimp only
          let wE : InfinitePlace E := w
          change Φ wE f₃⁻¹ * star (star (Φ wE f₃) * star ((x i).1 wE)) = (x i).1 wE
          rw [star_mul', star_star, star_star, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hf₃_ne,
            map_one, one_mul])
        (by
          dsimp only
          let xf : 𝔸f E := (x i).2
          change algebraMap E (𝔸f E) f₃⁻¹ * (algebraMap E (𝔸f E) f₃ * xf) = xf
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hf₃_ne, map_one, one_mul])
      map_add' := fun x y ↦ funext fun i ↦ Prod.ext
        (funext fun w ↦ by
          dsimp only
          change Φ w f₃⁻¹ * star ((x i).1 w + (y i).1 w) =
            Φ w f₃⁻¹ * star ((x i).1 w) + Φ w f₃⁻¹ * star ((y i).1 w)
          rw [star_add, mul_add])
        (by
          dsimp only
          let xf : 𝔸f E := (x i).2
          let yf : 𝔸f E := (y i).2
          change algebraMap E (𝔸f E) f₃⁻¹ * (xf + yf) =
            algebraMap E (𝔸f E) f₃⁻¹ * xf + algebraMap E (𝔸f E) f₃⁻¹ * yf
          rw [mul_add])
      continuous_toFun := continuous_pi fun i ↦ by
        dsimp only
        have hc1 : Continuous fun x : Unit → 𝔸 E' ↦
            fun w : InfinitePlace E ↦ Φ w f₃⁻¹ * star ((x i).1 w) :=
          continuous_pi fun w ↦ continuous_const.mul
            (continuous_star.comp ((continuous_apply w).comp (continuous_fst.comp (continuous_apply i))))
        have hc_snd : Continuous fun x : Unit → 𝔸 E' ↦ ((x i).2 : 𝔸f E) :=
          continuous_snd.comp (continuous_apply i)
        have hc2 : Continuous fun x : Unit → 𝔸 E' ↦
            (let xf : 𝔸f E := (x i).2; algebraMap E (𝔸f E) f₃⁻¹ * xf) :=
          continuous_const.mul hc_snd
        exact hc1.prodMk hc2
      continuous_invFun := continuous_pi fun i ↦ by
        dsimp only
        have hc1 : Continuous fun x : Unit → 𝔸 E ↦
            fun w : InfinitePlace E' ↦
              star (@PlaceEmbedding.Φ E _ cE.toPlaceEmbedding w f₃) * star ((x i).1 w) :=
          continuous_pi fun w ↦ continuous_const.mul
            (continuous_star.comp ((continuous_apply w).comp (continuous_fst.comp (continuous_apply i))))
        have hc_snd : Continuous fun x : Unit → 𝔸 E ↦ ((x i).2 : 𝔸f E) :=
          continuous_snd.comp (continuous_apply i)
        have hc2 : Continuous fun x : Unit → 𝔸 E ↦
            (let xf : 𝔸f E := (x i).2; ((algebraMap E (𝔸f E) f₃ * xf : 𝔸f E) : 𝔸f E')) :=
          continuous_const.mul hc_snd
        exact hc1.prodMk hc2 }
  let realEquiv : (InfinitePlace E' × Unit → ℂ) ≃ₜ+ (InfinitePlace E × Unit → ℂ) :=
    { toFun := fun y p ↦ phase p.1 * star (y p)
      invFun := fun y p ↦ phase p.1 * star (y p)
      left_inv := fun y ↦ funext fun p ↦ by
        change phase p.1 * star (phase p.1 * star (y p)) = y p
        rw [star_mul', star_star, ← mul_assoc, hphase_mul_star (p.1 : InfinitePlace E), one_mul]
      right_inv := fun y ↦ funext fun p ↦ by
        change phase p.1 * star (phase p.1 * star (y p)) = y p
        rw [star_mul', star_star, ← mul_assoc, hphase_mul_star (p.1 : InfinitePlace E), one_mul]
      map_add' := fun x y ↦ funext fun p ↦ by
        change phase p.1 * star (x p + y p) = phase p.1 * star (x p) + phase p.1 * star (y p)
        rw [star_add, mul_add]
      continuous_toFun := continuous_pi fun p ↦
        continuous_const.mul (continuous_star.comp (continuous_apply p))
      continuous_invFun := continuous_pi fun p ↦
        continuous_const.mul (continuous_star.comp (continuous_apply p)) }
  have h_im_bar (w : InfinitePlace E) :
      (@PlaceEmbedding.Φ E' _ (cE.conjBy starRingAut).toPlaceEmbedding w (@WeilData.j E' _ _ W_bar)).im =
        (Φ w W.j).im / 3 := by
    have hj_eq : @WeilData.j E' _ _ W_bar = ((-3 : E)⁻¹ * W.j : E) := rfl
    change (@PlaceEmbedding.Φ E' _ (cE.conjBy starRingAut).toPlaceEmbedding w
      ((-3 : E)⁻¹ * W.j : E)).im = (Φ w W.j).im / 3
    rw [hΦ'_eq w, map_mul, map_inv₀, map_neg, map_ofNat, Complex.star_def, Complex.conj_im]
    have h_real : (-(3 : ℂ))⁻¹ = ((-(1 / 3 : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [h_real, Complex.im_ofReal_mul]
    ring
  have h_adelicSum (y : (InfinitePlace E' × Unit → ℂ) × (Unit → 𝔸f E')) :
      (@adelicSum E _ _ W Unit _ _ 1).equiv (realEquiv y.1, y.2) =
        φ ((@adelicSum E' _ _ W_bar Unit _ _ 1).equiv y) := by
    funext i
    refine Prod.ext (funext fun w ↦ ?_) ?_
    · simp only [adelicSum, φ, realEquiv, ContinuousAddEquiv.coe_mk, AddEquiv.coe_mk,
        Equiv.coe_fn_mk, Prod.fst_mul, Pi.mul_apply, val_scaleIdele_fst]
      have h_rhs :
          ((@WeilData.scaleIdele E' _ _ W_bar).val.1 * fun w ↦ y.1 (w, i)) w =
            (((√(2 * Real.pi * (@PlaceEmbedding.Φ E' _ (cE.conjBy starRingAut).toPlaceEmbedding w
              (@WeilData.j E' _ _ W_bar)).im))⁻¹ : ℝ) : ℂ) * y.1 (w, i) := by
        let : WeilData E' := W_bar
        let w' : InfinitePlace E' := w
        change (WeilData.scaleIdele (E := E')).val.1 w' * y.1 (w', i) = _
        rw [val_scaleIdele_fst]
        simp only [Complex.ofReal_inv]
        rfl
      rw [h_rhs, h_im_bar w, star_mul', Complex.star_def, Complex.conj_ofReal]
      have h_sqrt : (Real.sqrt (2 * Real.pi * ((Φ w W.j).im / 3)))⁻¹ =
          Real.sqrt 3 * (Real.sqrt (2 * Real.pi * (Φ w W.j).im))⁻¹ := by
        have h_eq : 2 * Real.pi * ((Φ w W.j).im / 3) = (2 * Real.pi * (Φ w W.j).im) / 3 := by ring
        rw [h_eq, Real.sqrt_div (by positivity [W.im_pos w]), inv_div, div_eq_mul_inv]
      have h_inv_f₃ : Φ w f₃⁻¹ = star (Φ w f₃) / (3 : ℂ) := by
        have h1 : Φ w f₃ * star (Φ w f₃) = (3 : ℂ) := by
          rw [← map_star_complex, ← map_mul, hf₃_mul, map_ofNat]
        apply mul_left_cancel₀ (hΦ_f₃_ne w)
        rw [← map_mul, mul_inv_cancel₀ hf₃_ne, map_one, mul_div_assoc', h1, div_self (by norm_num)]
      rw [h_sqrt, Complex.ofReal_mul, Complex.ofReal_inv, h_inv_f₃]
      dsimp only [phase]
      have h3_sq : (3 : ℂ) = (Real.sqrt 3 : ℂ) ^ 2 := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      have hsqrt3_ne : (Real.sqrt 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hsqrt3_pos.ne'
      set S : ℂ := (Real.sqrt (2 * Real.pi * (Φ w W.j).im) : ℂ)⁻¹
      rw [h3_sq]
      field_simp [hsqrt3_ne]
      ring_nf
      rfl
    · simp only [adelicSum, φ, ContinuousAddEquiv.coe_mk, AddEquiv.coe_mk,
        Equiv.coe_fn_mk, Prod.snd_mul, val_scaleIdele_snd]
      let y₂ : 𝔸f E := y.2 i
      change W.α.val * y₂ = algebraMap E (𝔸f E) f₃⁻¹ * ((algebraMap E (𝔸f E) f₃ * W.α.val) * y₂)
      rw [← mul_assoc, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hf₃_ne, map_one, one_mul]
  have hβ_real (x y : InfinitePlace E' × Unit → ℂ) :
      starRingEnd ℂ ((realHeisenberg (realSigns E (1 : Unit → ℤˣ))).β (realEquiv x) (realEquiv y)) =
        (realHeisenberg (realSigns E' (1 : Unit → ℤˣ))).β x y := by
    have h_dot (u v : InfinitePlace E' × Unit → ℂ) :
        star (realEquiv v) ⬝ᵥ signMatrix (realSigns E (1 : Unit → ℤˣ)) *ᵥ realEquiv u =
          star (star v ⬝ᵥ signMatrix (realSigns E' (1 : Unit → ℤˣ)) *ᵥ u) := by
      simp only [dotProduct, signMatrix, mulVec_diagonal, Pi.star_apply, realEquiv,
        ContinuousAddEquiv.coe_mk, AddEquiv.coe_mk, Equiv.coe_fn_mk, star_mul', star_star,
        realSigns, Pi.one_apply, Units.val_one, Int.cast_one, one_mul, star_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      calc star (phase p.1) * v p * (phase p.1 * star (u p))
          = (phase p.1 * star (phase p.1)) * (v p * star (u p)) := by ring
        _ = v p * star (u p) := by rw [hphase_mul_star (p.1 : InfinitePlace E), one_mul]
    simp only [realHeisenberg, h_dot]
    change starRingEnd ℂ (Complex.exp _) = Complex.exp _
    rw [← Complex.exp_conj]
    refine congrArg Complex.exp ?_
    simp only [map_div₀, map_sub, Complex.star_def, starRingEnd_self_apply, map_ofNat]
  have hvac_real (x : InfinitePlace E' × Unit → ℂ) :
      realVac (realEquiv x) = realVac x := by
    refine congrArg (fun z : ℂ ↦ Complex.exp (-z / 2)) (Finset.sum_congr rfl fun p _ ↦ ?_)
    simp only [Pi.star_apply, realEquiv, ContinuousAddEquiv.coe_mk, AddEquiv.coe_mk,
      Equiv.coe_fn_mk, star_mul', star_star]
    calc star (phase p.1) * x p * (phase p.1 * star (x p))
        = (phase p.1 * star (phase p.1)) * (star (x p) * x p) := by ring
      _ = star (x p) * x p := by rw [hphase_mul_star (p.1 : InfinitePlace E), one_mul]
  have hβ_phi (x y : Unit → 𝔸 E') :
      starRingEnd ℂ ((@adelicHeisenberg E _ _ W Unit _ _ 1).β (φ x) (φ y)) =
        (@adelicHeisenberg E' _ _ W_bar Unit _ _ 1).β x y := by
    obtain ⟨x', rfl⟩ := (@adelicSum E' _ _ W_bar Unit _ _ 1).equiv.surjective x
    obtain ⟨y', rfl⟩ := (@adelicSum E' _ _ W_bar Unit _ _ 1).equiv.surjective y
    rw [← h_adelicSum, ← h_adelicSum,
      OrthogonalSum.beta_equiv (@adelicSum E _ _ W Unit _ _ 1),
      OrthogonalSum.beta_equiv (@adelicSum E' _ _ W_bar Unit _ _ 1), map_mul, hβ_real]
    exact congrArg (_ * ·) (conjStarWeilData_selfDualAddChar W _)
  have hvac_phi (x : Unit → 𝔸 E') :
      @vacuumFn E _ _ W Unit _ (φ x) = @vacuumFn E' _ _ W_bar Unit _ x := by
    obtain ⟨x', rfl⟩ := (@adelicSum E' _ _ W_bar Unit _ _ 1).equiv.surjective x
    rw [← h_adelicSum,
      OrthogonalSum.vac_equiv (@adelicSum E _ _ W Unit _ _ 1),
      OrthogonalSum.vac_equiv (@adelicSum E' _ _ W_bar Unit _ _ 1), hvac_real]
    exact congrArg (realVac x'.1 * ·) (conjStarWeilData_finVac W x'.2)
  have h_realVac_star (u : InfinitePlace E × Unit → ℂ) : starRingEnd ℂ (realVac u) = realVac u := by
    have h_dot : starRingEnd ℂ (star u ⬝ᵥ u) = star u ⬝ᵥ u := by
      simp only [dotProduct, Pi.star_apply, map_sum, map_mul, Complex.star_def,
        starRingEnd_self_apply, mul_comm]
    rw [realVac, ← Complex.exp_conj, map_div₀, map_neg, h_dot, map_ofNat]
  have hstar_vac (x : Unit → 𝔸 E') :
      star (@vacuumFn E' _ _ W_bar Unit _ x) = @vacuumFn E' _ _ W_bar Unit _ x := by
    rw [← hvac_phi x]
    obtain ⟨x', rfl⟩ := (@adelicSum E' _ _ W_bar Unit _ _ 1).equiv.surjective x
    rw [← h_adelicSum, OrthogonalSum.vac_equiv (@adelicSum E _ _ W Unit _ _ 1), star_mul']
    change starRingEnd ℂ (realVac (realEquiv x'.1)) * star (@stdLattice.finVac E Unit _ _ W _ x'.2) =
      realVac (realEquiv x'.1) * @stdLattice.finVac E Unit _ _ W _ x'.2
    rw [h_realVac_star]
    refine congrArg (realVac (realEquiv x'.1) * ·) ?_
    let yE : Unit → 𝔸f E := x'.2
    change star (@stdLattice.finVac E Unit _ _ W _ yE) = @stdLattice.finVac E Unit _ _ W _ yE
    unfold stdLattice.finVac
    by_cases hx : yE ∈ stdLattice E Unit
    · simp only [hx, ↓reduceIte]
      exact semichar_star_eq_self W hx
    · simp only [hx, ↓reduceIte, star_zero]
  let V : Space E Unit 1 := stdSpace E Unit
  let V' : Space E' Unit 1 := stdSpace E' Unit
  let T : @𝒮 E _ _ W Unit _ _ 1 V →SL[starRingEnd ℂ] @𝒮 E' _ _ W_bar Unit _ _ 1 V' :=
    IsVacuum.transport
      (H := @adelicHeisenberg E _ _ W Unit _ _ 1) (H' := @adelicHeisenberg E' _ _ W_bar Unit _ _ 1)
      (μ := @vacuumMeasure E _ _ W Unit _ _) (μ' := @vacuumMeasure E' _ _ W_bar Unit _ _)
      (e := @vacuumFn E _ _ W Unit _) (e' := @vacuumFn E' _ _ W_bar Unit _)
      (he := @isVacuum_vacuumFn E _ _ W Unit _ _ 1) (he' := @isVacuum_vacuumFn E' _ _ W_bar Unit _ _ 1)
      (σ := starRingEnd ℂ) (φ := φ) hβ_phi hvac_phi
  have hβ_phi_symm (x y : Unit → 𝔸 E) :
      starRingEnd ℂ ((@adelicHeisenberg E' _ _ W_bar Unit _ _ 1).β (φ.symm x) (φ.symm y)) =
        (@adelicHeisenberg E _ _ W Unit _ _ 1).β x y := by
    have h := congrArg (starRingEnd ℂ) (hβ_phi (φ.symm x) (φ.symm y))
    simpa only [φ.apply_symm_apply, starRingEnd_self_apply] using h.symm
  have hvac_phi_symm (x : Unit → 𝔸 E) :
      @vacuumFn E' _ _ W_bar Unit _ (φ.symm x) = @vacuumFn E _ _ W Unit _ x := by
    simpa only [φ.apply_symm_apply] using (hvac_phi (φ.symm x)).symm
  let T_inv : @𝒮 E' _ _ W_bar Unit _ _ 1 V' →SL[starRingEnd ℂ] @𝒮 E _ _ W Unit _ _ 1 V :=
    IsVacuum.transport
      (H := @adelicHeisenberg E' _ _ W_bar Unit _ _ 1) (H' := @adelicHeisenberg E _ _ W Unit _ _ 1)
      (μ := @vacuumMeasure E' _ _ W_bar Unit _ _) (μ' := @vacuumMeasure E _ _ W Unit _ _)
      (e := @vacuumFn E' _ _ W_bar Unit _) (e' := @vacuumFn E _ _ W Unit _)
      (he := @isVacuum_vacuumFn E' _ _ W_bar Unit _ _ 1) (he' := @isVacuum_vacuumFn E _ _ W Unit _ _ 1)
      (σ := starRingEnd ℂ) (φ := φ.symm) hβ_phi_symm hvac_phi_symm
  have hT_right_inv (g : @𝒮 E' _ _ W_bar Unit _ _ 1 V') : T (T_inv g) = g := by
    refine IsVacuum.ext fun x ↦ ?_
    change star (star (g.1 (φ.symm (φ x)))) = g.1 x
    rw [φ.symm_apply_apply, star_star]
  have hT_rho (y : Unit → 𝔸 E') (f : @𝒮 E _ _ W Unit _ _ 1 V) :
      T (@Space.ϱ E _ _ W Unit _ _ 1 V (φ y) f) =
        @Space.ϱ E' _ _ W_bar Unit _ _ 1 V' y (T f) := by
    refine IsVacuum.ext fun z ↦ ?_
    let : WeilData E' := W_bar
    let fM : Model (adelicHeisenberg E (1 : Unit → ℤˣ)) := f
    let TfM : Model (adelicHeisenberg E' (1 : Unit → ℤˣ)) := T f
    change starRingEnd ℂ ((IsVacuum.heisenbergOp (H := adelicHeisenberg E 1)
        (he := isVacuum_vacuumFn (E := E) (n := Unit) (s := 1)) (φ y) fM).1 (φ z)) =
      (IsVacuum.heisenbergOp (H := adelicHeisenberg E' 1)
        (he := isVacuum_vacuumFn (E := E') (n := Unit) (s := 1)) y TfM).1 z
    rw [IsVacuum.heisenbergOp_apply, IsVacuum.heisenbergOp_apply, map_mul, ← map_sub, hβ_phi]
    rfl
  have hT_finVec (x : Unit → 𝔸f E) (f : @𝒮 E _ _ W Unit _ _ 1 V) :
      T (@Space.ϱ E _ _ W Unit _ _ 1 V (@finVec E _ _ W Unit x) f) =
        @Space.ϱ E' _ _ W_bar Unit _ _ 1 V' (@finVec E' _ _ W_bar Unit x) (T f) := by
    have h_fv : φ (@finVec E' _ _ W_bar Unit x) = @finVec E _ _ W Unit x := by
      have h0 := h_adelicSum (0, x)
      have h_eq1 : (@adelicSum E _ _ W Unit _ _ 1).equiv (realEquiv 0, x) =
          @finVec E _ _ W Unit x := by
        rw [map_zero]
        funext i
        refine Prod.ext (funext fun w ↦ by simp [adelicSum, finVec]) (by simp [adelicSum, finVec, val_scaleIdele_snd])
      have h_eq2 : (@adelicSum E' _ _ W_bar Unit _ _ 1).equiv (0, x) =
          @finVec E' _ _ W_bar Unit x := by
        funext i
        refine Prod.ext (funext fun w ↦ by simp [adelicSum, finVec])
          (by simp [adelicSum, finVec, @val_scaleIdele_snd E' _ _ W_bar])
      rw [h_eq1, h_eq2] at h0
      exact h0.symm
    rw [← h_fv, hT_rho]
  have hT_vacElem : T (@Space.vacElem E _ _ W Unit _ _ 1 V) =
      @Space.vacElem E' _ _ W_bar Unit _ _ 1 V' := by
    refine IsVacuum.ext fun x ↦ ?_
    change star (@vacuumFn E _ _ W Unit _ (φ x)) = @vacuumFn E' _ _ W_bar Unit _ x
    rw [hvac_phi x, hstar_vac x]
  let realMap : Model (realHeisenberg (realSigns E (1 : Unit → ℤˣ))) →SL[starRingEnd ℂ]
      Model (realHeisenberg (realSigns E' (1 : Unit → ℤˣ))) :=
    IsVacuum.transport hβ_real hvac_real
  have hT_integrated (v : Model (realHeisenberg (realSigns E (1 : Unit → ℤˣ))))
      (f : @𝒮 E _ _ W Unit _ _ 1 V) :
      T (@Space.integrated E _ _ W Unit _ _ 1 V v f) =
        @Space.integrated E' _ _ W_bar Unit _ _ 1 V' (realMap v) (T f) := by
    refine IsVacuum.ext fun x ↦ ?_
    have hL : (T (@Space.integrated E _ _ W Unit _ _ 1 V v f)).1 x =
        starRingEnd ℂ (∫ y : InfinitePlace E × Unit → ℂ,
          v y * (@Space.ϱ E _ _ W Unit _ _ 1 V
            ((@adelicSum E _ _ W Unit _ _ 1).equiv (y, 0)) f).1 (φ x)
          ∂(normalizedVolume (InfinitePlace E × Unit))) := by
      change starRingEnd ℂ (valueAt (φ x) (V.integrated v f)) = _
      exact congrArg (starRingEnd ℂ)
        (Rep.map_integrated_eq_integral (R := V.heisenbergRep.left (adelicSum E 1))
          (T := valueAt (φ x)) v f)
    have hR : (@Space.integrated E' _ _ W_bar Unit _ _ 1 V' (realMap v) (T f)).1 x =
        ∫ y : InfinitePlace E' × Unit → ℂ,
          starRingEnd ℂ (v (realEquiv y)) * (@Space.ϱ E' _ _ W_bar Unit _ _ 1 V'
            ((@adelicSum E' _ _ W_bar Unit _ _ 1).equiv (y, 0)) (T f)).1 x
          ∂(normalizedVolume (InfinitePlace E' × Unit)) := by
      let : WeilData E' := W_bar
      change valueAt x (V'.integrated (realMap v) (T f)) = _
      exact Rep.map_integrated_eq_integral (R := V'.heisenbergRep.left (adelicSum E' 1))
        (T := valueAt x) (realMap v) (T f)
    rw [hL, hR,
      (map_integral_and_map_vacuum (realHeisenberg (realSigns E 1))
        (realHeisenberg (realSigns E' 1)) (σ := starRingEnd ℂ) hvac_real).1]
    refine MeasureTheory.integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [map_mul]
    have h_sum : (@adelicSum E _ _ W Unit _ _ 1).equiv (realEquiv y, (0 : Unit → 𝔸f E)) =
        φ ((@adelicSum E' _ _ W_bar Unit _ _ 1).equiv (y, (0 : Unit → 𝔸f E'))) := h_adelicSum (y, 0)
    have h_step :
        starRingEnd ℂ ((@Space.ϱ E _ _ W Unit _ _ 1 V
            ((@adelicSum E _ _ W Unit _ _ 1).equiv (realEquiv y, 0)) f).1 (φ x)) =
          (@Space.ϱ E' _ _ W_bar Unit _ _ 1 V'
            ((@adelicSum E' _ _ W_bar Unit _ _ 1).equiv (y, 0)) (T f)).1 x := by
      calc starRingEnd ℂ ((@Space.ϱ E _ _ W Unit _ _ 1 V
              ((@adelicSum E _ _ W Unit _ _ 1).equiv (realEquiv y, 0)) f).1 (φ x))
          = (T (@Space.ϱ E _ _ W Unit _ _ 1 V
              (φ ((@adelicSum E' _ _ W_bar Unit _ _ 1).equiv (y, 0))) f)).1 x := by
              rw [h_sum]; rfl
        _ = (@Space.ϱ E' _ _ W_bar Unit _ _ 1 V'
              ((@adelicSum E' _ _ W_bar Unit _ _ 1).equiv (y, 0)) (T f)).1 x :=
              congrArg (fun g : @𝒮 E' _ _ W_bar Unit _ _ 1 V' ↦ g.1 x)
                (hT_rho ((@adelicSum E' _ _ W_bar Unit _ _ 1).equiv (y, 0)) f)
    exact congrArg (starRingEnd ℂ (v (realEquiv y)) * ·) h_step
  have hrealMap_poly (α : InfinitePlace E × Unit →₀ ℕ) :
      realMap (polyVector (realSigns E (1 : Unit → ℤˣ)) (monomial α 1)) =
        (α.prod fun p k ↦ phase p.1 ^ k) •
          polyVector (realSigns E' (1 : Unit → ℤˣ)) (monomial (α : InfinitePlace E' × Unit →₀ ℕ) 1) := by
    refine IsVacuum.ext fun y ↦ ?_
    let α' : InfinitePlace E' × Unit →₀ ℕ := α
    change starRingEnd ℂ (polyVector (realSigns E 1) (monomial α 1) (realEquiv y)) =
      (α.prod fun p k ↦ phase p.1 ^ k) * polyVector (realSigns E' 1) (monomial α' 1) y
    simp only [polyVector_apply, eval_monomial, one_mul, hvac_real, map_mul, map_finsuppProd,
      map_pow]
    have h_vac_star : starRingEnd ℂ (realVac y) = realVac y := h_realVac_star y
    have h_hol (p : InfinitePlace E × Unit) :
        starRingEnd ℂ (holomorphicCoord (realSigns E (1 : Unit → ℤˣ)) (realEquiv y) p) =
          phase p.1 * holomorphicCoord (realSigns E' (1 : Unit → ℤˣ)) y p := by
      have h1 : holomorphicCoord (realSigns E (1 : Unit → ℤˣ)) (realEquiv y) p =
          star (realEquiv y p) := by
        rw [holomorphicCoord_eq]
        change (if (1 : ℤˣ) = 1 then star (realEquiv y p) else realEquiv y p) = _
        simp
      have h2 : holomorphicCoord (realSigns E' (1 : Unit → ℤˣ)) y p = star (y p) := by
        rw [holomorphicCoord_eq]
        change (if (1 : ℤˣ) = 1 then star (y p) else y p) = _
        simp
      rw [h1, h2]
      change starRingEnd ℂ (star (phase p.1 * star (y p))) = phase p.1 * star (y p)
      rw [← RCLike.star_def, star_star]
    simp_rw [h_hol, h_vac_star]
    change (α.prod fun p k ↦ (phase p.1 * holomorphicCoord (realSigns E' 1) y p) ^ k) * realVac y =
      (α.prod fun p k ↦ phase p.1 ^ k) *
        ((α.prod fun p k ↦ holomorphicCoord (realSigns E' 1) y p ^ k) * realVac y)
    simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib]
    ring
  -- Theta-functional comparison via `V.isThetaFunctional_rawTheta.eq_smul`.
  let ℓ : @𝒮 E _ _ W Unit _ _ 1 V →L[ℂ] ℂ :=
    { toFun := fun f ↦ starRingEnd ℂ (@Space.rawTheta E' _ _ W_bar Unit _ _ 1 V' (T f))
      map_add' := fun f g ↦ by simp
      map_smul' := fun c f ↦ by
        change starRingEnd ℂ (@Space.rawTheta E' _ _ W_bar Unit _ _ 1 V' (T (c • f))) =
          c * starRingEnd ℂ (@Space.rawTheta E' _ _ W_bar Unit _ _ 1 V' (T f))
        rw [T.map_smulₛₗ, ContinuousLinearMap.map_smul, smul_eq_mul, map_mul, starRingEnd_self_apply]
      cont := Complex.conjCLE.continuous.comp
        ((@Space.rawTheta E' _ _ W_bar Unit _ _ 1 V').continuous.comp T.continuous) }
  have hℓ_rat : V.IsRatInvariant ℓ := by
    rintro _ ⟨γ, rfl⟩ f
    let γ' : Unit → E' := f₃ • γ
    have h_vec : V.vecAtPoint γ = φ (V'.vecAtPoint γ') := by
      have hV_pt (δ : Unit → E) : V.vecAtPoint δ = toAdele (E := E) ∘ δ := by
        funext i; simp [V, Space.vecAtPoint, stdSpace]
      have hV'_pt (δ : Unit → E') : V'.vecAtPoint δ = toAdele (E := E') ∘ δ := by
        funext i; simp [V', Space.vecAtPoint, stdSpace]
      rw [hV_pt, hV'_pt]
      funext i
      refine Prod.ext (funext fun w ↦ ?_) ?_
      · change Φ w (γ i) = Φ w f₃⁻¹ * star (@PlaceEmbedding.Φ E' _ (cE.conjBy starRingAut).toPlaceEmbedding w (f₃ * γ i))
        rw [hΦ'_eq w, star_star, ← map_mul, ← mul_assoc, inv_mul_cancel₀ hf₃_ne, one_mul]
      · change algebraMap E (𝔸f E) (γ i) = algebraMap E (𝔸f E) f₃⁻¹ * algebraMap E (𝔸f E) (f₃ * γ i)
        rw [← map_mul, ← mul_assoc, inv_mul_cancel₀ hf₃_ne, one_mul]
    let fS : @𝒮 E _ _ W Unit _ _ 1 V := f
    change starRingEnd ℂ (@Space.rawTheta E' _ _ W_bar Unit _ _ 1 V' (T (V.ϱ (V.vecAtPoint γ) fS))) =
      starRingEnd ℂ (@Space.rawTheta E' _ _ W_bar Unit _ _ 1 V' (T fS))
    rw [h_vec, hT_rho]
    have hrat_at := (@Space.isThetaFunctional_rawTheta E' _ _ W_bar Unit _ _ 1 V').isRatInvariant
      (V'.vecAtPoint γ') ⟨γ', rfl⟩ (T fS)
    exact congrArg (starRingEnd ℂ) hrat_at
  obtain ⟨c, hc_eq⟩ := V.isThetaFunctional_rawTheta.eq_smul hℓ_rat
  have hc_ne : c ≠ 0 := by
    intro h0
    have hℓ_zero : ∀ f : @𝒮 E _ _ W Unit _ _ 1 V, ℓ f = 0 := fun f ↦ by
      have := congrArg (fun φ : Model (adelicHeisenberg E (1 : Unit → ℤˣ)) →L[ℂ] ℂ ↦ φ f) hc_eq
      rw [h0] at this
      exact this.trans (zero_mul _)
    have hθ'_zero : ∀ g : @𝒮 E' _ _ W_bar Unit _ _ 1 V',
        @Space.rawTheta E' _ _ W_bar Unit _ _ 1 V' g = 0 := fun g ↦ by
      have h := hℓ_zero (T_inv g)
      change starRingEnd ℂ (@Space.rawTheta E' _ _ W_bar Unit _ _ 1 V' (T (T_inv g))) = 0 at h
      rw [hT_right_inv g] at h
      exact (map_eq_zero (starRingEnd ℂ)).1 h
    have hv_zero : @Space.vacElem E' _ _ W_bar Unit _ _ 1 V' = 0 :=
      (@Space.isThetaFunctional_rawTheta E' _ _ W_bar Unit _ _ 1 V').injective_apply_heisenbergOp
        (funext fun y ↦ (hθ'_zero _).trans (hθ'_zero _).symm)
    let : WeilData E' := W_bar
    have h1 := V'.dataInner_vacElem_vacElem
    rw [hv_zero, map_zero] at h1
    exact zero_ne_one h1
  have hθ_eq (f : @𝒮 E _ _ W Unit _ _ 1 V) :
      starRingEnd ℂ (V.θ f) =
        (starRingEnd ℂ c)⁻¹ * @Space.θ E' _ _ W_bar Unit _ _ 1 V' (T f) := by
    have h := congrArg (fun φ : @𝒮 E _ _ W Unit _ _ 1 V →L[ℂ] ℂ ↦ φ f) hc_eq
    change starRingEnd ℂ (@Space.rawTheta E' _ _ W_bar Unit _ _ 1 V' (T f)) = c * V.rawTheta f at h
    have h' := congrArg (starRingEnd ℂ) h
    rw [starRingEnd_self_apply, map_mul] at h'
    have hsc_ne : starRingEnd ℂ c ≠ 0 := (map_ne_zero (starRingEnd ℂ)).2 hc_ne
    rw [V.theta_eq_rawTheta, @Space.theta_eq_rawTheta E' _ _ W_bar Unit _ _ 1 V', h']
    field_simp [hsc_ne]
  let t_bar : InfinitePlace E' → ℂ := fun w ↦ phase w * starRingEnd ℂ (s₀ w)
  let F_bar : @𝒮 E' _ _ W_bar Unit _ _ 1 V' :=
    (starRingEnd ℂ c)⁻¹ • @Space.vacElem E' _ _ W_bar Unit _ _ 1 V'
  refine ⟨t_bar, F_bar, fun w ↦ by simp [t_bar, hnorm_phase w],
    fun w hw ↦ mul_ne_zero (norm_pos_iff.1 (by rw [hnorm_phase w]; exact one_pos))
      ((map_ne_zero (starRingEnd ℂ)).2 hw),
    (@Space.finitePart E' _ _ W_bar Unit _ _ 1 V').smul_mem _
      (@Space.vacElem_mem_finitePart E' _ _ W_bar Unit _ _ 1 V'),
    fun x ↦ ?_⟩
  let : WeilData E' := W_bar
  change (V.jetSeriesPi s₀ (V.ϱ (finVec x) V.vacElem)).map (starRingEnd ℂ) =
    (V'.jetSeriesPi t_bar (V'.ϱ (finVec x) F_bar)).rename
      (Prod.map (placeEquivOfRingEquiv E starRingAut).symm id)
  have h_id_ren : Prod.map (placeEquivOfRingEquiv E starRingAut).symm (id : Unit → Unit) = id := by
    ext p; simp [placeEquivOfRingEquiv_starRingAut]
  rw [h_id_ren, MvPowerSeries.rename_id]
  change (V.jetSeriesPi s₀ (V.ϱ (finVec x) V.vacElem)).map (starRingEnd ℂ) =
    V'.jetSeriesPi t_bar (V'.ϱ (finVec x) F_bar)
  ext α
  rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_apply]
  change starRingEnd ℂ (((α.prod fun p k ↦ s₀ p.1 ^ k) / α.prod fun _ k ↦ (Nat.factorial k : ℂ)) *
      V.θ (V.integrated (polyVector (realSigns E 1) (monomial α 1)) (V.ϱ (finVec x) V.vacElem))) =
    ((α.prod fun p k ↦ (phase p.1 * starRingEnd ℂ (s₀ p.1)) ^ k) /
      α.prod fun _ k ↦ (Nat.factorial k : ℂ)) *
      V'.θ (V'.integrated (polyVector (realSigns E' 1) (monomial α 1)) (V'.ϱ (finVec x) F_bar))
  rw [map_mul, map_div₀, map_finsuppProd, map_finsuppProd, hθ_eq, hT_integrated, hrealMap_poly,
    hT_finVec, hT_vacElem]
  have h_fact_conj : (α.prod fun _ k ↦ starRingEnd ℂ (Nat.factorial k : ℂ)) =
      α.prod fun _ k ↦ (Nat.factorial k : ℂ) := by
    simp [Finsupp.prod]
  have h_prod_t : (α.prod fun p k ↦ (phase p.1 * starRingEnd ℂ (s₀ p.1)) ^ k) =
      (α.prod fun p k ↦ phase p.1 ^ k) * (α.prod fun p k ↦ starRingEnd ℂ (s₀ p.1 ^ k)) := by
    simp [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, map_pow]
  rw [h_fact_conj, h_prod_t]
  dsimp only [F_bar]
  simp only [map_smul, _root_.smul_apply, smul_eq_mul]
  ring

end StarRingAutConjugation

/-! ## §6. Non-vacuous Milne §4 → Milne §3 Cocycle Reductions for `RawOneSidedCMThetaConjugation` & `HasOneSidedConjugateDatum` -/

section RawOneSidedReduction

open scoped Classical

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- **Leg-1 principal bottom-CM-type coset transition** for `σ₀ : ℂ ≃+* ℂ` on `P.E s`:
bundles the bottom-field norm pair `(π₀ : P.Fˣ, b₀ : (𝔸f P.F)ˣ)`, stage principal correction
`q₀ : (P.E s)ˣ`, target `W₀ : WeilData E₀`, nonzero scale `t₀ : InfinitePlace E₀ → ℂ`, rank-1
`semichar` compatibility, and rank-1 vacuum-translate jet conjugation `IsRankOneVacuumJetConj`.
Both `him₀` (`im_pos_of_principalStageFrame`) and `hsd₀` (`selfDualAddChar_eq_of_principalStageFrame`)
are automatic consequences and are NOT required as hypotheses. -/
def IsPrincipalCosetTransition
    (P : Parameters k) (s : ℕ) (s₀ : P.Φ s → ℂ)
    (σ₀ : ℂ ≃+* ℂ) (π₀ : P.Fˣ) (b₀ : (𝔸f P.F)ˣ) (q₀ : (P.E s)ˣ)
    (W₀ : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding))
    (t₀ : InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding) → ℂ) :
    Prop :=
  let E₀ := WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding
  b₀.val * star b₀.val =
    finAdeleIncl ℚ P.F (ERH.IntrinsicWeil.cyclotomicUnit σ₀).val.val *
      algebraMap P.F (𝔸f P.F) π₀.val ∧
  (show P.E s from @WeilData.j E₀ _ _ W₀) * (q₀.val * star q₀.val) =
    (algebraMap P.F (P.E s) π₀.val)⁻¹ * algebraMap P.F (P.E s) P.j₀ ∧
  (show (𝔸f (P.E s))ˣ from @WeilData.α E₀ _ _ W₀) =
    principalIdele q₀ * Units.map (finAdeleIncl P.F (P.E s)).toMonoidHom b₀ * P.α s ∧
  (∀ z : 𝔸f (P.E s), z ∈ Ô (P.E s) →
    σ₀ (stdLattice.semichar (E := P.E s) (fun _ : Unit ↦ z)) =
      @stdLattice.semichar E₀ Unit _ _ W₀ _ (fun _ : Unit ↦ z)) ∧
  (∀ w : InfinitePlace E₀, t₀ w ≠ 0) ∧
  @ERH.IntrinsicWeil.IsRankOneVacuumJetConj k _ _ _ P s s₀ σ₀
    (CMType.conjBy σ₀).toPlaceEmbedding.Φ (CMType.conjBy σ₀).toPlaceEmbedding.mk_Φ
    (placeEquivOfRingEquiv (P.E s) σ₀) W₀ t₀

/-- **Unconditional Leg-1 principal coset transition for the identity coset `σ₀ = 1`.** -/
theorem exists_principalCosetTransition_one
    (P : Parameters k) (s : ℕ) {s₀ : P.Φ s → ℂ} (hs₀ : ∀ τ : P.Φ s, s₀ τ ≠ 0) :
    ∃ (π₀ : P.Fˣ) (b₀ : (𝔸f P.F)ˣ) (q₀ : (P.E s)ˣ)
      (W₀ : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy (1 : ℂ ≃+* ℂ)).toPlaceEmbedding))
      (t₀ : InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy (1 : ℂ ≃+* ℂ)).toPlaceEmbedding) → ℂ),
      IsPrincipalCosetTransition P s s₀ 1 π₀ b₀ q₀ W₀ t₀ := by
  have hpe1 : (CMType.conjBy (E := P.E s) (1 : ℂ ≃+* ℂ)).toPlaceEmbedding =
      (P.instCMTypeE s).toPlaceEmbedding := conjBy_one
  have he1 : placeEquivOfRingEquiv (P.E s) (1 : ℂ ≃+* ℂ) = Equiv.refl (P.Φ s) :=
    Equiv.ext fun v ↦ by
      change InfinitePlace.mk ((RingHom.id ℂ).comp (New.Φ v)) = v
      simp
  suffices h_aux :
      ∀ (pe : PlaceEmbedding (P.E s)), pe = (P.instCMTypeE s).toPlaceEmbedding →
        let E₀ := WithPlaceEmbedding (P.E s) pe
        ∃ (π₀ : P.Fˣ) (b₀ : (𝔸f P.F)ˣ) (q₀ : (P.E s)ˣ)
          (W₀ : WeilData E₀) (t₀ : InfinitePlace E₀ → ℂ),
          b₀.val * star b₀.val =
            finAdeleIncl ℚ P.F (ERH.IntrinsicWeil.cyclotomicUnit (1 : ℂ ≃+* ℂ)).val.val *
              algebraMap P.F (𝔸f P.F) π₀.val ∧
          (show P.E s from @WeilData.j E₀ _ _ W₀) * (q₀.val * star q₀.val) =
            (algebraMap P.F (P.E s) π₀.val)⁻¹ * algebraMap P.F (P.E s) P.j₀ ∧
          (show (𝔸f (P.E s))ˣ from @WeilData.α E₀ _ _ W₀) =
            principalIdele q₀ * Units.map (finAdeleIncl P.F (P.E s)).toMonoidHom b₀ * P.α s ∧
          (∀ z : 𝔸f (P.E s), z ∈ Ô (P.E s) →
            (1 : ℂ ≃+* ℂ) (stdLattice.semichar (E := P.E s) (fun _ : Unit ↦ z)) =
              @stdLattice.semichar E₀ Unit _ _ W₀ _ (fun _ : Unit ↦ z)) ∧
          (∀ w : InfinitePlace E₀, t₀ w ≠ 0) ∧
          @ERH.IntrinsicWeil.IsRankOneVacuumJetConj k _ _ _ P s s₀ 1
            pe.Φ pe.mk_Φ (placeEquivOfRingEquiv (P.E s) 1) W₀ t₀ from
    h_aux (CMType.conjBy (E := P.E s) (1 : ℂ ≃+* ℂ)).toPlaceEmbedding hpe1
  rintro _ rfl
  let W_E : WeilData (P.E s) := inferInstance
  let : WeilData (WithPlaceEmbedding (P.E s) (P.instCMTypeE s).toPlaceEmbedding) := W_E
  refine ⟨1, 1, 1, W_E, s₀, ?_, ?_, ?_, fun _ _ ↦ rfl, hs₀,
    (stdSpace (P.E s) Unit).vacElem, Space.vacElem_mem_finitePart, fun x ↦ ?_⟩
  · rw [cyclotomicUnit_one]
    simp
  · change (WeilData.j : P.E s) * (1 * star (1 : P.E s)) =
      (algebraMap P.F (P.E s) 1)⁻¹ * algebraMap P.F (P.E s) P.j₀
    simp [Parameters.weilData_j_eq]
  · change (WeilData.α : (𝔸f (P.E s))ˣ) =
      principalIdele (1 : (P.E s)ˣ) * Units.map (finAdeleIncl P.F (P.E s)).toMonoidHom 1 * P.α s
    simp
    rfl
  · change ((stdSpace (P.E s) Unit).jetSeriesPi s₀
        ((stdSpace (P.E s) Unit).ϱ (finVec x) (stdSpace (P.E s) Unit).vacElem)).map (RingHom.id ℂ) =
      ((stdSpace (P.E s) Unit).jetSeriesPi s₀
        ((stdSpace (P.E s) Unit).ϱ (finVec x) (stdSpace (P.E s) Unit).vacElem)).rename
        (Prod.map (placeEquivOfRingEquiv (P.E s) 1).symm id)
    have h_ren : Prod.map (placeEquivOfRingEquiv (P.E s) 1).symm (id : Unit → Unit) = id := by
      ext p; simp [he1]
    rw [MvPowerSeries.map_id, h_ren, MvPowerSeries.rename_id]
    rfl

/-- **Unconditional Leg-1 principal coset transition for the complex-conjugation coset `σ₀ = starRingAut`:**
realized with bottom-field multiplier `π_star = -1 ∈ P.Fˣ`, `b_star = 1 ∈ (𝔸f P.F)ˣ`,
stage principal correction `q_star = 1 - ζ₃ ∈ (P.E s)ˣ` (`q_star * star q_star = 3`),
`W_bar = conjStarWeilData`, and `‖t_bar w‖ = ‖s₀ w‖`! -/
theorem exists_principalCosetTransition_starRingAut
    (P : Parameters k) (s : ℕ) {s₀ : P.Φ s → ℂ} (hs₀ : ∀ τ : P.Φ s, s₀ τ ≠ 0) :
    ∃ (π₀ : P.Fˣ) (b₀ : (𝔸f P.F)ˣ) (q₀ : (P.E s)ˣ)
      (W₀ : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy starRingAut).toPlaceEmbedding))
      (t₀ : InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy starRingAut).toPlaceEmbedding) → ℂ),
      IsPrincipalCosetTransition P s s₀ starRingAut π₀ b₀ q₀ W₀ t₀ := by
  let W_E : WeilData (P.E s) := inferInstance
  let W_bar := conjStarWeilData W_E
  let f₃ : P.E s := (exists_norm_three_of_hasPrimitiveRoot5040 (E := P.E s)).choose
  have hf₃_ne : f₃ ≠ 0 := (exists_norm_three_of_hasPrimitiveRoot5040 (E := P.E s)).choose_spec.1
  have hf₃_mul : f₃ * star f₃ = 3 :=
    (exists_norm_three_of_hasPrimitiveRoot5040 (E := P.E s)).choose_spec.2
  let q₀ : (P.E s)ˣ := Units.mk0 f₃ hf₃_ne
  obtain ⟨t_bar, F_bar, -, ht_bar, hF_bar, hJ_bar⟩ :=
    exists_starRingAut_rankOne_conj (E := P.E s) s₀
  refine ⟨-1, 1, q₀, W_bar, t_bar, ?_, ?_, ?_,
    fun z hz ↦ conjStarWeilData_semichar W_E (x := fun _ : Unit ↦ z) (fun _ ↦ hz),
    fun w ↦ ht_bar w (hs₀ w), F_bar, hF_bar, hJ_bar⟩
  · rw [cyclotomicUnit_starRingAut]
    simp
  · change ((-3 : P.E s)⁻¹ * (WeilData.j : P.E s)) * (f₃ * star f₃) =
      (algebraMap P.F (P.E s) (-1 : P.F))⁻¹ * algebraMap P.F (P.E s) P.j₀
    rw [hf₃_mul, Parameters.weilData_j_eq, map_neg, map_one]
    have h3_ne : (3 : P.E s) ≠ 0 := by norm_num
    field_simp [h3_ne]
  · change principalIdele q₀ * P.α s =
      principalIdele q₀ * Units.map (finAdeleIncl P.F (P.E s)).toMonoidHom 1 * P.α s
    simp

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

private lemma exists_rawOneSidedCMThetaConjAt_of_principalStageFrame_of_eq
    (P : Parameters k) (s : ℕ) (s₀ : P.Φ s → ℂ)
    (F : IntermediateField ℚ ℂ) [NumberField F] (μ_emb : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    (σ : ℂ ≃+* ℂ) (pe : PlaceEmbedding (P.E s))
    (hpe : pe = (CMType.conjBy (E := P.E s) σ).toPlaceEmbedding)
    (e : P.Φ s ≃ InfinitePlace (WithPlaceEmbedding (P.E s) pe))
    (he : ∀ u : P.Φ s, e u = placeEquivOfRingEquiv (P.E s) σ u)
    (π_c : P.Fˣ) (b_c : (𝔸f P.F)ˣ) (q_c : (P.E s)ˣ)
    (W_c : WeilData (WithPlaceEmbedding (P.E s) pe))
    (hnorm_c : b_c.val * star b_c.val =
      finAdeleIncl ℚ P.F (ERH.IntrinsicWeil.cyclotomicUnit σ).val.val *
        algebraMap P.F (𝔸f P.F) π_c.val)
    (hj_c : (show P.E s from @WeilData.j (WithPlaceEmbedding (P.E s) pe) _ _ W_c) * (q_c.val * star q_c.val) =
      (algebraMap P.F (P.E s) π_c.val)⁻¹ * algebraMap P.F (P.E s) P.j₀)
    (hα_c : (show (𝔸f (P.E s))ˣ from @WeilData.α (WithPlaceEmbedding (P.E s) pe) _ _ W_c) =
      principalIdele q_c * Units.map (finAdeleIncl P.F (P.E s)).toMonoidHom b_c * P.α s)
    (hsemi_c : ∀ z : 𝔸f (P.E s), z ∈ Ô (P.E s) →
      σ (stdLattice.semichar (E := P.E s) (fun _ : Unit ↦ z)) =
        @stdLattice.semichar (WithPlaceEmbedding (P.E s) pe) Unit _ _ W_c _ (fun _ : Unit ↦ z))
    {t : InfinitePlace (WithPlaceEmbedding (P.E s) pe) → ℂ}
    (ht : ∀ w, t w ≠ 0)
    (hμ : ∀ u : P.Φ s, Real.log (‖t (e u)‖ ^ 2) =
      μ_emb (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom u)
    (hJ : ∃ F_tgt : @𝒮 (WithPlaceEmbedding (P.E s) pe) _ _ W_c Unit _ _ 1 (stdSpace _ Unit),
      F_tgt ∈ @Space.finitePart (WithPlaceEmbedding (P.E s) pe) _ _ W_c Unit _ _ 1 (stdSpace _ Unit) ∧
      ∀ x : Unit → 𝔸f (P.E s),
        @Space.IsJetConjugateToPi (P.E s) _ _ _ Unit _ _ 1 (stdSpace (P.E s) Unit)
          (WithPlaceEmbedding (P.E s) pe) _ _ W_c (stdSpace _ Unit) (σ : ℂ →+* ℂ) e s₀ t
          ((stdSpace (P.E s) Unit).ϱ (finVec x) (stdSpace (P.E s) Unit).vacElem)
          (@Space.ϱ (WithPlaceEmbedding (P.E s) pe) _ _ W_c Unit _ _ 1 (stdSpace _ Unit)
            (@finVec (WithPlaceEmbedding (P.E s) pe) _ _ W_c Unit x) F_tgt)) :
    ∃ (π₁ : P.Fˣ) (b₁ : (𝔸f P.F)ˣ)
      (W₁ : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding)),
      @ERH.IntrinsicWeil.IsRawOneSidedCMThetaConjAt k _ _ _ P s s₀ F _ μ_emb σ
        (CMType.conjBy σ).toPlaceEmbedding.Φ (CMType.conjBy σ).toPlaceEmbedding.mk_Φ
        (placeEquivOfRingEquiv (P.E s) σ) W₁ π₁ b₁ := by
  subst hpe
  have he_eq : e = placeEquivOfRingEquiv (P.E s) σ := Equiv.ext he
  subst he_eq
  exact exists_rawOneSidedCMThetaConjAt_of_principalStageFrame P s s₀ F μ_emb σ π_c b_c q_c W_c
    hnorm_c hj_c hα_c hsemi_c ht hμ
    ((isRankOneVacuumJetConj_pe (CMType.conjBy σ).toPlaceEmbedding
      (placeEquivOfRingEquiv (P.E s) σ) W_c t).2 hJ)

private lemma selfDualAddChar_eq_of_principalCoset
    (P : Parameters k) (s : ℕ) (σ₀ : ℂ ≃+* ℂ)
    {π₀ : P.Fˣ} {b₀ : (𝔸f P.F)ˣ} {q₀ : (P.E s)ˣ}
    (W₀ : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding))
    (hnorm₀ : b₀.val * star b₀.val =
      finAdeleIncl ℚ P.F (ERH.IntrinsicWeil.cyclotomicUnit σ₀).val.val *
        algebraMap P.F (𝔸f P.F) π₀.val)
    (hj₀ : (show P.E s from @WeilData.j (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding) _ _ W₀) *
        (q₀.val * star q₀.val) =
      (algebraMap P.F (P.E s) π₀.val)⁻¹ * algebraMap P.F (P.E s) P.j₀)
    (hα₀ : (show (𝔸f (P.E s))ˣ from @WeilData.α (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding) _ _ W₀) =
      principalIdele q₀ * Units.map (finAdeleIncl P.F (P.E s)).toMonoidHom b₀ * P.α s)
    (z : 𝔸f (P.E s)) :
    σ₀ (stdLattice.selfDualAddChar (P.E s) z) =
      @stdLattice.selfDualAddChar (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding) _ _ W₀ z := by
  let W_src : WeilData (WithPlaceEmbedding (P.E s) (P.instCMTypeE s).toPlaceEmbedding) :=
    (inferInstance : WeilData (P.E s))
  exact selfDualAddChar_eq_of_principalStageFrame P s σ₀ W_src W₀ hnorm₀ hj₀ hα₀ z

private lemma exists_rankOne_vacuum_comp_id
    (P : Parameters k) (s : ℕ)
    {σ₀ τ : ℂ ≃+* ℂ}
    {s₀ : P.Φ s → ℂ} (hs₀ : ∀ u : P.Φ s, s₀ u ≠ 0)
    (W₀ W_τ : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding))
    {t₀ t : InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding) → ℂ}
    (ht₀ : ∀ w, t₀ w ≠ 0) (ht : ∀ w, t w ≠ 0)
    (hsd₀ : ∀ z : 𝔸f (P.E s),
      σ₀ (stdLattice.selfDualAddChar (P.E s) z) =
        @stdLattice.selfDualAddChar (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding) _ _ W₀ z)
    (hsd_τ : ∀ z : 𝔸f (P.E s),
      τ (@stdLattice.selfDualAddChar (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding) _ _ W₀ z) =
        @stdLattice.selfDualAddChar (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding) _ _ W_τ z)
    (hsemi₀ : ∀ z : 𝔸f (P.E s), z ∈ Ô (P.E s) →
      σ₀ (stdLattice.semichar (E := P.E s) (fun _ : Unit ↦ z)) =
        @stdLattice.semichar (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding)
          Unit _ _ W₀ _ (fun _ : Unit ↦ z))
    (hsemi_τ : ∀ z : 𝔸f (P.E s), z ∈ Ô (P.E s) →
      τ (@stdLattice.semichar (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding)
          Unit _ _ W₀ _ (fun _ : Unit ↦ z)) =
        @stdLattice.semichar (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding)
          Unit _ _ W_τ _ (fun _ : Unit ↦ z))
    (hJ₀_raw : @ERH.IntrinsicWeil.IsRankOneVacuumJetConj k _ _ _ P s s₀ σ₀
      (CMType.conjBy σ₀).toPlaceEmbedding.Φ (CMType.conjBy σ₀).toPlaceEmbedding.mk_Φ
      (placeEquivOfRingEquiv (P.E s) σ₀) W₀ t₀)
    {F_τ : @𝒮 (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding)
      _ _ W_τ Unit _ _ 1 (stdSpace (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding) Unit)}
    (hF_τ : F_τ ∈ @Space.finitePart (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding)
      _ _ W_τ Unit _ _ 1 (stdSpace (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding) Unit))
    (hJ_τ : ∀ x : Unit → 𝔸f (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding),
      @Space.IsJetConjugateToPi (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding)
        _ _ W₀ Unit _ _ 1 (stdSpace (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding) Unit)
        (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding)
        _ _ W_τ (stdSpace (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding) Unit)
        (τ : ℂ →+* ℂ)
        (placeEquivOfRingEquiv (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding) τ) t₀ t
        (@Space.ϱ _ _ _ W₀ Unit _ _ 1 (stdSpace _ Unit) (@finVec _ _ _ W₀ Unit x)
          (@Space.vacElem _ _ _ W₀ Unit _ _ 1 (stdSpace _ Unit)))
        (@Space.ϱ _ _ _ W_τ Unit _ _ 1 (stdSpace _ Unit) (@finVec _ _ _ W_τ Unit x) F_τ)) :
    let E₀ := WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding
    let e_c : P.Φ s ≃ InfinitePlace E₀ :=
      (placeEquivOfRingEquiv (P.E s) σ₀).trans (placeEquivOfRingEquiv E₀ τ)
    ∃ F_comp : @𝒮 E₀ _ _ W_τ Unit _ _ 1 (stdSpace E₀ Unit),
      F_comp ∈ @Space.finitePart E₀ _ _ W_τ Unit _ _ 1 (stdSpace E₀ Unit) ∧
      ∀ x : Unit → 𝔸f (P.E s),
        @Space.IsJetConjugateToPi (P.E s) _ _ _ Unit _ _ 1 (stdSpace (P.E s) Unit)
          E₀ _ _ W_τ (stdSpace E₀ Unit) ((τ * σ₀ : ℂ ≃+* ℂ) : ℂ →+* ℂ) e_c s₀ t
          ((stdSpace (P.E s) Unit).ϱ (finVec x) (stdSpace (P.E s) Unit).vacElem)
          (@Space.ϱ E₀ _ _ W_τ Unit _ _ 1 (stdSpace E₀ Unit) (@finVec E₀ _ _ W_τ Unit x) F_comp) := by
  let E₀ := WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding
  let e₀ : P.Φ s ≃ InfinitePlace E₀ := placeEquivOfRingEquiv (P.E s) σ₀
  let e_τ : InfinitePlace E₀ ≃ InfinitePlace E₀ := placeEquivOfRingEquiv E₀ τ
  obtain ⟨F₀, hF₀, hJ₀⟩ := (isRankOneVacuumJetConj_pe (CMType.conjBy σ₀).toPlaceEmbedding e₀ W₀ t₀).1 hJ₀_raw
  have hsemi_comp (z : 𝔸f (P.E s)) (hz : z ∈ Ô (P.E s)) :
      (τ * σ₀ : ℂ ≃+* ℂ) (stdLattice.semichar (E := P.E s) (fun _ : Unit ↦ z)) =
        @stdLattice.semichar E₀ Unit _ _ W_τ _ (fun _ : Unit ↦ z) := by
    change τ (σ₀ (stdLattice.semichar (E := P.E s) (fun _ : Unit ↦ z))) = _
    rw [hsemi₀ z hz, hsemi_τ z hz]
  obtain ⟨F_comp, hF_comp, hJ_comp⟩ :=
    @exists_rankOne_vacuum_comp (P.E s) E₀ E₀ _ _ _ _ _ W₀ _ _ W_τ
      σ₀ τ (τ * σ₀) rfl e₀ e_τ s₀ hs₀ t₀ ht₀ t ht
      (AddMonoidHom.id (𝔸f (P.E s))) (AddMonoidHom.id (𝔸f E₀))
      (fun {x} hx ↦ by
        have hxeq : x = fun _ : Unit ↦ x () := funext fun _ ↦ rfl
        rw [hxeq]; exact hsemi₀ (x ()) (hx ()))
      (fun x y ↦ hsd₀ (stdLattice.half * star y ⬝ᵥ x))
      (fun {x} hx ↦ by
        have hxeq : x = fun _ : Unit ↦ x () := funext fun _ ↦ rfl
        rw [hxeq]; exact hsemi_τ (x ()) (hx ()))
      (fun x y ↦ hsd_τ (stdLattice.half * star y ⬝ᵥ x))
      (fun {x} hx ↦ by
        have hxeq : x = fun _ : Unit ↦ x () := funext fun _ ↦ rfl
        rw [hxeq]; exact hsemi_comp (x ()) (hx ()))
      F₀ hF₀ hJ₀ F_τ hF_τ hJ_τ
  refine ⟨F_comp, hF_comp, fun x ↦ ?_⟩
  have hx := hJ_comp x
  have hid : ⇑((AddMonoidHom.id (𝔸f E₀)).comp (AddMonoidHom.id (𝔸f (P.E s)))) ∘ x = x := rfl
  rwa [hid] at hx

private lemma principalStageFrame_comp_arith
    (P : Parameters k) (s : ℕ) (σ₀ τ : ℂ ≃+* ℂ)
    (π₀ π_τ : P.Fˣ) (b₀ b_τ : (𝔸f P.F)ˣ) (q₀ q_τ : (P.E s)ˣ)
    (W₀ W_τ : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding))
    (hnorm₀ : b₀.val * star b₀.val =
      finAdeleIncl ℚ P.F (ERH.IntrinsicWeil.cyclotomicUnit σ₀).val.val *
        algebraMap P.F (𝔸f P.F) π₀.val)
    (hj₀ : (show P.E s from @WeilData.j (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding) _ _ W₀) *
        (q₀.val * star q₀.val) =
      (algebraMap P.F (P.E s) π₀.val)⁻¹ * algebraMap P.F (P.E s) P.j₀)
    (hα₀ : (show (𝔸f (P.E s))ˣ from @WeilData.α (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding) _ _ W₀) =
      principalIdele q₀ * Units.map (finAdeleIncl P.F (P.E s)).toMonoidHom b₀ * P.α s)
    (hnorm_τ : b_τ.val * star b_τ.val =
      finAdeleIncl ℚ P.F (ERH.IntrinsicWeil.cyclotomicUnit τ).val.val *
        algebraMap P.F (𝔸f P.F) π_τ.val)
    (hj_τ : (show P.E s from @WeilData.j (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding) _ _ W_τ) *
        (q_τ.val * star q_τ.val) =
      (algebraMap P.F (P.E s) π_τ.val)⁻¹ *
        (show P.E s from @WeilData.j (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding) _ _ W₀))
    (hα_τ : (show (𝔸f (P.E s))ˣ from @WeilData.α (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding) _ _ W_τ) =
      principalIdele q_τ * Units.map (finAdeleIncl P.F (P.E s)).toMonoidHom b_τ *
        (show (𝔸f (P.E s))ˣ from @WeilData.α (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding) _ _ W₀)) :
    let E₀ := WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding
    let π_c : P.Fˣ := π_τ * π₀
    let b_c : (𝔸f P.F)ˣ := b_τ * b₀
    let q_c : (P.E s)ˣ := q_τ * q₀
    b_c.val * star b_c.val =
      finAdeleIncl ℚ P.F (ERH.IntrinsicWeil.cyclotomicUnit (τ * σ₀)).val.val *
        algebraMap P.F (𝔸f P.F) π_c.val ∧
    (show P.E s from @WeilData.j E₀ _ _ W_τ) * (q_c.val * star q_c.val) =
      (algebraMap P.F (P.E s) π_c.val)⁻¹ * algebraMap P.F (P.E s) P.j₀ ∧
    (show (𝔸f (P.E s))ˣ from @WeilData.α E₀ _ _ W_τ) =
      principalIdele q_c * Units.map (finAdeleIncl P.F (P.E s)).toMonoidHom b_c * P.α s := by
  let E₀ := WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding
  let π_c : P.Fˣ := π_τ * π₀
  let b_c : (𝔸f P.F)ˣ := b_τ * b₀
  let q_c : (P.E s)ˣ := q_τ * q₀
  refine ⟨?_, ?_, ?_⟩
  · rw [cyclotomicUnit_mul σ₀ τ]
    calc b_c.val * star b_c.val
        = (b_τ.val * star b_τ.val) * (b₀.val * star b₀.val) := by
          simp only [b_c, Units.val_mul, star_mul']; ring
      _ = (finAdeleIncl ℚ P.F (ERH.IntrinsicWeil.cyclotomicUnit τ).val.val *
            algebraMap P.F (𝔸f P.F) π_τ.val) *
          (finAdeleIncl ℚ P.F (ERH.IntrinsicWeil.cyclotomicUnit σ₀).val.val *
            algebraMap P.F (𝔸f P.F) π₀.val) := by rw [hnorm_τ, hnorm₀]
      _ = finAdeleIncl ℚ P.F
            ((ERH.IntrinsicWeil.cyclotomicUnit τ).val.val *
              (ERH.IntrinsicWeil.cyclotomicUnit σ₀).val.val) *
          algebraMap P.F (𝔸f P.F) (π_τ.val * π₀.val) := by
          simp only [map_mul]; ring
      _ = finAdeleIncl ℚ P.F
            (ERH.IntrinsicWeil.cyclotomicUnit τ * ERH.IntrinsicWeil.cyclotomicUnit σ₀).val.val *
          algebraMap P.F (𝔸f P.F) π_c.val := rfl
  · let j_τ : P.E s := @WeilData.j E₀ _ _ W_τ
    let j₀ : P.E s := @WeilData.j E₀ _ _ W₀
    have hj_τ' : j_τ * (q_τ.val * star q_τ.val) = (algebraMap P.F (P.E s) π_τ.val)⁻¹ * j₀ := hj_τ
    have hj₀' : j₀ * (q₀.val * star q₀.val) =
        (algebraMap P.F (P.E s) π₀.val)⁻¹ * algebraMap P.F (P.E s) P.j₀ := hj₀
    change j_τ * (q_c.val * star q_c.val) = _
    calc j_τ * (q_c.val * star q_c.val)
        = (j_τ * (q_τ.val * star q_τ.val)) * (q₀.val * star q₀.val) := by
          simp only [q_c, Units.val_mul, star_mul']; ring
      _ = ((algebraMap P.F (P.E s) π_τ.val)⁻¹ * j₀) * (q₀.val * star q₀.val) := by rw [hj_τ']
      _ = (algebraMap P.F (P.E s) π_τ.val)⁻¹ * (j₀ * (q₀.val * star q₀.val)) := by ring
      _ = (algebraMap P.F (P.E s) π_τ.val)⁻¹ *
            ((algebraMap P.F (P.E s) π₀.val)⁻¹ * algebraMap P.F (P.E s) P.j₀) := by rw [hj₀']
      _ = (algebraMap P.F (P.E s) π_c.val)⁻¹ * algebraMap P.F (P.E s) P.j₀ := by
          simp only [π_c, Units.val_mul, map_mul, mul_inv_rev]; ring
  · rw [hα_τ, hα₀]
    rw [map_mul, map_mul]
    apply Units.ext
    simp only [Units.val_mul]
    ring

/-- **Exact composition of a Leg-1 principal bottom-CM-type coset transition `σ₀` with a Leg-2
reflex-fixing principal stage frame `τ` into `ERH.IntrinsicWeil.IsRawOneSidedCMThetaConjAt` at
`σ = τ * σ₀`:**
composes `(π₀, b₀, q₀, W₀, t₀, F₀)` (Leg 1) and `(π_τ, b_τ, q_τ, W_τ, t, F_τ)` (Leg 2, where `τ`
fixes `CMType.reflexField E₀` pointwise) via `exists_rankOne_vacuum_comp` and transports along the
`D.u = 1` principal rescaling `exists_rawOneSidedCMThetaConjAt_of_principalStageFrame`. -/
theorem exists_rawOneSidedCMThetaConjAt_comp_reflex
    (P : Parameters k) (s : ℕ) {s₀ : P.Φ s → ℂ} (hs₀ : ∀ u : P.Φ s, s₀ u ≠ 0)
    (F : IntermediateField ℚ ℂ) [NumberField F] (μ_emb : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    (σ₀ τ : ℂ ≃+* ℂ)
    (π₀ : P.Fˣ) (b₀ : (𝔸f P.F)ˣ) (q₀ : (P.E s)ˣ)
    (W₀ : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding))
    (t₀ : InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding) → ℂ)
    (hleg1 : IsPrincipalCosetTransition P s s₀ σ₀ π₀ b₀ q₀ W₀ t₀)
    (hτ : ∀ x : CMType.reflexField (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding),
      τ (x.val : ℂ) = (x.val : ℂ))
    (π_τ : P.Fˣ) (b_τ : (𝔸f P.F)ˣ) (q_τ : (P.E s)ˣ)
    (W_τ : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding))
    (hnorm_τ : b_τ.val * star b_τ.val =
      finAdeleIncl ℚ P.F (ERH.IntrinsicWeil.cyclotomicUnit τ).val.val *
        algebraMap P.F (𝔸f P.F) π_τ.val)
    (hj_τ : (show P.E s from @WeilData.j (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding) _ _ W_τ) *
        (q_τ.val * star q_τ.val) =
      (algebraMap P.F (P.E s) π_τ.val)⁻¹ *
        (show P.E s from @WeilData.j (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding) _ _ W₀))
    (hα_τ : (show (𝔸f (P.E s))ˣ from @WeilData.α (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding) _ _ W_τ) =
      principalIdele q_τ * Units.map (finAdeleIncl P.F (P.E s)).toMonoidHom b_τ *
        (show (𝔸f (P.E s))ˣ from @WeilData.α (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding) _ _ W₀))
    (hsemi_τ : ∀ z : 𝔸f (P.E s), z ∈ Ô (P.E s) →
      τ (@stdLattice.semichar (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding)
          Unit _ _ W₀ _ (fun _ : Unit ↦ z)) =
        @stdLattice.semichar (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding)
          Unit _ _ W_τ _ (fun _ : Unit ↦ z))
    {t : InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding) → ℂ}
    (ht : ∀ w, t w ≠ 0)
    (hμ : ∀ u : P.Φ s,
      Real.log (‖t (placeEquivOfRingEquiv (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding) τ
        (placeEquivOfRingEquiv (P.E s) σ₀ u))‖ ^ 2) =
      μ_emb ((τ * σ₀ : ℂ ≃+* ℂ).toRingHom.comp F.val.toRingHom).toRatAlgHom u)
    {F_τ : @𝒮 (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding)
      _ _ W_τ Unit _ _ 1 (stdSpace (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding) Unit)}
    (hF_τ : F_τ ∈ @Space.finitePart (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding)
      _ _ W_τ Unit _ _ 1 (stdSpace (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding) Unit))
    (hJ_τ : ∀ x : Unit → 𝔸f (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding),
      @Space.IsJetConjugateToPi (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding)
        _ _ W₀ Unit _ _ 1 (stdSpace (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding) Unit)
        (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding)
        _ _ W_τ (stdSpace (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding) Unit)
        (τ : ℂ →+* ℂ)
        (placeEquivOfRingEquiv (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding) τ) t₀ t
        (@Space.ϱ _ _ _ W₀ Unit _ _ 1 (stdSpace _ Unit) (@finVec _ _ _ W₀ Unit x)
          (@Space.vacElem _ _ _ W₀ Unit _ _ 1 (stdSpace _ Unit)))
        (@Space.ϱ _ _ _ W_τ Unit _ _ 1 (stdSpace _ Unit) (@finVec _ _ _ W_τ Unit x) F_τ)) :
    ∃ (π₁ : P.Fˣ) (b₁ : (𝔸f P.F)ˣ)
      (W₁ : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy (τ * σ₀)).toPlaceEmbedding)),
      @ERH.IntrinsicWeil.IsRawOneSidedCMThetaConjAt k _ _ _ P s s₀ F _ μ_emb (τ * σ₀)
        (CMType.conjBy (τ * σ₀)).toPlaceEmbedding.Φ (CMType.conjBy (τ * σ₀)).toPlaceEmbedding.mk_Φ
        (placeEquivOfRingEquiv (P.E s) (τ * σ₀)) W₁ π₁ b₁ := by
  let E₀ := WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding
  let e₀ : P.Φ s ≃ InfinitePlace E₀ := placeEquivOfRingEquiv (P.E s) σ₀
  let e_τ : InfinitePlace E₀ ≃ InfinitePlace E₀ := placeEquivOfRingEquiv E₀ τ
  obtain ⟨hnorm₀, hj₀, hα₀, hsemi₀, ht₀, hJ₀_raw⟩ := hleg1
  have hpe : (CMType.conjBy (E := P.E s) σ₀).toPlaceEmbedding =
      (CMType.conjBy (E := P.E s) (τ * σ₀)).toPlaceEmbedding := by
    rw [← conjBy_mul σ₀ τ, (conjBy_toPlaceEmbedding_eq_self_iff_fixes_reflexField (E := E₀) τ).2 hτ]
    rfl
  have hsd₀ := selfDualAddChar_eq_of_principalCoset P s σ₀ W₀ hnorm₀ hj₀ hα₀
  have hsd_τ := selfDualAddChar_eq_of_principalStageFrame P s τ W₀ W_τ hnorm_τ hj_τ hα_τ
  have hsemi_comp (z : 𝔸f (P.E s)) (hz : z ∈ Ô (P.E s)) :
      (τ * σ₀ : ℂ ≃+* ℂ) (stdLattice.semichar (E := P.E s) (fun _ : Unit ↦ z)) =
        @stdLattice.semichar E₀ Unit _ _ W_τ _ (fun _ : Unit ↦ z) := by
    change τ (σ₀ (stdLattice.semichar (E := P.E s) (fun _ : Unit ↦ z))) = _
    rw [hsemi₀ z hz, hsemi_τ z hz]
  obtain ⟨hnorm_c, hj_c, hα_c⟩ :=
    principalStageFrame_comp_arith P s σ₀ τ π₀ π_τ b₀ b_τ q₀ q_τ W₀ W_τ
      hnorm₀ hj₀ hα₀ hnorm_τ hj_τ hα_τ
  have hJ_comp' := exists_rankOne_vacuum_comp_id P s hs₀ W₀ W_τ ht₀ ht hsd₀ hsd_τ hsemi₀ hsemi_τ
    hJ₀_raw hF_τ hJ_τ
  exact exists_rawOneSidedCMThetaConjAt_of_principalStageFrame_of_eq P s s₀ F μ_emb (τ * σ₀)
    (CMType.conjBy σ₀).toPlaceEmbedding hpe (e₀.trans e_τ)
    (fun u ↦ placeEquivOfRingEquiv_mul (E := P.E s) σ₀ τ u)
    (π_τ * π₀) (b_τ * b₀) (q_τ * q₀) W_τ hnorm_c hj_c hα_c hsemi_comp ht hμ hJ_comp'

/-- **Non-vacuous Milne §4 → Milne §3 reduction for `ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation`
(existential principal reflex-fixing frames + nontrivial bottom-CM-type cosets):**
Eliminates BOTH the identity coset (`σ₀ = 1`) and the complex-conjugation coset (`σ₀ = starRingAut`)
unconditionally for every totally real `k`, incorporates `erh-22`'s `erh-22-cm-reflex-caller`
first-leg `IsRankOneVacuumJetConj` witness directly into `h_milne3` (via `IsPrincipalCosetTransition`),
and requires ZERO `∀ W`, ZERO `him`, ZERO `hsd`, and ZERO `uniformGaussianRate`. -/
theorem rawOneSidedCMThetaConjugation_of_principalReflexFixing_and_nontrivialBottomCosets
    {P : Parameters k} {s : ℕ} {s₀ : P.Φ s → ℂ} (hs₀ : ∀ u : P.Φ s, s₀ u ≠ 0)
    {F : IntermediateField ℚ ℂ} [NumberField F]
    {μ_emb : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ}
    (σ_rep : P.BottomCMType → (ℂ ≃+* ℂ))
    (hσ_one : σ_rep P.vacuumBottomCMType = 1)
    (hσ_star : σ_rep (bottomCMTypeOfAut P starRingAut) = starRingAut)
    (hσ_rep : ∀ Φ : P.BottomCMType, bottomCMTypeOfAut P (σ_rep Φ) = Φ)
    (h_coset : ∀ Φ : P.BottomCMType,
      Φ ≠ P.vacuumBottomCMType → Φ ≠ bottomCMTypeOfAut P starRingAut →
      ∃ (π₀ : P.Fˣ) (b₀ : (𝔸f P.F)ˣ) (q₀ : (P.E s)ˣ)
        (W₀ : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy (σ_rep Φ)).toPlaceEmbedding))
        (t₀ : InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy (σ_rep Φ)).toPlaceEmbedding) → ℂ),
        IsPrincipalCosetTransition P s s₀ (σ_rep Φ) π₀ b₀ q₀ W₀ t₀)
    (h_milne3 : ∀ (Φ : P.BottomCMType) (τ : ℂ ≃+* ℂ),
      let E₀ := WithPlaceEmbedding (P.E s) (CMType.conjBy (σ_rep Φ)).toPlaceEmbedding
      let e₀ : P.Φ s ≃ InfinitePlace E₀ := placeEquivOfRingEquiv (P.E s) (σ_rep Φ)
      let e_τ : InfinitePlace E₀ ≃ InfinitePlace E₀ := placeEquivOfRingEquiv E₀ τ
      (∀ x : CMType.reflexField E₀, τ (x.val : ℂ) = (x.val : ℂ)) →
        ∀ (π₀ : P.Fˣ) (b₀ : (𝔸f P.F)ˣ) (q₀ : (P.E s)ˣ)
          (W₀ : WeilData E₀) (t₀ : InfinitePlace E₀ → ℂ),
          IsPrincipalCosetTransition P s s₀ (σ_rep Φ) π₀ b₀ q₀ W₀ t₀ →
          ∃ (π_τ : P.Fˣ) (b_τ : (𝔸f P.F)ˣ) (q_τ : (P.E s)ˣ)
            (W_τ : WeilData E₀) (t : InfinitePlace E₀ → ℂ)
            (F_τ : @𝒮 E₀ _ _ W_τ Unit _ _ 1 (stdSpace E₀ Unit)),
            b_τ.val * star b_τ.val =
              finAdeleIncl ℚ P.F (ERH.IntrinsicWeil.cyclotomicUnit τ).val.val *
                algebraMap P.F (𝔸f P.F) π_τ.val ∧
            (show P.E s from @WeilData.j E₀ _ _ W_τ) * (q_τ.val * star q_τ.val) =
              (algebraMap P.F (P.E s) π_τ.val)⁻¹ * (show P.E s from @WeilData.j E₀ _ _ W₀) ∧
            (show (𝔸f (P.E s))ˣ from @WeilData.α E₀ _ _ W_τ) =
              principalIdele q_τ * Units.map (finAdeleIncl P.F (P.E s)).toMonoidHom b_τ *
                (show (𝔸f (P.E s))ˣ from @WeilData.α E₀ _ _ W₀) ∧
            (∀ z : 𝔸f (P.E s), z ∈ Ô (P.E s) →
              τ (@stdLattice.semichar E₀ Unit _ _ W₀ _ (fun _ : Unit ↦ z)) =
                @stdLattice.semichar E₀ Unit _ _ W_τ _ (fun _ : Unit ↦ z)) ∧
            (∀ w : InfinitePlace E₀, t w ≠ 0) ∧
            (∀ u : P.Φ s, Real.log (‖t (e_τ (e₀ u))‖ ^ 2) =
              μ_emb ((τ * σ_rep Φ : ℂ ≃+* ℂ).toRingHom.comp F.val.toRingHom).toRatAlgHom u) ∧
            (letI := W_τ; F_τ ∈ (stdSpace E₀ Unit).finitePart) ∧
            (∀ x : Unit → 𝔸f E₀,
              @Space.IsJetConjugateToPi E₀ _ _ W₀ Unit _ _ 1 (stdSpace E₀ Unit)
                E₀ _ _ W_τ (stdSpace E₀ Unit) (τ : ℂ →+* ℂ) e_τ t₀ t
                (@Space.ϱ E₀ _ _ W₀ Unit _ _ 1 (stdSpace E₀ Unit) (@finVec E₀ _ _ W₀ Unit x)
                  (@Space.vacElem E₀ _ _ W₀ Unit _ _ 1 (stdSpace E₀ Unit)))
                (@Space.ϱ E₀ _ _ W_τ Unit _ _ 1 (stdSpace E₀ Unit) (@finVec E₀ _ _ W_τ Unit x) F_τ))) :
    ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s s₀ F μ_emb := by
  have h_all_cosets (Φ : P.BottomCMType) :
      ∃ (π₀ : P.Fˣ) (b₀ : (𝔸f P.F)ˣ) (q₀ : (P.E s)ˣ)
        (W₀ : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy (σ_rep Φ)).toPlaceEmbedding))
        (t₀ : InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy (σ_rep Φ)).toPlaceEmbedding) → ℂ),
        IsPrincipalCosetTransition P s s₀ (σ_rep Φ) π₀ b₀ q₀ W₀ t₀ := by
    by_cases h1 : Φ = P.vacuumBottomCMType
    · subst h1
      rw [hσ_one]
      exact exists_principalCosetTransition_one P s hs₀
    · by_cases h2 : Φ = bottomCMTypeOfAut P starRingAut
      · subst h2
        rw [hσ_star]
        exact exists_principalCosetTransition_starRingAut P s hs₀
      · exact h_coset Φ h1 h2
  intro σ
  let Φ_bot : P.BottomCMType := bottomCMTypeOfAut P σ
  let σ₀ : ℂ ≃+* ℂ := σ_rep Φ_bot
  let τ : ℂ ≃+* ℂ := σ * σ₀⁻¹
  have hσ_eq : τ * σ₀ = σ := by simp [τ]
  have hpe_eq : (CMType.conjBy (E := P.E s) σ).toPlaceEmbedding =
      (CMType.conjBy (E := P.E s) σ₀).toPlaceEmbedding :=
    (conjBy_toPlaceEmbedding_eq_iff_bottomCMTypeOfAut_eq P s σ σ₀).2 (hσ_rep Φ_bot).symm
  have hτ_pres :
      (CMType.conjBy (E := WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding)
        τ).toPlaceEmbedding = (CMType.conjBy (E := P.E s) σ₀).toPlaceEmbedding :=
    conjBy_mul_inv_eq_self hpe_eq
  have hτ_fix :
      ∀ x : CMType.reflexField (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding),
        τ (x.val : ℂ) = (x.val : ℂ) :=
    (conjBy_toPlaceEmbedding_eq_self_iff_fixes_reflexField τ).1 hτ_pres
  obtain ⟨π₀, b₀, q₀, W₀, t₀, hleg1⟩ := h_all_cosets Φ_bot
  obtain ⟨π_τ, b_τ, q_τ, W_τ, t, F_τ, hnorm_τ, hj_τ, hα_τ, hsemi_τ, ht, hμ, hF_τ, hJ_τ⟩ :=
    h_milne3 Φ_bot τ hτ_fix π₀ b₀ q₀ W₀ t₀ hleg1
  have hres := exists_rawOneSidedCMThetaConjAt_comp_reflex P s hs₀ F μ_emb σ₀ τ
    π₀ b₀ q₀ W₀ t₀ hleg1 hτ_fix π_τ b_τ q_τ W_τ hnorm_τ hj_τ hα_τ hsemi_τ ht hμ hF_τ hJ_τ
  rwa [hσ_eq] at hres

/-- **Direct T10-connected Milne §4 → Milne §3 reduction for `ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation`:**
Automatically invokes Team E T10's genuine arithmetic producers (`CMType.exists_reflex_representative`,
`CMType.reflexFiniteNorm_represents_tate`, `ERH.TateReciprocity.exists_pos_rat_of_reflex_tate`,
`bottomReflexFiniteNormConjBy`, and `exists_reflex_tate_weilData_on_conjBy`) to construct the
canonical reflex-Tate tuple `(a, q_τ, c_τ, m_τ, W_tate)` (with `m_τ % 4 = 1`, `0 < q_τ`,
`artinMap f_norm = tateHalfTransfer`, `hsd`, and all-rank `hsemi`) for EVERY bottom CM type `Φ` and
EVERY reflex-fixing `τ : ℂ ≃+* ℂ`. The geometric producer `h_milne3` receives both the Leg-1
`IsPrincipalCosetTransition` (incorporating `erh-22`'s first-leg `IsRankOneVacuumJetConj`) AND the
constructed canonical `W_tate`, and needs ONLY to produce the rank-1 jet conjugation `(t, F_τ)`
from `(E₀, W₀)` to `(E₀, W_tate)`. -/
theorem rawOneSidedCMThetaConjugation_of_tateReflex_and_nontrivialBottomCosets
    {P : Parameters k} {s : ℕ} [Algebra (P.E s) Ω]
    {s₀ : P.Φ s → ℂ} (hs₀ : ∀ u : P.Φ s, s₀ u ≠ 0)
    {F : IntermediateField ℚ ℂ} [NumberField F]
    {μ_emb : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ}
    (σ_rep : P.BottomCMType → (ℂ ≃+* ℂ))
    (hσ_one : σ_rep P.vacuumBottomCMType = 1)
    (hσ_star : σ_rep (bottomCMTypeOfAut P starRingAut) = starRingAut)
    (hσ_rep : ∀ Φ : P.BottomCMType, bottomCMTypeOfAut P (σ_rep Φ) = Φ)
    (b_emb : ∀ Φ : P.BottomCMType,
      let E₀ := WithPlaceEmbedding (P.E s) (CMType.conjBy (σ_rep Φ)).toPlaceEmbedding
      E₀ →ₐ[ℚ] galoisClosureC E₀)
    (h_coset : ∀ Φ : P.BottomCMType,
      Φ ≠ P.vacuumBottomCMType → Φ ≠ bottomCMTypeOfAut P starRingAut →
      ∃ (π₀ : P.Fˣ) (b₀ : (𝔸f P.F)ˣ) (q₀ : (P.E s)ˣ)
        (W₀ : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy (σ_rep Φ)).toPlaceEmbedding))
        (t₀ : InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy (σ_rep Φ)).toPlaceEmbedding) → ℂ),
        IsPrincipalCosetTransition P s s₀ (σ_rep Φ) π₀ b₀ q₀ W₀ t₀)
    (h_milne3 : ∀ (Φ : P.BottomCMType) (τ : ℂ ≃+* ℂ),
      let E₀ := WithPlaceEmbedding (P.E s) (CMType.conjBy (σ_rep Φ)).toPlaceEmbedding
      let e₀ : P.Φ s ≃ InfinitePlace E₀ := placeEquivOfRingEquiv (P.E s) (σ_rep Φ)
      let e_τ : InfinitePlace E₀ ≃ InfinitePlace E₀ := placeEquivOfRingEquiv E₀ τ
      (hτ : ∀ x : CMType.reflexField E₀, τ (x.val : ℂ) = (x.val : ℂ)) →
        ∀ (π₀ : P.Fˣ) (b₀ : (𝔸f P.F)ˣ) (q₀ : (P.E s)ˣ)
          (W₀ : WeilData E₀) (t₀ : InfinitePlace E₀ → ℂ),
          IsPrincipalCosetTransition P s s₀ (σ_rep Φ) π₀ b₀ q₀ W₀ t₀ →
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
                μ_emb ((τ * σ_rep Φ : ℂ ≃+* ℂ).toRingHom.comp F.val.toRingHom).toRatAlgHom u) ∧
              (letI := W_tate; F_τ ∈ (stdSpace E₀ Unit).finitePart) ∧
              (∀ x : Unit → 𝔸f E₀,
                @Space.IsJetConjugateToPi E₀ _ _ W₀ Unit _ _ 1 (stdSpace E₀ Unit)
                  E₀ _ _ W_tate (stdSpace E₀ Unit) (τ : ℂ →+* ℂ) e_τ t₀ t
                  (@Space.ϱ E₀ _ _ W₀ Unit _ _ 1 (stdSpace E₀ Unit) (@finVec E₀ _ _ W₀ Unit x)
                    (@Space.vacElem E₀ _ _ W₀ Unit _ _ 1 (stdSpace E₀ Unit)))
                  (@Space.ϱ E₀ _ _ W_tate Unit _ _ 1 (stdSpace E₀ Unit) (@finVec E₀ _ _ W_tate Unit x) F_τ))) :
    ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s s₀ F μ_emb := by
  refine rawOneSidedCMThetaConjugation_of_principalReflexFixing_and_nontrivialBottomCosets
    hs₀ σ_rep hσ_one hσ_star hσ_rep h_coset (fun Φ τ hτ π₀ b₀ q₀ W₀ t₀ hleg1 ↦ ?_)
  let E₀ := WithPlaceEmbedding (P.E s) (CMType.conjBy (σ_rep Φ)).toPlaceEmbedding
  let : Algebra E₀ Ω := ‹Algebra (P.E s) Ω›
  let : Algebra (CMType.reflexField E₀) Ω := CMType.tateReflexAlgebra E₀
  obtain ⟨a, ha, -⟩ := CMType.exists_reflex_representative E₀ (b_emb Φ) τ hτ
  obtain ⟨q_τ, c_τ, m_τ, W_tate, hq_pos, hm_mod4, hb_norm, h_artin, hqc_eq, hj_m, hj_q, hα_f, hα_b, hsd, hsemi⟩ :=
    exists_reflex_tate_weilData_on_conjBy P s (σ_rep Φ) W₀ (b_emb Φ) τ hτ a ha
  obtain ⟨t, F_τ, ht, hμ, hF_τ, hJ_τ⟩ :=
    h_milne3 Φ τ hτ π₀ b₀ q₀ W₀ t₀ hleg1 a q_τ c_τ m_τ W_tate ha hq_pos hm_mod4 h_artin hqc_eq
      hj_m hα_f hsd hsemi
  let c_τE : (P.E s)ˣ := c_τ
  have hj_q_E : (show P.E s from @WeilData.j E₀ _ _ W_tate) * (c_τE.val * star c_τE.val) =
      (algebraMap P.F (P.E s) (q_τ.map (algebraMap ℚ P.F).toMonoidHom).val)⁻¹ *
        (show P.E s from @WeilData.j E₀ _ _ W₀) := by
    have hq_cast : algebraMap P.F (P.E s) (q_τ.map (algebraMap ℚ P.F).toMonoidHom).val =
        (q_τ.val : P.E s) := by
      change algebraMap P.F (P.E s) (algebraMap ℚ P.F q_τ.val) = algebraMap ℚ (P.E s) q_τ.val
      rw [← RingHom.comp_apply, Subsingleton.elim
        ((algebraMap P.F (P.E s)).comp (algebraMap ℚ P.F)) (algebraMap ℚ (P.E s))]
    rw [hq_cast]
    exact hj_q
  exact ⟨q_τ.map (algebraMap ℚ P.F).toMonoidHom,
    a.map (bottomReflexFiniteNormConjBy P s (σ_rep Φ) (b_emb Φ)), c_τE, W_tate, t, F_τ,
    hb_norm, hj_q_E, hα_b,
    fun z hz ↦ hsemi (fun _ : Unit ↦ z) (fun _ ↦ hz), ht, hμ, hF_τ, hJ_τ⟩

/-- **For `k = ℚ`, ZERO bottom-CM-type coset transitions are needed:**
`ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation` reduces 100% to reflex-fixing `τ` on the two
explicitly discharged cosets `1` and `starRingAut`! -/
theorem rawOneSidedCMThetaConjugation_of_principalReflexFixing_rat
    {P : Parameters ℚ} {s : ℕ} {s₀ : P.Φ s → ℂ} (hs₀ : ∀ u : P.Φ s, s₀ u ≠ 0)
    {F : IntermediateField ℚ ℂ} [NumberField F]
    {μ_emb : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ}
    (σ_rep : P.BottomCMType → (ℂ ≃+* ℂ))
    (hσ_one : σ_rep P.vacuumBottomCMType = 1)
    (hσ_star : σ_rep (bottomCMTypeOfAut P starRingAut) = starRingAut)
    (hσ_rep : ∀ Φ : P.BottomCMType, bottomCMTypeOfAut P (σ_rep Φ) = Φ)
    (h_milne3 : ∀ (Φ : P.BottomCMType) (τ : ℂ ≃+* ℂ),
      let E₀ := WithPlaceEmbedding (P.E s) (CMType.conjBy (σ_rep Φ)).toPlaceEmbedding
      let e₀ : P.Φ s ≃ InfinitePlace E₀ := placeEquivOfRingEquiv (P.E s) (σ_rep Φ)
      let e_τ : InfinitePlace E₀ ≃ InfinitePlace E₀ := placeEquivOfRingEquiv E₀ τ
      (∀ x : CMType.reflexField E₀, τ (x.val : ℂ) = (x.val : ℂ)) →
        ∀ (π₀ : P.Fˣ) (b₀ : (𝔸f P.F)ˣ) (q₀ : (P.E s)ˣ)
          (W₀ : WeilData E₀) (t₀ : InfinitePlace E₀ → ℂ),
          IsPrincipalCosetTransition P s s₀ (σ_rep Φ) π₀ b₀ q₀ W₀ t₀ →
          ∃ (π_τ : P.Fˣ) (b_τ : (𝔸f P.F)ˣ) (q_τ : (P.E s)ˣ)
            (W_τ : WeilData E₀) (t : InfinitePlace E₀ → ℂ)
            (F_τ : @𝒮 E₀ _ _ W_τ Unit _ _ 1 (stdSpace E₀ Unit)),
            b_τ.val * star b_τ.val =
              finAdeleIncl ℚ P.F (ERH.IntrinsicWeil.cyclotomicUnit τ).val.val *
                algebraMap P.F (𝔸f P.F) π_τ.val ∧
            (show P.E s from @WeilData.j E₀ _ _ W_τ) * (q_τ.val * star q_τ.val) =
              (algebraMap P.F (P.E s) π_τ.val)⁻¹ * (show P.E s from @WeilData.j E₀ _ _ W₀) ∧
            (show (𝔸f (P.E s))ˣ from @WeilData.α E₀ _ _ W_τ) =
              principalIdele q_τ * Units.map (finAdeleIncl P.F (P.E s)).toMonoidHom b_τ *
                (show (𝔸f (P.E s))ˣ from @WeilData.α E₀ _ _ W₀) ∧
            (∀ z : 𝔸f (P.E s), z ∈ Ô (P.E s) →
              τ (@stdLattice.semichar E₀ Unit _ _ W₀ _ (fun _ : Unit ↦ z)) =
                @stdLattice.semichar E₀ Unit _ _ W_τ _ (fun _ : Unit ↦ z)) ∧
            (∀ w : InfinitePlace E₀, t w ≠ 0) ∧
            (∀ u : P.Φ s, Real.log (‖t (e_τ (e₀ u))‖ ^ 2) =
              μ_emb ((τ * σ_rep Φ : ℂ ≃+* ℂ).toRingHom.comp F.val.toRingHom).toRatAlgHom u) ∧
            (letI := W_τ; F_τ ∈ (stdSpace E₀ Unit).finitePart) ∧
            (∀ x : Unit → 𝔸f E₀,
              @Space.IsJetConjugateToPi E₀ _ _ W₀ Unit _ _ 1 (stdSpace E₀ Unit)
                E₀ _ _ W_τ (stdSpace E₀ Unit) (τ : ℂ →+* ℂ) e_τ t₀ t
                (@Space.ϱ E₀ _ _ W₀ Unit _ _ 1 (stdSpace E₀ Unit) (@finVec E₀ _ _ W₀ Unit x)
                  (@Space.vacElem E₀ _ _ W₀ Unit _ _ 1 (stdSpace E₀ Unit)))
                (@Space.ϱ E₀ _ _ W_τ Unit _ _ 1 (stdSpace E₀ Unit) (@finVec E₀ _ _ W_τ Unit x) F_τ))) :
    ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s s₀ F μ_emb :=
  rawOneSidedCMThetaConjugation_of_principalReflexFixing_and_nontrivialBottomCosets hs₀ σ_rep
    hσ_one hσ_star hσ_rep
    (fun Φ h1 h2 ↦ ((eq_vacuum_or_star_of_rat P Φ).elim h1 h2).elim) h_milne3

/-- **For `k = ℚ`, T10-connected `RawOneSidedCMThetaConjugation` with ZERO bottom-CM-type cosets:** -/
theorem rawOneSidedCMThetaConjugation_of_tateReflex_rat
    {P : Parameters ℚ} {s : ℕ} [Algebra (P.E s) Ω]
    {s₀ : P.Φ s → ℂ} (hs₀ : ∀ u : P.Φ s, s₀ u ≠ 0)
    {F : IntermediateField ℚ ℂ} [NumberField F]
    {μ_emb : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ}
    (σ_rep : P.BottomCMType → (ℂ ≃+* ℂ))
    (hσ_one : σ_rep P.vacuumBottomCMType = 1)
    (hσ_star : σ_rep (bottomCMTypeOfAut P starRingAut) = starRingAut)
    (hσ_rep : ∀ Φ : P.BottomCMType, bottomCMTypeOfAut P (σ_rep Φ) = Φ)
    (b_emb : ∀ Φ : P.BottomCMType,
      let E₀ := WithPlaceEmbedding (P.E s) (CMType.conjBy (σ_rep Φ)).toPlaceEmbedding
      E₀ →ₐ[ℚ] galoisClosureC E₀)
    (h_milne3 : ∀ (Φ : P.BottomCMType) (τ : ℂ ≃+* ℂ),
      let E₀ := WithPlaceEmbedding (P.E s) (CMType.conjBy (σ_rep Φ)).toPlaceEmbedding
      let e₀ : P.Φ s ≃ InfinitePlace E₀ := placeEquivOfRingEquiv (P.E s) (σ_rep Φ)
      let e_τ : InfinitePlace E₀ ≃ InfinitePlace E₀ := placeEquivOfRingEquiv E₀ τ
      (hτ : ∀ x : CMType.reflexField E₀, τ (x.val : ℂ) = (x.val : ℂ)) →
        ∀ (π₀ : P.Fˣ) (b₀ : (𝔸f P.F)ˣ) (q₀ : (P.E s)ˣ)
          (W₀ : WeilData E₀) (t₀ : InfinitePlace E₀ → ℂ),
          IsPrincipalCosetTransition P s s₀ (σ_rep Φ) π₀ b₀ q₀ W₀ t₀ →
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
                μ_emb ((τ * σ_rep Φ : ℂ ≃+* ℂ).toRingHom.comp F.val.toRingHom).toRatAlgHom u) ∧
              (letI := W_tate; F_τ ∈ (stdSpace E₀ Unit).finitePart) ∧
              (∀ x : Unit → 𝔸f E₀,
                @Space.IsJetConjugateToPi E₀ _ _ W₀ Unit _ _ 1 (stdSpace E₀ Unit)
                  E₀ _ _ W_tate (stdSpace E₀ Unit) (τ : ℂ →+* ℂ) e_τ t₀ t
                  (@Space.ϱ E₀ _ _ W₀ Unit _ _ 1 (stdSpace E₀ Unit) (@finVec E₀ _ _ W₀ Unit x)
                    (@Space.vacElem E₀ _ _ W₀ Unit _ _ 1 (stdSpace E₀ Unit)))
                  (@Space.ϱ E₀ _ _ W_tate Unit _ _ 1 (stdSpace E₀ Unit) (@finVec E₀ _ _ W_tate Unit x) F_τ))) :
    ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s s₀ F μ_emb :=
  rawOneSidedCMThetaConjugation_of_tateReflex_and_nontrivialBottomCosets hs₀ σ_rep
    hσ_one hσ_star hσ_rep b_emb
    (fun Φ h1 h2 ↦ ((eq_vacuum_or_star_of_rat P Φ).elim h1 h2).elim) h_milne3

/-- **Eventual-stage `RawOneSidedCMThetaConjugation` → `ERH.HasOneSidedConjugateDatum` for ANY
`SourceProfile` `S`** (zero `ERH.ThetaModel`, zero `h_prim`, zero `StageConjugateBound` via
`ERH.FirstMapVacuumBound.exists_firstMap_torsionBound` +
`ERH.ConjugateDatum.hasOneSidedConjugateDatumAt_of_rawShimura`): -/
theorem eventually_hasOneSidedConjugateDatum_of_rawShimura
    {P : Parameters k} (S : P.SourceProfile)
    (F : ℕ → IntermediateField ℚ ℂ) [∀ s, NumberField (F s)]
    (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    {s₁ : ℕ}
    (hμ_avg : ∀ s : ℕ, s₁ ≤ s → ∀ τ : P.Φ s,
      avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) = -Real.log (P.bigOmega s))
    (h_raw : ∀ s : ℕ, s₁ ≤ s →
      ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (S.val s) (F s) (μ_emb s)) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (S.val s) := by
  obtain ⟨s₂, hs₂⟩ := ERH.FirstMapVacuumBound.exists_firstMap_torsionBound P
  refine ⟨max s₁ s₂, fun s hs ↦ ?_⟩
  have hs₁ : s₁ ≤ s := (le_max_left s₁ s₂).trans hs
  have hs₂' : s₂ ≤ s := (le_max_right s₁ s₂).trans hs
  obtain ⟨K_v, hKv, M_emb, hM_avg, h_tor⟩ := hs₂ s hs₂'
  let F_tot : IntermediateField ℚ ℂ := F s ⊔ K_v
  have _ : NumberField F_tot :=
    { to_finiteDimensional := IntermediateField.finiteDimensional_sup (F s) K_v }
  have hle_F : F s ≤ F_tot := le_sup_left
  have hle_K : K_v ≤ F_tot := le_sup_right
  let μ_tot : (F_tot →ₐ[ℚ] ℂ) → P.Φ s → ℝ :=
    fun emb τ ↦ μ_emb s (emb.comp (IntermediateField.inclusion hle_F)) τ
  let M_tot : (F_tot →ₐ[ℚ] ℂ) → ℕ → ℝ :=
    fun emb C ↦ M_emb (emb.comp (IntermediateField.inclusion hle_K)) C
  have hcomp_F (σ : ℂ ≃+* ℂ) :
      (σ.toRingHom.comp F_tot.val.toRingHom).toRatAlgHom.comp (IntermediateField.inclusion hle_F) =
        (σ.toRingHom.comp (F s).val.toRingHom).toRatAlgHom :=
    AlgHom.ext fun _ ↦ rfl
  have hcomp_K (σ : ℂ ≃+* ℂ) :
      (σ.toRingHom.comp F_tot.val.toRingHom).toRatAlgHom.comp (IntermediateField.inclusion hle_K) =
        (σ.toRingHom.comp K_v.val.toRingHom).toRatAlgHom :=
    AlgHom.ext fun _ ↦ rfl
  have hμ_tot_eq (τ : P.Φ s) :
      avgOverComplexEmbs F_tot (fun emb ↦ μ_tot emb τ) = -Real.log (P.bigOmega s) := by
    rw [avgOverComplexEmbs_comap hle_F (fun emb ↦ μ_emb s emb τ)]
    exact hμ_avg s hs₁ τ
  have hM_tot_avg (C : ℕ) :
      avgOverComplexEmbs F_tot (fun emb ↦ M_tot emb C) ≤ P.constantBound * (P.q₁ s * C + 1) ^ 2 := by
    rw [avgOverComplexEmbs_comap hle_K (fun emb ↦ M_emb emb C)]
    exact hM_avg C
  have h_raw_tot : ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (S.val s) F_tot μ_tot := by
    intro σ
    obtain ⟨π₀, b₀, W_raw, h1, h2, h3, h4, h5, t_raw, ht_raw, hμ_raw, hJ_raw⟩ := h_raw s hs₁ σ
    refine ⟨π₀, b₀, W_raw, h1, h2, h3, h4, h5, t_raw, ht_raw, fun τ ↦ ?_, hJ_raw⟩
    simpa only [μ_tot, hcomp_F σ] using hμ_raw τ
  have h_tor_tot : P.HasIntegralVacuum →
      ∀ σ : ℂ ≃+* ℂ, ∃ M₁ : ℝ, 0 ≤ M₁ ∧
        (∀ γ : Unit → P.E s,
          ‖σ (ratShift γ (P.vacuumScale s • entireTheta (stdSpace (P.E s) Unit).vacElem) 0)‖ ≤ M₁) ∧
        ∀ C : ℕ, M₁ ^ C *
          Real.exp (((Core.numInfPlaces (P.E s) : ℝ) * C + 1 / 2) *
            Real.log (1 / (1 - Real.exp (-ERH.VacuumDescent.uniformGaussianRate P / 4)))) ≤
          Real.exp (M_tot (σ.toRingHom.comp F_tot.val.toRingHom).toRatAlgHom C) := by
    intro h_vac σ
    simpa only [M_tot, hcomp_K σ] using h_tor h_vac σ
  let inc : F_tot →ₐ[ℚ] conjClosure F_tot := IntermediateField.inclusion (le_conjClosure F_tot)
  exact ⟨conjClosure F_tot, inferInstance,
    fun emb τ ↦ μ_tot (emb.comp inc) τ,
    fun emb C ↦ M_tot (emb.comp inc) C,
    fun τ ↦ (avgOverComplexEmbs_comap (le_conjClosure F_tot)
      (fun emb ↦ μ_tot emb τ)).trans (hμ_tot_eq τ),
    fun C ↦ (avgOverComplexEmbs_comap (le_conjClosure F_tot)
      (fun emb ↦ M_tot emb C)).le.trans (hM_tot_avg C),
    ERH.ConjugateDatum.hasOneSidedConjugateDatumAt_of_rawShimura (S.ne_zero s)
      (fun τ ↦ (hμ_tot_eq τ).ge) h_tor_tot h_raw_tot⟩

/-- **End-to-end eventual-stage Milne §4 → Milne §3 delivery into `ERH.HasOneSidedConjugateDatum`**
from T10 reflex-Tate rank-1 conjugations + nontrivial bottom-CM-type cosets (from some stage `s₁` on): -/
theorem eventually_hasOneSidedConjugateDatum_of_tateReflex_and_nontrivialBottomCosets
    {P : Parameters k} (S : P.SourceProfile) [∀ s, Algebra (P.E s) Ω]
    (F : ℕ → IntermediateField ℚ ℂ) [∀ s, NumberField (F s)]
    (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    {s₁ : ℕ}
    (hμ_avg : ∀ s : ℕ, s₁ ≤ s → ∀ τ : P.Φ s,
      avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) = -Real.log (P.bigOmega s))
    (σ_rep : P.BottomCMType → (ℂ ≃+* ℂ))
    (hσ_one : σ_rep P.vacuumBottomCMType = 1)
    (hσ_star : σ_rep (bottomCMTypeOfAut P starRingAut) = starRingAut)
    (hσ_rep : ∀ Φ : P.BottomCMType, bottomCMTypeOfAut P (σ_rep Φ) = Φ)
    (b_emb : ∀ (s : ℕ) (Φ : P.BottomCMType),
      let E₀ := WithPlaceEmbedding (P.E s) (CMType.conjBy (σ_rep Φ)).toPlaceEmbedding
      E₀ →ₐ[ℚ] galoisClosureC E₀)
    (h_coset : ∀ s : ℕ, s₁ ≤ s → ∀ Φ : P.BottomCMType,
      Φ ≠ P.vacuumBottomCMType → Φ ≠ bottomCMTypeOfAut P starRingAut →
      ∃ (π₀ : P.Fˣ) (b₀ : (𝔸f P.F)ˣ) (q₀ : (P.E s)ˣ)
        (W₀ : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy (σ_rep Φ)).toPlaceEmbedding))
        (t₀ : InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy (σ_rep Φ)).toPlaceEmbedding) → ℂ),
        IsPrincipalCosetTransition P s (S.val s) (σ_rep Φ) π₀ b₀ q₀ W₀ t₀)
    (h_milne3 : ∀ s : ℕ, s₁ ≤ s → ∀ (Φ : P.BottomCMType) (τ : ℂ ≃+* ℂ),
      let E₀ := WithPlaceEmbedding (P.E s) (CMType.conjBy (σ_rep Φ)).toPlaceEmbedding
      let e₀ : P.Φ s ≃ InfinitePlace E₀ := placeEquivOfRingEquiv (P.E s) (σ_rep Φ)
      let e_τ : InfinitePlace E₀ ≃ InfinitePlace E₀ := placeEquivOfRingEquiv E₀ τ
      (hτ : ∀ x : CMType.reflexField E₀, τ (x.val : ℂ) = (x.val : ℂ)) →
        ∀ (π₀ : P.Fˣ) (b₀ : (𝔸f P.F)ˣ) (q₀ : (P.E s)ˣ)
          (W₀ : WeilData E₀) (t₀ : InfinitePlace E₀ → ℂ),
          IsPrincipalCosetTransition P s (S.val s) (σ_rep Φ) π₀ b₀ q₀ W₀ t₀ →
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
                μ_emb s ((τ * σ_rep Φ : ℂ ≃+* ℂ).toRingHom.comp (F s).val.toRingHom).toRatAlgHom u) ∧
              (letI := W_tate; F_τ ∈ (stdSpace E₀ Unit).finitePart) ∧
              (∀ x : Unit → 𝔸f E₀,
                @Space.IsJetConjugateToPi E₀ _ _ W₀ Unit _ _ 1 (stdSpace E₀ Unit)
                  E₀ _ _ W_tate (stdSpace E₀ Unit) (τ : ℂ →+* ℂ) e_τ t₀ t
                  (@Space.ϱ E₀ _ _ W₀ Unit _ _ 1 (stdSpace E₀ Unit) (@finVec E₀ _ _ W₀ Unit x)
                    (@Space.vacElem E₀ _ _ W₀ Unit _ _ 1 (stdSpace E₀ Unit)))
                  (@Space.ϱ E₀ _ _ W_tate Unit _ _ 1 (stdSpace E₀ Unit) (@finVec E₀ _ _ W_tate Unit x) F_τ))) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (S.val s) :=
  eventually_hasOneSidedConjugateDatum_of_rawShimura S F μ_emb hμ_avg fun s hs ↦
    rawOneSidedCMThetaConjugation_of_tateReflex_and_nontrivialBottomCosets (S.ne_zero s) σ_rep
      hσ_one hσ_star hσ_rep (b_emb s) (h_coset s hs) (h_milne3 s hs)

end RawOneSidedReduction

/-! ## §7. General Two-Step Coset Composition, `starRingAut` Coset Halving (`2^d → 2^(d-1) - 1`),
Single-Place Sign-Flip Generation, and Conjugate-CM-Type Formal-Points Bridge -/

section GeneralCosetComposition

open scoped Classical

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- Abstract-field specialization of `exists_rankOne_vacuum_comp` for `β₁ = id, β₂ = id` on
`E → WithPlaceEmbedding E pe₁ → WithPlaceEmbedding E pe₂`, avoiding kernel unfolding of
`Parameters.E P s`. -/
theorem exists_rankOne_vacuum_comp_pe
    {E : Type} [Field E] [CMType E] [WeilData E]
    (pe₁ pe₂ : PlaceEmbedding E)
    (W₁ : WeilData (WithPlaceEmbedding E pe₁))
    (W₂ : WeilData (WithPlaceEmbedding E pe₂))
    {σ₁ σ₂ : ℂ ≃+* ℂ}
    {e₁ : InfinitePlace E ≃ InfinitePlace (WithPlaceEmbedding E pe₁)}
    {e₂ : InfinitePlace (WithPlaceEmbedding E pe₁) ≃ InfinitePlace (WithPlaceEmbedding E pe₂)}
    {e₁₂ : InfinitePlace E ≃ InfinitePlace (WithPlaceEmbedding E pe₂)}
    (he : ∀ u : InfinitePlace E, (e₂ (e₁ u) : InfinitePlace E) = e₁₂ u)
    {s₀ : InfinitePlace E → ℂ} (hs₀ : ∀ w, s₀ w ≠ 0)
    {t₁ : InfinitePlace (WithPlaceEmbedding E pe₁) → ℂ} (ht₁ : ∀ w, t₁ w ≠ 0)
    {t₂ : InfinitePlace (WithPlaceEmbedding E pe₂) → ℂ} (ht₂ : ∀ w, t₂ w ≠ 0)
    (hsd₁ : ∀ z : 𝔸f E,
      σ₁ (stdLattice.selfDualAddChar E z) =
        @stdLattice.selfDualAddChar (WithPlaceEmbedding E pe₁) _ _ W₁ z)
    (hsd₂ : ∀ z : 𝔸f E,
      σ₂ (@stdLattice.selfDualAddChar (WithPlaceEmbedding E pe₁) _ _ W₁ z) =
        @stdLattice.selfDualAddChar (WithPlaceEmbedding E pe₂) _ _ W₂ z)
    (hsemi₁ : ∀ z : 𝔸f E, z ∈ Ô E →
      σ₁ (stdLattice.semichar (E := E) (fun _ : Unit ↦ z)) =
        @stdLattice.semichar (WithPlaceEmbedding E pe₁) Unit _ _ W₁ _ (fun _ : Unit ↦ z))
    (hsemi₂ : ∀ z : 𝔸f E, z ∈ Ô E →
      σ₂ (@stdLattice.semichar (WithPlaceEmbedding E pe₁) Unit _ _ W₁ _ (fun _ : Unit ↦ z)) =
        @stdLattice.semichar (WithPlaceEmbedding E pe₂) Unit _ _ W₂ _ (fun _ : Unit ↦ z))
    {F₁ : @𝒮 (WithPlaceEmbedding E pe₁) _ _ W₁ Unit _ _ 1 (stdSpace (WithPlaceEmbedding E pe₁) Unit)}
    (hF₁ : F₁ ∈ @Space.finitePart (WithPlaceEmbedding E pe₁) _ _ W₁ Unit _ _ 1
      (stdSpace (WithPlaceEmbedding E pe₁) Unit))
    (hJ₁ : ∀ x : Unit → 𝔸f E,
      @Space.IsJetConjugateToPi E _ _ _ Unit _ _ 1 (stdSpace E Unit)
        (WithPlaceEmbedding E pe₁) _ _ W₁ (stdSpace (WithPlaceEmbedding E pe₁) Unit)
        (σ₁ : ℂ →+* ℂ) e₁ s₀ t₁
        ((stdSpace E Unit).ϱ (finVec x) (stdSpace E Unit).vacElem)
        (@Space.ϱ (WithPlaceEmbedding E pe₁) _ _ W₁ Unit _ _ 1 (stdSpace (WithPlaceEmbedding E pe₁) Unit)
          (@finVec (WithPlaceEmbedding E pe₁) _ _ W₁ Unit x) F₁))
    {F₂ : @𝒮 (WithPlaceEmbedding E pe₂) _ _ W₂ Unit _ _ 1 (stdSpace (WithPlaceEmbedding E pe₂) Unit)}
    (hF₂ : F₂ ∈ @Space.finitePart (WithPlaceEmbedding E pe₂) _ _ W₂ Unit _ _ 1
      (stdSpace (WithPlaceEmbedding E pe₂) Unit))
    (hJ₂ : ∀ x : Unit → 𝔸f E,
      @Space.IsJetConjugateToPi (WithPlaceEmbedding E pe₁) _ _ W₁ Unit _ _ 1
        (stdSpace (WithPlaceEmbedding E pe₁) Unit)
        (WithPlaceEmbedding E pe₂) _ _ W₂ (stdSpace (WithPlaceEmbedding E pe₂) Unit)
        (σ₂ : ℂ →+* ℂ) e₂ t₁ t₂
        (@Space.ϱ (WithPlaceEmbedding E pe₁) _ _ W₁ Unit _ _ 1 (stdSpace (WithPlaceEmbedding E pe₁) Unit)
          (@finVec (WithPlaceEmbedding E pe₁) _ _ W₁ Unit x)
          (@Space.vacElem (WithPlaceEmbedding E pe₁) _ _ W₁ Unit _ _ 1
            (stdSpace (WithPlaceEmbedding E pe₁) Unit)))
        (@Space.ϱ (WithPlaceEmbedding E pe₂) _ _ W₂ Unit _ _ 1 (stdSpace (WithPlaceEmbedding E pe₂) Unit)
          (@finVec (WithPlaceEmbedding E pe₂) _ _ W₂ Unit x) F₂)) :
    let E₂ := WithPlaceEmbedding E pe₂
    ∃ F₁₂ : @𝒮 E₂ _ _ W₂ Unit _ _ 1 (stdSpace E₂ Unit),
      F₁₂ ∈ @Space.finitePart E₂ _ _ W₂ Unit _ _ 1 (stdSpace E₂ Unit) ∧
      ∀ x : Unit → 𝔸f E,
        @Space.IsJetConjugateToPi E _ _ _ Unit _ _ 1 (stdSpace E Unit)
          E₂ _ _ W₂ (stdSpace E₂ Unit) ((σ₂ * σ₁ : ℂ ≃+* ℂ) : ℂ →+* ℂ) e₁₂ s₀ t₂
          ((stdSpace E Unit).ϱ (finVec x) (stdSpace E Unit).vacElem)
          (@Space.ϱ E₂ _ _ W₂ Unit _ _ 1 (stdSpace E₂ Unit) (@finVec E₂ _ _ W₂ Unit x) F₁₂) := by
  let E₁ := WithPlaceEmbedding E pe₁
  let E₂ := WithPlaceEmbedding E pe₂
  have hsemi₁₂ (z : 𝔸f E) (hz : z ∈ Ô E) :
      (σ₂ * σ₁ : ℂ ≃+* ℂ) (stdLattice.semichar (E := E) (fun _ : Unit ↦ z)) =
        @stdLattice.semichar E₂ Unit _ _ W₂ _ (fun _ : Unit ↦ z) := by
    change σ₂ (σ₁ (stdLattice.semichar (E := E) (fun _ : Unit ↦ z))) = _
    rw [hsemi₁ z hz, hsemi₂ z hz]
  obtain ⟨F₁₂, hF₁₂, hJ₁₂⟩ := @exists_rankOne_vacuum_comp E E₁ E₂ _ _ _ _ _ W₁ _ _ W₂
    σ₁ σ₂ (σ₂ * σ₁) rfl e₁ e₂ s₀ hs₀ t₁ ht₁ t₂ ht₂
    (AddMonoidHom.id (𝔸f E)) (AddMonoidHom.id (𝔸f E₁))
    (fun {x} hx ↦ by
      have hxeq : x = fun _ : Unit ↦ x () := funext fun _ ↦ rfl
      rw [hxeq]; exact hsemi₁ (x ()) (hx ()))
    (fun x y ↦ hsd₁ (stdLattice.half * star y ⬝ᵥ x))
    (fun {x} hx ↦ by
      have hxeq : x = fun _ : Unit ↦ x () := funext fun _ ↦ rfl
      rw [hxeq]; exact hsemi₂ (x ()) (hx ()))
    (fun x y ↦ hsd₂ (stdLattice.half * star y ⬝ᵥ x))
    (fun {x} hx ↦ by
      have hxeq : x = fun _ : Unit ↦ x () := funext fun _ ↦ rfl
      rw [hxeq]; exact hsemi₁₂ (x ()) (hx ()))
    F₁ hF₁ hJ₁ F₂ hF₂ hJ₂
  have he_eq : e₁.trans e₂ = e₁₂ := Equiv.ext fun u ↦ he u
  exact ⟨F₁₂, hF₁₂, fun x ↦ he_eq ▸ hJ₁₂ x⟩

/-- Abstract-field coercion between `letI := W; F ∈ (stdSpace E Unit).finitePart` and
`F ∈ @Space.finitePart E _ _ W Unit _ _ 1 (stdSpace E Unit)` (prevents kernel unfolding of `P.E s`). -/
lemma mem_finitePart_of_letI {E : Type} [Field E] [CMType E] (W : WeilData E)
    {F : @𝒮 E _ _ W Unit _ _ 1 (stdSpace E Unit)}
    (h : letI := W; F ∈ (stdSpace E Unit).finitePart) :
    F ∈ @Space.finitePart E _ _ W Unit _ _ 1 (stdSpace E Unit) :=
  h

/-- Reindex `InfinitePlace (WithPlaceEmbedding E pe₁) ≃ InfinitePlace (WithPlaceEmbedding E pe₁)`
as `InfinitePlace (WithPlaceEmbedding E pe₁) ≃ InfinitePlace (WithPlaceEmbedding E pe₂)`
with abstract `pe₁ pe₂` (definitionally equal to `e`), avoiding kernel unification of concrete
`CMType.conjBy` terms before unfolding `WithPlaceEmbedding`. -/
def reindexPlaceEquiv {E : Type*} [Field E] [CMType E]
    {pe₁ : PlaceEmbedding E} (pe₂ : PlaceEmbedding E)
    (e : InfinitePlace (WithPlaceEmbedding E pe₁) ≃ InfinitePlace (WithPlaceEmbedding E pe₁)) :
    InfinitePlace (WithPlaceEmbedding E pe₁) ≃ InfinitePlace (WithPlaceEmbedding E pe₂) :=
  e

lemma reindexPlaceEquiv_apply {E : Type*} [Field E] [CMType E]
    {pe₁ : PlaceEmbedding E} (pe₂ : PlaceEmbedding E)
    (e : InfinitePlace (WithPlaceEmbedding E pe₁) ≃ InfinitePlace (WithPlaceEmbedding E pe₁))
    (v : InfinitePlace (WithPlaceEmbedding E pe₁)) :
    (reindexPlaceEquiv pe₂ e v : InfinitePlace E) = e v :=
  rfl

/-- **General two-step composition of principal bottom-CM-type coset transitions:**
Given ANY `σ₁ σ₂ : ℂ ≃+* ℂ`, a Leg-1 `IsPrincipalCosetTransition P s s₀ σ₁ π₁ b₁ q₁ W₁ t₁`
(targeting `E₁ := WithPlaceEmbedding (P.E s) (CMType.conjBy σ₁).toPlaceEmbedding`) and ANY Step-2
relative principal transition `(π₂, b₂, q₂, W₂, t₂, F₂)` from `(E₁, W₁)` to
`E₂ := WithPlaceEmbedding (P.E s) (CMType.conjBy (σ₂ * σ₁)).toPlaceEmbedding`, composes them
directly into `IsPrincipalCosetTransition P s s₀ (σ₂ * σ₁) (π₂ * π₁) (b₂ * b₁) (q₂ * q₁) W₂ t₂`! -/
theorem exists_principalCosetTransition_comp
    (P : Parameters k) (s : ℕ) {s₀ : P.Φ s → ℂ} (hs₀ : ∀ u : P.Φ s, s₀ u ≠ 0)
    (σ₁ σ₂ : ℂ ≃+* ℂ)
    (π₁ : P.Fˣ) (b₁ : (𝔸f P.F)ˣ) (q₁ : (P.E s)ˣ)
    (W₁ : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₁).toPlaceEmbedding))
    (t₁ : InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₁).toPlaceEmbedding) → ℂ)
    (hleg1 : IsPrincipalCosetTransition P s s₀ σ₁ π₁ b₁ q₁ W₁ t₁)
    (π₂ : P.Fˣ) (b₂ : (𝔸f P.F)ˣ) (q₂ : (P.E s)ˣ)
    (W₂ : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy (σ₂ * σ₁)).toPlaceEmbedding))
    (hnorm₂ : b₂.val * star b₂.val =
      finAdeleIncl ℚ P.F (ERH.IntrinsicWeil.cyclotomicUnit σ₂).val.val *
        algebraMap P.F (𝔸f P.F) π₂.val)
    (hj₂ : (show P.E s from @WeilData.j (WithPlaceEmbedding (P.E s) (CMType.conjBy (σ₂ * σ₁)).toPlaceEmbedding) _ _ W₂) *
        (q₂.val * star q₂.val) =
      (algebraMap P.F (P.E s) π₂.val)⁻¹ *
        (show P.E s from @WeilData.j (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₁).toPlaceEmbedding) _ _ W₁))
    (hα₂ : (show (𝔸f (P.E s))ˣ from @WeilData.α (WithPlaceEmbedding (P.E s) (CMType.conjBy (σ₂ * σ₁)).toPlaceEmbedding) _ _ W₂) =
      principalIdele q₂ * Units.map (finAdeleIncl P.F (P.E s)).toMonoidHom b₂ *
        (show (𝔸f (P.E s))ˣ from @WeilData.α (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₁).toPlaceEmbedding) _ _ W₁))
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
    IsPrincipalCosetTransition P s s₀ (σ₂ * σ₁) (π₂ * π₁) (b₂ * b₁) (q₂ * q₁) W₂ t₂ := by
  let E₁ := WithPlaceEmbedding (P.E s) (CMType.conjBy σ₁).toPlaceEmbedding
  let E₂ := WithPlaceEmbedding (P.E s) (CMType.conjBy (σ₂ * σ₁)).toPlaceEmbedding
  let e₁ : P.Φ s ≃ InfinitePlace E₁ := placeEquivOfRingEquiv (P.E s) σ₁
  let e₂ : InfinitePlace E₁ ≃ InfinitePlace E₂ :=
    reindexPlaceEquiv (CMType.conjBy (σ₂ * σ₁)).toPlaceEmbedding (placeEquivOfRingEquiv E₁ σ₂)
  obtain ⟨hnorm₁, hj₁, hα₁, hsemi₁, ht₁, hJ₁_raw⟩ := hleg1
  obtain ⟨F₁, hF₁, hJ₁⟩ := (isRankOneVacuumJetConj_pe (CMType.conjBy σ₁).toPlaceEmbedding e₁ W₁ t₁).1 hJ₁_raw
  have hsd₁ (z : 𝔸f (P.E s)) :
      σ₁ (stdLattice.selfDualAddChar (P.E s) z) = @stdLattice.selfDualAddChar E₁ _ _ W₁ z :=
    selfDualAddChar_eq_of_principalCoset P s σ₁ W₁ hnorm₁ hj₁ hα₁ z
  have hsd₂ (z : 𝔸f (P.E s)) :
      σ₂ (@stdLattice.selfDualAddChar E₁ _ _ W₁ z) = @stdLattice.selfDualAddChar E₂ _ _ W₂ z :=
    selfDualAddChar_eq_of_principalStageFrame P s σ₂ W₁ W₂ hnorm₂ hj₂ hα₂ z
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
  let π_c : P.Fˣ := π₂ * π₁
  let b_c : (𝔸f P.F)ˣ := b₂ * b₁
  let q_c : (P.E s)ˣ := q₂ * q₁
  have hnorm_c : b_c.val * star b_c.val =
      finAdeleIncl ℚ P.F (ERH.IntrinsicWeil.cyclotomicUnit (σ₂ * σ₁)).val.val *
        algebraMap P.F (𝔸f P.F) π_c.val := by
    rw [cyclotomicUnit_mul σ₁ σ₂]
    calc b_c.val * star b_c.val
        = (b₂.val * star b₂.val) * (b₁.val * star b₁.val) := by
          simp only [b_c, Units.val_mul, star_mul']; ring
      _ = (finAdeleIncl ℚ P.F (ERH.IntrinsicWeil.cyclotomicUnit σ₂).val.val *
            algebraMap P.F (𝔸f P.F) π₂.val) *
          (finAdeleIncl ℚ P.F (ERH.IntrinsicWeil.cyclotomicUnit σ₁).val.val *
            algebraMap P.F (𝔸f P.F) π₁.val) := by rw [hnorm₂, hnorm₁]
      _ = finAdeleIncl ℚ P.F
            ((ERH.IntrinsicWeil.cyclotomicUnit σ₂).val.val *
              (ERH.IntrinsicWeil.cyclotomicUnit σ₁).val.val) *
          algebraMap P.F (𝔸f P.F) (π₂.val * π₁.val) := by
          simp only [map_mul]; ring
      _ = finAdeleIncl ℚ P.F
            (ERH.IntrinsicWeil.cyclotomicUnit σ₂ * ERH.IntrinsicWeil.cyclotomicUnit σ₁).val.val *
          algebraMap P.F (𝔸f P.F) π_c.val := rfl
  have hj_c : (show P.E s from @WeilData.j E₂ _ _ W₂) * (q_c.val * star q_c.val) =
      (algebraMap P.F (P.E s) π_c.val)⁻¹ * algebraMap P.F (P.E s) P.j₀ := by
    let j₂ : P.E s := @WeilData.j E₂ _ _ W₂
    let j₁ : P.E s := @WeilData.j E₁ _ _ W₁
    have hj₂' : j₂ * (q₂.val * star q₂.val) = (algebraMap P.F (P.E s) π₂.val)⁻¹ * j₁ := hj₂
    have hj₁' : j₁ * (q₁.val * star q₁.val) =
        (algebraMap P.F (P.E s) π₁.val)⁻¹ * algebraMap P.F (P.E s) P.j₀ := hj₁
    change j₂ * (q_c.val * star q_c.val) = _
    calc j₂ * (q_c.val * star q_c.val)
        = (j₂ * (q₂.val * star q₂.val)) * (q₁.val * star q₁.val) := by
          simp only [q_c, Units.val_mul, star_mul']; ring
      _ = ((algebraMap P.F (P.E s) π₂.val)⁻¹ * j₁) * (q₁.val * star q₁.val) := by rw [hj₂']
      _ = (algebraMap P.F (P.E s) π₂.val)⁻¹ * (j₁ * (q₁.val * star q₁.val)) := by ring
      _ = (algebraMap P.F (P.E s) π₂.val)⁻¹ *
            ((algebraMap P.F (P.E s) π₁.val)⁻¹ * algebraMap P.F (P.E s) P.j₀) := by rw [hj₁']
      _ = (algebraMap P.F (P.E s) π_c.val)⁻¹ * algebraMap P.F (P.E s) P.j₀ := by
          simp only [π_c, Units.val_mul, map_mul, mul_inv_rev]; ring
  have hα_c : (show (𝔸f (P.E s))ˣ from @WeilData.α E₂ _ _ W₂) =
      principalIdele q_c * Units.map (finAdeleIncl P.F (P.E s)).toMonoidHom b_c * P.α s := by
    rw [hα₂, hα₁, map_mul, map_mul]
    apply Units.ext
    simp only [Units.val_mul]
    ring
  exact ⟨hnorm_c, hj_c, hα_c, hsemi_c, ht₂,
    (isRankOneVacuumJetConj_pe (CMType.conjBy (σ₂ * σ₁)).toPlaceEmbedding
      (placeEquivOfRingEquiv (P.E s) (σ₂ * σ₁)) W₂ t₂).2 ⟨F_comp, hF_comp, hJ_comp⟩⟩

private lemma transport_cmField
    {E₁ E₂ : Type} (hT : E₁ = E₂)
    {f₁ : Field E₁} {f₂ : Field E₂} (hf : HEq f₁ f₂)
    {c₁ : @CMType E₁ f₁} {c₂ : @CMType E₂ f₂} (hc : HEq c₁ c₂)
    (P : ∀ (E : Type) (f : Field E), @CMType E f → Prop) :
    P E₁ f₁ c₁ → P E₂ f₂ c₂ := by
  subst hT
  cases hf
  cases hc
  exact id

theorem exists_starRingAut_rankOne_conj_of_pe_eq
    {E : Type} [Field E] [cE : CMType E] [HasPrimitiveRoot5040 E]
    (pe₁ pe₂ : PlaceEmbedding E)
    (W : WeilData (WithPlaceEmbedding E pe₁))
    (hpe : pe₂ = (CMType.conjBy (E := WithPlaceEmbedding E pe₁) starRingAut).toPlaceEmbedding)
    (s₀ : InfinitePlace (WithPlaceEmbedding E pe₁) → ℂ) :
    let E₁ := WithPlaceEmbedding E pe₁
    let E₂ := WithPlaceEmbedding E pe₂
    ∃ (q₂ : Eˣ) (W_bar : WeilData E₂)
      (t_bar : InfinitePlace E₂ → ℂ)
      (F_bar : @𝒮 E₂ _ _ W_bar Unit _ _ 1 (stdSpace E₂ Unit)),
      q₂.val * star q₂.val = 3 ∧
      (show E from @WeilData.j E₂ _ _ W_bar) =
        (-3 : E)⁻¹ * (show E from @WeilData.j E₁ _ _ W) ∧
      (show (𝔸f E)ˣ from @WeilData.α E₂ _ _ W_bar) =
        principalIdele q₂ * (show (𝔸f E)ˣ from @WeilData.α E₁ _ _ W) ∧
      (∀ z : 𝔸f E,
        starRingAut (@stdLattice.selfDualAddChar E₁ _ _ W z) =
          @stdLattice.selfDualAddChar E₂ _ _ W_bar z) ∧
      (∀ z : 𝔸f E, z ∈ Ô E →
        starRingAut (@stdLattice.semichar E₁ Unit _ _ W _ (fun _ : Unit ↦ z)) =
          @stdLattice.semichar E₂ Unit _ _ W_bar _ (fun _ : Unit ↦ z)) ∧
      (∀ w, s₀ w ≠ 0 → t_bar w ≠ 0) ∧
      F_bar ∈ @Space.finitePart E₂ _ _ W_bar Unit _ _ 1 (stdSpace E₂ Unit) ∧
      (∀ x : Unit → 𝔸f E₁,
        @Space.IsJetConjugateToPi E₁ _ _ W Unit _ _ 1 (stdSpace E₁ Unit)
          E₂ _ _ W_bar (stdSpace E₂ Unit) ((starRingAut : ℂ ≃+* ℂ) : ℂ →+* ℂ)
          (placeEquivOfRingEquiv E₁ starRingAut) s₀ t_bar
          (@Space.ϱ E₁ _ _ W Unit _ _ 1 (stdSpace E₁ Unit) (@finVec E₁ _ _ W Unit x)
            (@Space.vacElem E₁ _ _ W Unit _ _ 1 (stdSpace E₁ Unit)))
          (@Space.ϱ E₂ _ _ W_bar Unit _ _ 1 (stdSpace E₂ Unit) (@finVec E₂ _ _ W_bar Unit x) F_bar)) := by
  subst hpe
  have : HasPrimitiveRoot5040 (WithPlaceEmbedding E pe₁) :=
    ⟨HasPrimitiveRoot5040.exists_primitive_root (E := E)⟩
  let E₁ := WithPlaceEmbedding E pe₁
  let pe_bar : PlaceEmbedding E := (CMType.conjBy (E := E₁) starRingAut).toPlaceEmbedding
  let E_bar := WithPlaceEmbedding E₁ (CMType.conjBy (E := E₁) starRingAut).toPlaceEmbedding
  let E₂ := WithPlaceEmbedding E pe_bar
  have hT : E_bar = E₂ := rfl
  have hf : HEq (inferInstance : Field E_bar) (inferInstance : Field E₂) := HEq.rfl
  have hc : HEq (inferInstance : CMType E_bar) (inferInstance : CMType E₂) := HEq.rfl
  have h_tr := transport_cmField hT hf hc (fun E_t f_t c_t ↦
    ∀ (e_inf : InfinitePlace E₁ ≃ @InfinitePlace E_t f_t)
      (φ_af : 𝔸f E₁ → @𝔸f E_t f_t c_t.toNumberField)
      (φ_fld : E_t → E)
      (φ_id : (@𝔸f E_t f_t c_t.toNumberField)ˣ → (𝔸f E)ˣ),
      HEq e_inf (placeEquivOfRingEquiv E₁ starRingAut) →
      HEq φ_af (id : 𝔸f E₁ → 𝔸f E₁) →
      HEq φ_fld (id : E → E) →
      HEq φ_id (id : (𝔸f E)ˣ → (𝔸f E)ˣ) →
      ∃ (q₂ : Eˣ) (W_bar : @WeilData E_t f_t c_t) (t_bar : @InfinitePlace E_t f_t → ℂ)
        (F_bar : @𝒮 E_t f_t c_t W_bar Unit _ _ 1 (@stdSpace E_t f_t c_t Unit _ _)),
        q₂.val * star q₂.val = 3 ∧
        φ_fld (@WeilData.j E_t f_t c_t W_bar) = (-3 : E)⁻¹ * (show E from @WeilData.j E₁ _ _ W) ∧
        φ_id (@WeilData.α E_t f_t c_t W_bar) = principalIdele q₂ * (show (𝔸f E)ˣ from @WeilData.α E₁ _ _ W) ∧
        (∀ z : 𝔸f E,
          starRingAut (@stdLattice.selfDualAddChar E₁ _ _ W z) =
            @stdLattice.selfDualAddChar E_t f_t c_t W_bar (φ_af z)) ∧
        (∀ z : 𝔸f E, z ∈ Ô E →
          starRingAut (@stdLattice.semichar E₁ Unit _ _ W _ (fun _ : Unit ↦ z)) =
            @stdLattice.semichar E_t Unit f_t c_t W_bar _ (fun _ : Unit ↦ φ_af z)) ∧
        (∀ w : @InfinitePlace E_t f_t, s₀ (e_inf.symm w) ≠ 0 → t_bar w ≠ 0) ∧
        F_bar ∈ @Space.finitePart E_t f_t c_t W_bar Unit _ _ 1 (@stdSpace E_t f_t c_t Unit _ _) ∧
        (∀ x : Unit → 𝔸f E₁,
          @Space.IsJetConjugateToPi E₁ _ _ W Unit _ _ 1 (stdSpace E₁ Unit)
            E_t f_t c_t W_bar (@stdSpace E_t f_t c_t Unit _ _) ((starRingAut : ℂ ≃+* ℂ) : ℂ →+* ℂ)
            e_inf s₀ t_bar
            (@Space.ϱ E₁ _ _ W Unit _ _ 1 (stdSpace E₁ Unit) (@finVec E₁ _ _ W Unit x)
              (@Space.vacElem E₁ _ _ W Unit _ _ 1 (stdSpace E₁ Unit)))
            (@Space.ϱ E_t f_t c_t W_bar Unit _ _ 1 (@stdSpace E_t f_t c_t Unit _ _)
              (@finVec E_t f_t c_t W_bar Unit (φ_af ∘ x)) F_bar))) ?_
  · obtain ⟨q₂, W_bar, t_bar, F_bar, hf₃, hj, hα, hsd, hsemi, ht, hF, hJ⟩ :=
      h_tr (placeEquivOfRingEquiv E₁ starRingAut) id id id HEq.rfl HEq.rfl HEq.rfl HEq.rfl
    refine ⟨q₂, W_bar, t_bar, F_bar, hf₃, hj, hα, hsd, hsemi, fun w hw ↦ ht w ?_, hF, fun x ↦ hJ x⟩
    rw [placeEquivOfRingEquiv_starRingAut]
    exact hw
  · intro e_inf φ_af φ_fld φ_id he hφ hf_id hid_u
    have he' : e_inf = placeEquivOfRingEquiv E₁ starRingAut := eq_of_heq he
    have hφ' : φ_af = (id : 𝔸f E₁ → 𝔸f E_bar) := eq_of_heq hφ
    have hf_id' : φ_fld = (id : E_bar → E) := eq_of_heq hf_id
    have hid_u' : φ_id = (id : (𝔸f E_bar)ˣ → (𝔸f E)ˣ) := eq_of_heq hid_u
    subst he'; subst hφ'; subst hf_id'; subst hid_u'
    let : WeilData E₁ := W
    let f₃ : E₁ := (exists_norm_three_of_hasPrimitiveRoot5040 (E := E₁)).choose
    have hf₃_ne : f₃ ≠ 0 := (exists_norm_three_of_hasPrimitiveRoot5040 (E := E₁)).choose_spec.1
    have hf₃_mul : f₃ * star f₃ = 3 :=
      (exists_norm_three_of_hasPrimitiveRoot5040 (E := E₁)).choose_spec.2
    let f₃E : E := f₃
    obtain ⟨t_bar, F_bar, -, ht_bar, hF_bar, hJ_bar⟩ :=
      exists_starRingAut_rankOne_conj (E := E₁) (W := W) s₀
    exact ⟨Units.mk0 f₃E hf₃_ne, conjStarWeilData W, t_bar, F_bar, hf₃_mul, rfl, rfl,
      fun z ↦ conjStarWeilData_selfDualAddChar W z,
      fun z hz ↦ conjStarWeilData_semichar W (x := fun _ : Unit ↦ z) (fun _ ↦ hz),
      fun w hw ↦ ht_bar w (by rw [placeEquivOfRingEquiv_starRingAut] at hw; exact hw),
      hF_bar, fun x ↦ hJ_bar x⟩

/-- Abstract-field two-step composition with `starRingAut` on the left, keeping all `stdSpace`
and `IsJetConjugateToPi` unification at abstract `{E : Type}` (zero kernel unfolding of `P.E s`). -/
theorem exists_starRingAut_comp_pe
    {E : Type} [Field E] [CMType E] [WeilData E] [HasPrimitiveRoot5040 E]
    (pe₁ pe₂ : PlaceEmbedding E)
    (hpe : pe₂ = (CMType.conjBy (E := WithPlaceEmbedding E pe₁) starRingAut).toPlaceEmbedding)
    (W₁ : WeilData (WithPlaceEmbedding E pe₁))
    {σ₁ : ℂ ≃+* ℂ}
    {e₁ : InfinitePlace E ≃ InfinitePlace (WithPlaceEmbedding E pe₁)}
    {e₁₂ : InfinitePlace E ≃ InfinitePlace (WithPlaceEmbedding E pe₂)}
    (he : ∀ u : InfinitePlace E,
      (placeEquivOfRingEquiv (WithPlaceEmbedding E pe₁) starRingAut (e₁ u) : InfinitePlace E) = e₁₂ u)
    {s₀ : InfinitePlace E → ℂ} (hs₀ : ∀ w, s₀ w ≠ 0)
    {t₁ : InfinitePlace (WithPlaceEmbedding E pe₁) → ℂ} (ht₁ : ∀ w, t₁ w ≠ 0)
    (hsd₁ : ∀ z : 𝔸f E,
      σ₁ (stdLattice.selfDualAddChar E z) =
        @stdLattice.selfDualAddChar (WithPlaceEmbedding E pe₁) _ _ W₁ z)
    (hsemi₁ : ∀ z : 𝔸f E, z ∈ Ô E →
      σ₁ (stdLattice.semichar (E := E) (fun _ : Unit ↦ z)) =
        @stdLattice.semichar (WithPlaceEmbedding E pe₁) Unit _ _ W₁ _ (fun _ : Unit ↦ z))
    {F₁ : @𝒮 (WithPlaceEmbedding E pe₁) _ _ W₁ Unit _ _ 1 (stdSpace (WithPlaceEmbedding E pe₁) Unit)}
    (hF₁ : F₁ ∈ @Space.finitePart (WithPlaceEmbedding E pe₁) _ _ W₁ Unit _ _ 1
      (stdSpace (WithPlaceEmbedding E pe₁) Unit))
    (hJ₁ : ∀ x : Unit → 𝔸f E,
      @Space.IsJetConjugateToPi E _ _ _ Unit _ _ 1 (stdSpace E Unit)
        (WithPlaceEmbedding E pe₁) _ _ W₁ (stdSpace (WithPlaceEmbedding E pe₁) Unit)
        (σ₁ : ℂ →+* ℂ) e₁ s₀ t₁
        ((stdSpace E Unit).ϱ (finVec x) (stdSpace E Unit).vacElem)
        (@Space.ϱ (WithPlaceEmbedding E pe₁) _ _ W₁ Unit _ _ 1 (stdSpace (WithPlaceEmbedding E pe₁) Unit)
          (@finVec (WithPlaceEmbedding E pe₁) _ _ W₁ Unit x) F₁)) :
    let E₂ := WithPlaceEmbedding E pe₂
    ∃ (q₂ : Eˣ) (W₂ : WeilData E₂) (t₂ : InfinitePlace E₂ → ℂ)
      (F₁₂ : @𝒮 E₂ _ _ W₂ Unit _ _ 1 (stdSpace E₂ Unit)),
      q₂.val * star q₂.val = 3 ∧
      (show E from @WeilData.j E₂ _ _ W₂) =
        (-3 : E)⁻¹ * (show E from @WeilData.j (WithPlaceEmbedding E pe₁) _ _ W₁) ∧
      (show (𝔸f E)ˣ from @WeilData.α E₂ _ _ W₂) =
        principalIdele q₂ * (show (𝔸f E)ˣ from @WeilData.α (WithPlaceEmbedding E pe₁) _ _ W₁) ∧
      (∀ z : 𝔸f E,
        (starRingAut * σ₁ : ℂ ≃+* ℂ) (stdLattice.selfDualAddChar E z) =
          @stdLattice.selfDualAddChar E₂ _ _ W₂ z) ∧
      (∀ z : 𝔸f E, z ∈ Ô E →
        (starRingAut * σ₁ : ℂ ≃+* ℂ) (stdLattice.semichar (E := E) (fun _ : Unit ↦ z)) =
          @stdLattice.semichar E₂ Unit _ _ W₂ _ (fun _ : Unit ↦ z)) ∧
      (∀ w, t₂ w ≠ 0) ∧
      F₁₂ ∈ @Space.finitePart E₂ _ _ W₂ Unit _ _ 1 (stdSpace E₂ Unit) ∧
      (∀ x : Unit → 𝔸f E,
        @Space.IsJetConjugateToPi E _ _ _ Unit _ _ 1 (stdSpace E Unit)
          E₂ _ _ W₂ (stdSpace E₂ Unit) ((starRingAut * σ₁ : ℂ ≃+* ℂ) : ℂ →+* ℂ) e₁₂ s₀ t₂
          ((stdSpace E Unit).ϱ (finVec x) (stdSpace E Unit).vacElem)
          (@Space.ϱ E₂ _ _ W₂ Unit _ _ 1 (stdSpace E₂ Unit) (@finVec E₂ _ _ W₂ Unit x) F₁₂)) := by
  let E₁ := WithPlaceEmbedding E pe₁
  let E₂ := WithPlaceEmbedding E pe₂
  let e₂ : InfinitePlace E₁ ≃ InfinitePlace E₂ := placeEquivOfRingEquiv E₁ starRingAut
  obtain ⟨q₂, W₂, t₂, F₂, hf₃, hj, hα, hsd₂, hsemi₂, ht_bar, hF₂, hJ₂⟩ :=
    exists_starRingAut_rankOne_conj_of_pe_eq pe₁ pe₂ W₁ hpe t₁
  have ht₂ : ∀ w, t₂ w ≠ 0 := fun w ↦ ht_bar w (ht₁ w)
  have hsd_c (z : 𝔸f E) :
      (starRingAut * σ₁ : ℂ ≃+* ℂ) (stdLattice.selfDualAddChar E z) =
        @stdLattice.selfDualAddChar E₂ _ _ W₂ z :=
    (congrArg starRingAut (hsd₁ z)).trans (hsd₂ z)
  have hsemi_c (z : 𝔸f E) (hz : z ∈ Ô E) :
      (starRingAut * σ₁ : ℂ ≃+* ℂ) (stdLattice.semichar (E := E) (fun _ : Unit ↦ z)) =
        @stdLattice.semichar E₂ Unit _ _ W₂ _ (fun _ : Unit ↦ z) :=
    (congrArg starRingAut (hsemi₁ z hz)).trans (hsemi₂ z hz)
  obtain ⟨F₁₂, hF₁₂, hJ₁₂⟩ :=
    exists_rankOne_vacuum_comp_pe pe₁ pe₂ W₁ W₂ (e₁ := e₁) (e₂ := e₂) (e₁₂ := e₁₂) he
      hs₀ ht₁ ht₂ hsd₁ hsd₂ hsemi₁ hsemi₂ hF₁ hJ₁ hF₂ hJ₂
  exact ⟨q₂, W₂, t₂, F₁₂, hf₃, hj, hα, hsd_c, hsemi_c, ht₂, hF₁₂, hJ₁₂⟩

/-- **Unconditional `starRingAut` left-multiplication on ANY `IsPrincipalCosetTransition`:**
given ANY Leg-1 principal coset transition for `σ₀ : ℂ ≃+* ℂ`, composes with
`exists_starRingAut_rankOne_conj` on `E₀` (`π₂ = -1`, `b₂ = 1`, `q₂ = 1 - ζ₃`) to produce an
`IsPrincipalCosetTransition` for `starRingAut * σ₀` unconditionally! -/
theorem exists_principalCosetTransition_starRingAut_mul
    (P : Parameters k) (s : ℕ) {s₀ : P.Φ s → ℂ} (hs₀ : ∀ u : P.Φ s, s₀ u ≠ 0)
    (σ₀ : ℂ ≃+* ℂ)
    (π₀ : P.Fˣ) (b₀ : (𝔸f P.F)ˣ) (q₀ : (P.E s)ˣ)
    (W₀ : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding))
    (t₀ : InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding) → ℂ)
    (hleg1 : IsPrincipalCosetTransition P s s₀ σ₀ π₀ b₀ q₀ W₀ t₀) :
    ∃ (π₁ : P.Fˣ) (b₁ : (𝔸f P.F)ˣ) (q₁ : (P.E s)ˣ)
      (W₁ : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy (starRingAut * σ₀)).toPlaceEmbedding))
      (t₁ : InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy (starRingAut * σ₀)).toPlaceEmbedding) → ℂ),
      IsPrincipalCosetTransition P s s₀ (starRingAut * σ₀) π₁ b₁ q₁ W₁ t₁ := by
  let pe₁ := (CMType.conjBy (E := P.E s) σ₀).toPlaceEmbedding
  let pe₂ := (CMType.conjBy (E := P.E s) (starRingAut * σ₀)).toPlaceEmbedding
  let e₁ : P.Φ s ≃ InfinitePlace (WithPlaceEmbedding (P.E s) pe₁) := placeEquivOfRingEquiv (P.E s) σ₀
  let e₁₂ : P.Φ s ≃ InfinitePlace (WithPlaceEmbedding (P.E s) pe₂) :=
    placeEquivOfRingEquiv (P.E s) (starRingAut * σ₀)
  obtain ⟨hnorm₁, hj₁, hα₁, hsemi₁, ht₁, hJ₁_raw⟩ := hleg1
  obtain ⟨F₁, hF₁, hJ₁⟩ := (isRankOneVacuumJetConj_pe pe₁ e₁ W₀ t₀).1 hJ₁_raw
  have hsd₁ : ∀ z : 𝔸f (P.E s),
      σ₀ (stdLattice.selfDualAddChar (P.E s) z) =
        @stdLattice.selfDualAddChar (WithPlaceEmbedding (P.E s) pe₁) _ _ W₀ z :=
    selfDualAddChar_eq_of_principalCoset P s σ₀ W₀ hnorm₁ hj₁ hα₁
  obtain ⟨q₂, W₂, t₂, F₁₂, hf₃_mul, hj_bar, hα_bar, -, hsemi_c, ht₂, hF₁₂, hJ₁₂⟩ :=
    exists_starRingAut_comp_pe pe₁ pe₂ (conjBy_mul σ₀ starRingAut).symm W₀
      (e₁ := e₁) (e₁₂ := e₁₂) (fun u ↦ placeEquivOfRingEquiv_mul (E := P.E s) σ₀ starRingAut u)
      hs₀ ht₁ hsd₁ hsemi₁ hF₁ hJ₁
  have hnorm_c : (1 * b₀).val * star (1 * b₀).val =
      finAdeleIncl ℚ P.F (ERH.IntrinsicWeil.cyclotomicUnit (starRingAut * σ₀)).val.val *
        algebraMap P.F (𝔸f P.F) (-1 * π₀).val := by
    rw [cyclotomicUnit_mul σ₀ starRingAut, cyclotomicUnit_starRingAut]
    have hmul : ((-1 : (Ô ℚ)ˣ) * ERH.IntrinsicWeil.cyclotomicUnit σ₀).val.val =
        -(ERH.IntrinsicWeil.cyclotomicUnit σ₀).val.val := by
      simp
    rw [hmul, map_neg, one_mul, hnorm₁, Units.val_mul, Units.val_neg, Units.val_one]
    simp
  have hj_c : (show P.E s from @WeilData.j (WithPlaceEmbedding (P.E s) pe₂) _ _ W₂) *
        ((q₂ * q₀).val * star (q₂ * q₀).val) =
      (algebraMap P.F (P.E s) (-1 * π₀).val)⁻¹ * algebraMap P.F (P.E s) P.j₀ := by
    have h3_ne : (3 : P.E s) ≠ 0 := by norm_num
    rw [Units.val_mul, star_mul', Units.val_mul, Units.val_neg, Units.val_one, neg_mul, one_mul,
      map_neg, inv_neg]
    calc (show P.E s from @WeilData.j (WithPlaceEmbedding (P.E s) pe₂) _ _ W₂) *
          (q₂.val * q₀.val * (star q₂.val * star q₀.val))
        = ((-3 : P.E s)⁻¹ * (q₂.val * star q₂.val)) *
            ((show P.E s from @WeilData.j (WithPlaceEmbedding (P.E s) pe₁) _ _ W₀) *
              (q₀.val * star q₀.val)) := by rw [hj_bar]; ring
      _ = ((-3 : P.E s)⁻¹ * 3) *
            ((algebraMap P.F (P.E s) π₀.val)⁻¹ * algebraMap P.F (P.E s) P.j₀) := by
            rw [hf₃_mul, hj₁]
      _ = -(algebraMap P.F (P.E s) π₀.val)⁻¹ * algebraMap P.F (P.E s) P.j₀ := by
            field_simp [h3_ne]
  have hα_c : (show (𝔸f (P.E s))ˣ from @WeilData.α (WithPlaceEmbedding (P.E s) pe₂) _ _ W₂) =
      principalIdele (q₂ * q₀) * Units.map (finAdeleIncl P.F (P.E s)).toMonoidHom (1 * b₀) * P.α s := by
    rw [hα_bar, hα₁, map_mul, one_mul]
    apply Units.ext; simp only [Units.val_mul]; ring
  exact ⟨-1 * π₀, 1 * b₀, q₂ * q₀, W₂, t₂,
    ⟨hnorm_c, hj_c, hα_c, hsemi_c, ht₂, (isRankOneVacuumJetConj_pe pe₂ e₁₂ W₂ t₂).2 ⟨F₁₂, hF₁₂, hJ₁₂⟩⟩⟩

/-- Complex conjugation involution `Φ ↦ star ∘ Φ` on `P.BottomCMType`. -/
def conjBottomCMType (P : Parameters k) (Φ : P.BottomCMType) : P.BottomCMType :=
  ⟨Φ.1.image P.conjEmb, fun ψ ↦ by
    have hmem (τ : P.F →ₐ[ℚ] ℂ) : τ ∈ Φ.1.image P.conjEmb ↔ P.conjEmb τ ∈ Φ.1 := by
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨η, hη, rfl⟩; rwa [P.conjEmb_conjEmb]
      · intro h; exact ⟨P.conjEmb τ, h, P.conjEmb_conjEmb τ⟩
    rw [hmem ψ, hmem (P.conjEmb ψ), P.conjEmb_conjEmb]
    exact ⟨fun h1 h2 ↦ (Φ.2 ψ).1 h2 h1, fun h ↦ by_contra fun h' ↦ h ((Φ.2 ψ).2 h')⟩⟩

lemma mem_conjBottomCMType_iff (P : Parameters k) (Φ : P.BottomCMType) (φ : P.F →ₐ[ℚ] ℂ) :
    φ ∈ (conjBottomCMType P Φ).1 ↔ P.conjEmb φ ∈ Φ.1 := by
  simp only [conjBottomCMType, Finset.mem_image]
  constructor
  · rintro ⟨η, hη, rfl⟩; rwa [P.conjEmb_conjEmb]
  · intro h; exact ⟨P.conjEmb φ, h, P.conjEmb_conjEmb φ⟩

lemma conjBottomCMType_involutive (P : Parameters k) (Φ : P.BottomCMType) :
    conjBottomCMType P (conjBottomCMType P Φ) = Φ := by
  apply Subtype.ext
  ext φ
  rw [mem_conjBottomCMType_iff, mem_conjBottomCMType_iff, P.conjEmb_conjEmb]

lemma bottomCMTypeOfAut_starRingAut_mul (P : Parameters k) (σ : ℂ ≃+* ℂ) :
    bottomCMTypeOfAut P (starRingAut * σ) = conjBottomCMType P (bottomCMTypeOfAut P σ) := by
  apply Subtype.ext
  ext φ
  rw [mem_bottomCMTypeOfAut_iff, mem_conjBottomCMType_iff, mem_bottomCMTypeOfAut_iff]
  have h_eq :
      ((starRingAut * σ : ℂ ≃+* ℂ).symm.toRingHom.comp φ.toRingHom).toRatAlgHom =
        (σ.symm.toRingHom.comp (P.conjEmb φ).toRingHom).toRatAlgHom :=
    AlgHom.ext fun x ↦ rfl
  rw [h_eq]

/-- A bottom CM type `Φ` is **aligned at `P.basePlace`** if its unique embedding over `P.basePlace`
agrees with `P.vacuumBottomCMType`. Every `Φ` satisfies `IsAlignedAtBase P Φ` or
`IsAlignedAtBase P (conjBottomCMType P Φ)` (exclusively), halving the bottom-CM-type cosets from
`2 ^ [k : ℚ] - 2` down to `2 ^ ([k : ℚ] - 1) - 1`. -/
def IsAlignedAtBase (P : Parameters k) (Φ : P.BottomCMType) : Prop :=
  (P.existsUnique_mem_bottomCMType_of_embRow Φ P.basePlace).choose =
    (P.existsUnique_mem_bottomCMType_of_embRow P.vacuumBottomCMType P.basePlace).choose

lemma isAlignedAtBase_vacuum (P : Parameters k) :
    IsAlignedAtBase P P.vacuumBottomCMType := rfl

lemma isAlignedAtBase_conjBottomCMType_iff (P : Parameters k) (Φ : P.BottomCMType) :
    IsAlignedAtBase P (conjBottomCMType P Φ) ↔ ¬ IsAlignedAtBase P Φ := by
  set u₀ := (P.existsUnique_mem_bottomCMType_of_embRow P.vacuumBottomCMType P.basePlace).choose
  set u := (P.existsUnique_mem_bottomCMType_of_embRow Φ P.basePlace).choose
  set uc := (P.existsUnique_mem_bottomCMType_of_embRow (conjBottomCMType P Φ) P.basePlace).choose
  have hu₀ := (P.existsUnique_mem_bottomCMType_of_embRow P.vacuumBottomCMType P.basePlace).choose_spec.1
  have hu := (P.existsUnique_mem_bottomCMType_of_embRow Φ P.basePlace).choose_spec.1
  have huc_eq : uc = P.conjEmb u := by
    symm
    refine (P.existsUnique_mem_bottomCMType_of_embRow (conjBottomCMType P Φ) P.basePlace).choose_spec.2
      (P.conjEmb u) ⟨?_, ?_⟩
    · refine (mem_conjBottomCMType_iff P Φ (P.conjEmb u)).2 ?_
      have hu1 : u ∈ Φ.1 := hu.1
      rwa [P.conjEmb_conjEmb]
    · rw [P.embRow_conjEmb]; exact hu.2
  have hne : P.conjEmb u ≠ u := fun h ↦
    (Φ.2 u).1 hu.1 (by rw [h]; exact hu.1)
  have h_dich : u = u₀ ∨ u = P.conjEmb u₀ :=
    P.eq_or_eq_conjEmb_of_embRow_eq (hu.2.trans hu₀.2.symm)
  change uc = u₀ ↔ u ≠ u₀
  rw [huc_eq]
  rcases h_dich with hu_eq | hu_eq
  · rw [hu_eq] at hne ⊢
    exact ⟨fun h ↦ absurd h hne, fun h ↦ absurd rfl h⟩
  · rw [hu_eq, P.conjEmb_conjEmb]
    rw [hu_eq, P.conjEmb_conjEmb] at hne
    exact ⟨fun _ ↦ hne.symm, fun _ ↦ rfl⟩

/-- **Halved Milne §4 → Milne §3 reduction for `ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation`
(`2 ^ [k : ℚ] - 2 → 2 ^ ([k : ℚ] - 1) - 1` nontrivial aligned bottom-CM-type cosets):**
Requires bottom-CM-type coset transitions ONLY for `Φ` aligned at `P.basePlace` with
`Φ ≠ P.vacuumBottomCMType` (`0` for `k = ℚ`, **only `1` for real quadratic `k`!**), discharging
`P.vacuumBottomCMType` via `1` and ALL `2 ^ ([k : ℚ] - 1)` non-aligned cosets automatically via
`exists_principalCosetTransition_starRingAut_mul`! -/
theorem rawOneSidedCMThetaConjugation_of_tateReflex_and_alignedBottomCosets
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
      ∃ (π₀ : P.Fˣ) (b₀ : (𝔸f P.F)ˣ) (q₀ : (P.E s)ˣ)
        (W₀ : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy (σ_aligned Φ)).toPlaceEmbedding))
        (t₀ : InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy (σ_aligned Φ)).toPlaceEmbedding) → ℂ),
        IsPrincipalCosetTransition P s s₀ (σ_aligned Φ) π₀ b₀ q₀ W₀ t₀)
    (h_milne3 : ∀ (Φ : P.BottomCMType) (τ : ℂ ≃+* ℂ),
      let σ₀ := if IsAlignedAtBase P Φ then σ_aligned Φ else starRingAut * σ_aligned (conjBottomCMType P Φ)
      let E₀ := WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding
      let e₀ : P.Φ s ≃ InfinitePlace E₀ := placeEquivOfRingEquiv (P.E s) σ₀
      let e_τ : InfinitePlace E₀ ≃ InfinitePlace E₀ := placeEquivOfRingEquiv E₀ τ
      (hτ : ∀ x : CMType.reflexField E₀, τ (x.val : ℂ) = (x.val : ℂ)) →
        ∀ (π₀ : P.Fˣ) (b₀ : (𝔸f P.F)ˣ) (q₀ : (P.E s)ˣ)
          (W₀ : WeilData E₀) (t₀ : InfinitePlace E₀ → ℂ),
          IsPrincipalCosetTransition P s s₀ σ₀ π₀ b₀ q₀ W₀ t₀ →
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
    ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s s₀ F μ_emb := by
  let σ_rep : P.BottomCMType → (ℂ ≃+* ℂ) := fun Φ ↦
    if IsAlignedAtBase P Φ then σ_aligned Φ else starRingAut * σ_aligned (conjBottomCMType P Φ)
  have hσ_rep_one : σ_rep P.vacuumBottomCMType = 1 := by
    simp [σ_rep, isAlignedAtBase_vacuum, hσ_one]
  have hstar_bot : bottomCMTypeOfAut P starRingAut = conjBottomCMType P P.vacuumBottomCMType := by
    have h := bottomCMTypeOfAut_starRingAut_mul P 1
    rw [mul_one, bottomCMTypeOfAut_one] at h
    exact h
  have hσ_rep_star : σ_rep (bottomCMTypeOfAut P starRingAut) = starRingAut := by
    have hna : ¬ IsAlignedAtBase P (conjBottomCMType P P.vacuumBottomCMType) := by
      rw [isAlignedAtBase_conjBottomCMType_iff]
      exact not_not.2 (isAlignedAtBase_vacuum P)
    simp only [σ_rep, hstar_bot, ite_eq_right hna, conjBottomCMType_involutive, hσ_one, mul_one]
  have hσ_rep_all (Φ : P.BottomCMType) : bottomCMTypeOfAut P (σ_rep Φ) = Φ := by
    by_cases hA : IsAlignedAtBase P Φ
    · simp only [σ_rep, ite_eq_left hA]
      exact hσ_aligned Φ hA
    · simp only [σ_rep, ite_eq_right hA]
      have hAc : IsAlignedAtBase P (conjBottomCMType P Φ) :=
        (isAlignedAtBase_conjBottomCMType_iff P Φ).2 hA
      rw [bottomCMTypeOfAut_starRingAut_mul, hσ_aligned _ hAc, conjBottomCMType_involutive]
  have h_aligned_all (Φ : P.BottomCMType) (hA : IsAlignedAtBase P Φ) :
      ∃ (π₀ : P.Fˣ) (b₀ : (𝔸f P.F)ˣ) (q₀ : (P.E s)ˣ)
        (W₀ : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy (σ_aligned Φ)).toPlaceEmbedding))
        (t₀ : InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy (σ_aligned Φ)).toPlaceEmbedding) → ℂ),
        IsPrincipalCosetTransition P s s₀ (σ_aligned Φ) π₀ b₀ q₀ W₀ t₀ := by
    by_cases hv : Φ = P.vacuumBottomCMType
    · subst hv; rw [hσ_one]; exact exists_principalCosetTransition_one P s hs₀
    · exact h_coset Φ hA hv
  refine rawOneSidedCMThetaConjugation_of_tateReflex_and_nontrivialBottomCosets hs₀ σ_rep
    hσ_rep_one hσ_rep_star hσ_rep_all b_emb (fun Φ _ _ ↦ ?_) h_milne3
  by_cases hA : IsAlignedAtBase P Φ
  · have h_eq : σ_rep Φ = σ_aligned Φ := ite_eq_left hA
    rw [h_eq]
    exact h_aligned_all Φ hA
  · have h_eq : σ_rep Φ = starRingAut * σ_aligned (conjBottomCMType P Φ) := ite_eq_right hA
    rw [h_eq]
    have hAc : IsAlignedAtBase P (conjBottomCMType P Φ) :=
      (isAlignedAtBase_conjBottomCMType_iff P Φ).2 hA
    obtain ⟨π₀, b₀, q₀, W₀, t₀, hleg⟩ := h_aligned_all (conjBottomCMType P Φ) hAc
    exact exists_principalCosetTransition_starRingAut_mul P s hs₀ _ π₀ b₀ q₀ W₀ t₀ hleg

/-! ### Single-place sign-flip generation of ALL `2 ^ [k : ℚ]` bottom CM types (`≤ [k : ℚ] - 1` steps) -/

/-- The finite set of real places `ψ : InfinitePlace k` where `Φ` disagrees with
`P.vacuumBottomCMType`. -/
def flippedPlaces (P : Parameters k) (Φ : P.BottomCMType) : Finset (InfinitePlace k) :=
  Finset.univ.filter fun ψ : InfinitePlace k ↦
    (P.existsUnique_mem_bottomCMType_of_embRow Φ ψ).choose ≠
      (P.existsUnique_mem_bottomCMType_of_embRow P.vacuumBottomCMType ψ).choose

/-- Flip the bottom CM type `Φ` at the SINGLE real place `ψ : InfinitePlace k`. -/
def flipAtPlace (P : Parameters k) (ψ : InfinitePlace k) (Φ : P.BottomCMType) : P.BottomCMType :=
  P.galActCMType (P.signFlipAut (fun w ↦ if w = ψ then -1 else 1)) Φ

lemma flippedPlaces_eq_empty_iff (P : Parameters k) (Φ : P.BottomCMType) :
    flippedPlaces P Φ = ∅ ↔ Φ = P.vacuumBottomCMType := by
  constructor
  · intro h
    apply Subtype.ext
    ext φ
    let ψ := P.embRow φ
    have hnot : ψ ∉ flippedPlaces P Φ := h ▸ Finset.notMem_empty ψ
    simp only [flippedPlaces, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
    have huniq := (P.existsUnique_mem_bottomCMType_of_embRow Φ ψ).choose_spec
    have huniq0 := (P.existsUnique_mem_bottomCMType_of_embRow P.vacuumBottomCMType ψ).choose_spec
    constructor
    · intro hφ
      have hφ_eq : φ = (P.existsUnique_mem_bottomCMType_of_embRow Φ ψ).choose :=
        huniq.2 φ ⟨hφ, rfl⟩
      rw [hφ_eq, hnot]
      exact huniq0.1.1
    · intro hφ
      have hφ_eq : φ = (P.existsUnique_mem_bottomCMType_of_embRow P.vacuumBottomCMType ψ).choose :=
        huniq0.2 φ ⟨hφ, rfl⟩
      rw [hφ_eq, ← hnot]
      exact huniq.1.1
  · rintro rfl
    ext ψ
    simp [flippedPlaces]

lemma choose_flipAtPlace (P : Parameters k) (ψ w : InfinitePlace k) (Φ : P.BottomCMType) :
    (P.existsUnique_mem_bottomCMType_of_embRow (flipAtPlace P ψ Φ) w).choose =
      if w = ψ then
        P.conjEmb (P.existsUnique_mem_bottomCMType_of_embRow Φ w).choose
      else (P.existsUnique_mem_bottomCMType_of_embRow Φ w).choose := by
  let ε : InfinitePlace k → ℤˣ := fun x ↦ if x = ψ then -1 else 1
  set u := (P.existsUnique_mem_bottomCMType_of_embRow Φ w).choose
  have hu := (P.existsUnique_mem_bottomCMType_of_embRow Φ w).choose_spec.1
  have himg : P.galActEmb (P.signFlipAut ε) u ∈ (flipAtPlace P ψ Φ).1 :=
    Finset.mem_image_of_mem _ hu.1
  have hrow : P.embRow (P.galActEmb (P.signFlipAut ε) u) = w := by
    rw [P.galActEmb_signFlipAut, hu.2]
    split_ifs
    · exact hu.2
    · rw [P.embRow_conjEmb]; exact hu.2
  have hch : (P.existsUnique_mem_bottomCMType_of_embRow (flipAtPlace P ψ Φ) w).choose =
      P.galActEmb (P.signFlipAut ε) u :=
    ((P.existsUnique_mem_bottomCMType_of_embRow (flipAtPlace P ψ Φ) w).choose_spec.2 _
      ⟨himg, hrow⟩).symm
  rw [hch, P.galActEmb_signFlipAut, hu.2]
  by_cases hw : w = ψ
  · have hε : ε ψ ≠ 1 := by simp [ε]
    simp [hw, hε]
  · have hε : ε w = 1 := by simp [ε, hw]
    simp [hw, hε]

lemma flipAtPlace_involutive (P : Parameters k) (ψ : InfinitePlace k) (Φ : P.BottomCMType) :
    flipAtPlace P ψ (flipAtPlace P ψ Φ) = Φ := by
  apply Subtype.ext
  ext φ
  let w := P.embRow φ
  have h1 := choose_flipAtPlace P ψ w (flipAtPlace P ψ Φ)
  have h2 := choose_flipAtPlace P ψ w Φ
  have hch_eq :
      (P.existsUnique_mem_bottomCMType_of_embRow (flipAtPlace P ψ (flipAtPlace P ψ Φ)) w).choose =
        (P.existsUnique_mem_bottomCMType_of_embRow Φ w).choose := by
    rw [h1, h2]
    by_cases hw : w = ψ
    · simp [hw, P.conjEmb_conjEmb]
    · simp [hw]
  have huniqL := (P.existsUnique_mem_bottomCMType_of_embRow (flipAtPlace P ψ (flipAtPlace P ψ Φ)) w).choose_spec
  have huniqR := (P.existsUnique_mem_bottomCMType_of_embRow Φ w).choose_spec
  constructor
  · intro hφ
    rw [huniqL.2 φ ⟨hφ, rfl⟩, hch_eq]
    exact huniqR.1.1
  · intro hφ
    rw [huniqR.2 φ ⟨hφ, rfl⟩, ← hch_eq]
    exact huniqL.1.1

lemma flippedPlaces_flipAtPlace_of_mem (P : Parameters k) {ψ : InfinitePlace k} {Φ : P.BottomCMType}
    (hψ : ψ ∈ flippedPlaces P Φ) :
    flippedPlaces P (flipAtPlace P ψ Φ) = (flippedPlaces P Φ).erase ψ := by
  ext w
  simp only [flippedPlaces, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hψ ⊢
  rw [choose_flipAtPlace]
  by_cases hw : w = ψ
  · subst hw
    simp only [↓reduceIte, ne_eq, not_true_eq_false, false_and, iff_false, not_not]
    have hu := (P.existsUnique_mem_bottomCMType_of_embRow Φ w).choose_spec.1
    have hu0 := (P.existsUnique_mem_bottomCMType_of_embRow P.vacuumBottomCMType w).choose_spec.1
    have h_eq := (P.eq_or_eq_conjEmb_of_embRow_eq (hu.2.trans hu0.2.symm)).resolve_left hψ
    rw [h_eq, P.conjEmb_conjEmb]
  · simp [hw]

lemma isAlignedAtBase_flipAtPlace_of_ne (P : Parameters k) {ψ : InfinitePlace k} {Φ : P.BottomCMType}
    (hψ : ψ ≠ P.basePlace) (hA : IsAlignedAtBase P Φ) :
    IsAlignedAtBase P (flipAtPlace P ψ Φ) := by
  unfold IsAlignedAtBase at hA ⊢
  rw [choose_flipAtPlace, ite_eq_right hψ.symm]
  exact hA

/-- **Induction on Hamming weight: ALL `2 ^ [k : ℚ]` bottom-CM-type coset transitions follow from
ONLY single-place sign-flip transitions at real places `ψ ≠ P.basePlace` (`[k : ℚ] - 1` places)!** -/
theorem exists_all_principalCosetTransitions_of_singlePlaceFlips
    (P : Parameters k) (s : ℕ) {s₀ : P.Φ s → ℂ} (hs₀ : ∀ u : P.Φ s, s₀ u ≠ 0)
    (h_flip : ∀ (Φ : P.BottomCMType) (ψ : InfinitePlace k),
      IsAlignedAtBase P Φ → ψ ≠ P.basePlace →
      ∀ (σ₁ : ℂ ≃+* ℂ) (π₁ : P.Fˣ) (b₁ : (𝔸f P.F)ˣ) (q₁ : (P.E s)ˣ)
        (W₁ : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₁).toPlaceEmbedding))
        (t₁ : InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₁).toPlaceEmbedding) → ℂ),
        bottomCMTypeOfAut P σ₁ = Φ →
        IsPrincipalCosetTransition P s s₀ σ₁ π₁ b₁ q₁ W₁ t₁ →
        ∃ (σ₂ : ℂ ≃+* ℂ) (π₂ : P.Fˣ) (b₂ : (𝔸f P.F)ˣ) (q₂ : (P.E s)ˣ)
          (W₂ : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy (σ₂ * σ₁)).toPlaceEmbedding))
          (t₂ : InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy (σ₂ * σ₁)).toPlaceEmbedding) → ℂ)
          (F₂ : @𝒮 (WithPlaceEmbedding (P.E s) (CMType.conjBy (σ₂ * σ₁)).toPlaceEmbedding)
            _ _ W₂ Unit _ _ 1 (stdSpace (WithPlaceEmbedding (P.E s) (CMType.conjBy (σ₂ * σ₁)).toPlaceEmbedding) Unit)),
          bottomCMTypeOfAut P (σ₂ * σ₁) = flipAtPlace P ψ Φ ∧
          b₂.val * star b₂.val =
            finAdeleIncl ℚ P.F (ERH.IntrinsicWeil.cyclotomicUnit σ₂).val.val *
              algebraMap P.F (𝔸f P.F) π₂.val ∧
          (show P.E s from @WeilData.j (WithPlaceEmbedding (P.E s) (CMType.conjBy (σ₂ * σ₁)).toPlaceEmbedding) _ _ W₂) *
              (q₂.val * star q₂.val) =
            (algebraMap P.F (P.E s) π₂.val)⁻¹ *
              (show P.E s from @WeilData.j (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₁).toPlaceEmbedding) _ _ W₁) ∧
          (show (𝔸f (P.E s))ˣ from @WeilData.α (WithPlaceEmbedding (P.E s) (CMType.conjBy (σ₂ * σ₁)).toPlaceEmbedding) _ _ W₂) =
            principalIdele q₂ * Units.map (finAdeleIncl P.F (P.E s)).toMonoidHom b₂ *
              (show (𝔸f (P.E s))ˣ from @WeilData.α (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₁).toPlaceEmbedding) _ _ W₁) ∧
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
      ∃ (σ₀ : ℂ ≃+* ℂ) (π₀ : P.Fˣ) (b₀ : (𝔸f P.F)ˣ) (q₀ : (P.E s)ˣ)
        (W₀ : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding))
        (t₀ : InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding) → ℂ),
        bottomCMTypeOfAut P σ₀ = Φ ∧
        IsPrincipalCosetTransition P s s₀ σ₀ π₀ b₀ q₀ W₀ t₀ := by
  have h_aligned : ∀ (n : ℕ) (Φ : P.BottomCMType),
      IsAlignedAtBase P Φ → (flippedPlaces P Φ).card = n →
      ∃ (σ₀ : ℂ ≃+* ℂ) (π₀ : P.Fˣ) (b₀ : (𝔸f P.F)ˣ) (q₀ : (P.E s)ˣ)
        (W₀ : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding))
        (t₀ : InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding) → ℂ),
        bottomCMTypeOfAut P σ₀ = Φ ∧
        IsPrincipalCosetTransition P s s₀ σ₀ π₀ b₀ q₀ W₀ t₀ := by
    intro n
    induction n with
    | zero =>
      intro Φ _ hcard
      have hΦ : Φ = P.vacuumBottomCMType :=
        (flippedPlaces_eq_empty_iff P Φ).1 (Finset.card_eq_zero.1 hcard)
      subst hΦ
      obtain ⟨π₀, b₀, q₀, W₀, t₀, htr⟩ := exists_principalCosetTransition_one P s hs₀
      exact ⟨1, π₀, b₀, q₀, W₀, t₀, bottomCMTypeOfAut_one P, htr⟩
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
      obtain ⟨σ₁, π₁, b₁, q₁, W₁, t₁, hσ₁, hleg1⟩ := ih Φ' hA' hcard'
      obtain ⟨σ₂, π₂, b₂, q₂, W₂, t₂, F₂, hσ₂, hnorm₂, hj₂, hα₂, hsemi₂, ht₂, hF₂, hJ₂⟩ :=
        h_flip Φ' ψ hA' hψ_ne_base σ₁ π₁ b₁ q₁ W₁ t₁ hσ₁ hleg1
      have hcomp :=
        exists_principalCosetTransition_comp P s hs₀ σ₁ σ₂ π₁ b₁ q₁ W₁ t₁ hleg1
          π₂ b₂ q₂ W₂ hnorm₂ hj₂ hα₂ hsemi₂ ht₂ (mem_finitePart_of_letI W₂ hF₂) hJ₂
      refine ⟨σ₂ * σ₁, π₂ * π₁, b₂ * b₁, q₂ * q₁, W₂, t₂, ?_, hcomp⟩
      rw [hσ₂, flipAtPlace_involutive]
  intro Φ
  by_cases hA : IsAlignedAtBase P Φ
  · exact h_aligned (flippedPlaces P Φ).card Φ hA rfl
  · have hAc : IsAlignedAtBase P (conjBottomCMType P Φ) :=
      (isAlignedAtBase_conjBottomCMType_iff P Φ).2 hA
    obtain ⟨σ₀, π₀, b₀, q₀, W₀, t₀, hσ₀, hleg⟩ :=
      h_aligned (flippedPlaces P (conjBottomCMType P Φ)).card (conjBottomCMType P Φ) hAc rfl
    obtain ⟨π₁, b₁, q₁, W₁, t₁, htr⟩ :=
      exists_principalCosetTransition_starRingAut_mul P s hs₀ σ₀ π₀ b₀ q₀ W₀ t₀ hleg
    refine ⟨starRingAut * σ₀, π₁, b₁, q₁, W₁, t₁, ?_, htr⟩
    rw [bottomCMTypeOfAut_starRingAut_mul, hσ₀, conjBottomCMType_involutive]

/-! ### §7C. Unconditional Integral Rosati Element on EVERY Conjugate CM Type + `MarkedRosatiGerms` Bridge -/

/-- For ANY CM field `E` with ANY `W : WeilData E`, `W.j⁻¹` is unconditionally integral over `ℤ`
(since `W.j⁻¹ = 1 - 2 * W.traceOne`). -/
lemma isIntegral_inv_j {E : Type*} [Field E] [CMType E] (W : WeilData E) :
    IsIntegral ℤ (W.j⁻¹ : E) := by
  have h1 : (W.j⁻¹ : E) = 1 - (1 + 1) * ((1 - W.j⁻¹) / 2) := by ring
  rw [h1]
  exact isIntegral_one.sub ((isIntegral_one.add isIntegral_one).mul W.isIntegral_traceOne)

/-- For ANY CM field `E` with ANY `W : WeilData E` (including EVERY mixed conjugate CM type `E₀`),
the integral element `b := ⟨W.j⁻¹, isIntegral_inv_j W⟩ : 𝓞 E` unconditionally satisfies
`Φ i (b : E) ≠ Φ j (star (b : E))` for ALL `i j : InfinitePlace E` (strictly opposite imaginary
parts: `(Φ i W.j⁻¹).im < 0 < (Φ j (star W.j⁻¹)).im`). -/
lemma phi_inv_j_ne_phi_star_inv_j {E : Type*} [Field E] [CMType E] (W : WeilData E)
    (i j : InfinitePlace E) :
    Φ i (W.j⁻¹ : E) ≠ Φ j (star (W.j⁻¹ : E)) := by
  intro heq
  have hi_neg : (Φ i (W.j⁻¹ : E)).im < 0 := by
    rw [map_inv₀, Complex.inv_im]
    exact div_neg_of_neg_of_pos (neg_lt_zero.2 (W.im_pos i))
      (Complex.normSq_pos.2 ((map_ne_zero (Φ i)).2 W.j_ne_zero))
  have hj_pos : 0 < (Φ j (star (W.j⁻¹ : E))).im := by
    rw [map_star_complex, Complex.star_def, Complex.conj_im, map_inv₀, Complex.inv_im, neg_div,
      neg_neg]
    exact div_pos (W.im_pos j)
      (Complex.normSq_pos.2 ((map_ne_zero (Φ j)).2 W.j_ne_zero))
  have him := congrArg Complex.im heq
  linarith

open CategoryTheory AlgebraicGeometry Variety in
/-- **Direct zero-power-series `MarkedRosatiGerms` discharge for ANY reflex-fixing `τ` on ANY
CM field `E` (including every mixed conjugate CM type `E₀`) and ANY `(W₀, W₁ : WeilData E)`:**
automatically supplies the integral Rosati element `b := ⟨W₀.j⁻¹, isIntegral_inv_j W₀⟩ : 𝓞 E` with
`hab := phi_inv_j_ne_phi_star_inv_j W₀` and transports
`New.MarkedFrame.isJetConjugateToPi_finVec_of_conjugate_formalPoints_and_scalarReciprocity` along
`(cE.conjBy τ).toPlaceEmbedding = cE.toPlaceEmbedding` directly into the exact Leg-2 goal
`∀ x : Unit → 𝔸f E, IsJetConjugateToPi τ (placeEquivOfRingEquiv E τ) t₀ t (ϱ (finVec x) vacElem) (ϱ (finVec x) F_τ)`
consumed by `rawOneSidedCMThetaConjugation_of_tateReflex_and_nontrivialBottomCosets`! -/
theorem exists_reflex_jetConj_of_conjugate_formalPoints_and_scalarReciprocity
    {E O ι : Type} [Field E] [cE : CMType E] [CommRing O] [ValuativeArc O]
    {A T : Over (Spec ⟨O⟩)} [IsAbelianScheme A] [IsAbelianScheme T] [ModuleObj (𝓞 E) A]
    (W₀ W₁ : WeilData E)
    (τ : ℂ ≃+* ℂ)
    (hτ : ∀ x : CMType.reflexField E, τ (x.val : ℂ) = (x.val : ℂ))
    (hsd : ∀ z : 𝔸f E,
      τ (@stdLattice.selfDualAddChar E _ _ W₀ z) = @stdLattice.selfDualAddChar E _ _ W₁ z)
    (hsemi : ∀ z : 𝔸f E, z ∈ Ô E →
      τ (@stdLattice.semichar E Unit _ _ W₀ _ (fun _ : Unit ↦ z)) =
        @stdLattice.semichar E Unit _ _ W₁ _ (fun _ : Unit ↦ z))
    {U U' : Uniformisation A (InfinitePlace E × Unit → ℂ)}
    {V V' : Uniformisation T (Fin 2 × (InfinitePlace E × Unit) → ℂ)}
    {N : LineBundle A.left ι}
    {χ χ' : (InfinitePlace E × Unit → ℂ) → ℂ} {θ θ' : (InfinitePlace E × Unit → ℂ) → ι → ℂ}
    {t₀ t : InfinitePlace E → ℂ}
    (H : HasThetaCoords U.lattice (atGeneric U.expMap) N
      (pullForm ((1 : ℕ) • ContinuousLinearMap.id ℂ _) (fockForm _)) χ θ)
    (H' : HasThetaCoords U'.lattice (atGeneric U'.expMap) N
      (pullForm ((1 : ℕ) • ContinuousLinearMap.id ℂ _) (fockForm _)) χ' θ')
    (s_sec : N.H0 O) {c₁ c₂ : ℂ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hs₁ : Variety.thetaEval H s_sec =
      c₁ • @Space.entireTheta E _ _ W₀ Unit _ _ 1 (stdSpace E Unit)
        (@Space.vacElem E _ _ W₀ Unit _ _ 1 (stdSpace E Unit)))
    (hs₂ : Variety.thetaEval H' s_sec =
      c₂ • @Space.entireTheta E _ _ W₁ Unit _ _ 1 (stdSpace E Unit)
        (@Space.vacElem E _ _ W₁ Unit _ _ 1 (stdSpace E Unit)))
    (px py : T ⟶ A)
    (hx : ∀ z, V.expMap z ≫ px = U.expMap (fun i ↦ z (0, i)))
    (hy : ∀ z, V.expMap z ≫ py = U.expMap (fun i ↦ z (1, i)))
    (hx' : ∀ z, V'.expMap z ≫ px = U'.expMap (fun i ↦ z (0, i)))
    (hy' : ∀ z, V'.expMap z ≫ py = U'.expMap (fun i ↦ z (1, i)))
    (he : ∀ (b : 𝓞 E) z, U.expMap (cmActionFock E Unit b z) = b • U.expMap z)
    (he' : ∀ (b : 𝓞 E) z, U'.expMap (cmActionFock E Unit b z) = b • U'.expMap z)
    (h_cub_pic : ∀ N_tor : ℕ, 1 ≤ N_tor →
      (N.pow (N_tor ^ 2)).picClass = (N.pull (N_tor • 𝟙 A).left).picClass)
    (h_ros_pic :
      let b : 𝓞 E := ⟨W₀.j⁻¹, isIntegral_inv_j W₀⟩
      N.picClass.pairing (b • px) py = N.picClass.pairing px (star b • py))
    (i : ι) (hi : θ 0 i ≠ 0) (hi' : θ' 0 i ≠ 0)
    {x₀ x₀' : Spec (CommRingCat.of (MvPowerSeries (InfinitePlace E × Unit) ℂ)) ⟶ A.left}
    (hx₀ : LandsIn x₀ (((N.pull (2 • 𝟙 A).left).mul (N.pow 4).inv).opens (i, fun _ ↦ i)))
    (hx₀' : LandsIn x₀' (((N.pull (2 • 𝟙 A).left).mul (N.pow 4).inv).opens (i, fun _ ↦ i)))
    (hread₀ : New.MarkedFrame.ReadsMarkedGerms (atGeneric U.expMap) (fun p ↦ t₀ p.1) x₀)
    (hread₀' : New.MarkedFrame.ReadsMarkedGerms (atGeneric U'.expMap) (fun p ↦ t p.1) x₀')
    (hconj₀ :
      let e := placeEquivOfRingEquiv E τ
      specMap (MvPowerSeries.map (τ : ℂ →+* ℂ)) ≫ x₀ =
        specMap (MvPowerSeries.rename (R := ℂ) (Prod.map e.symm id)).toRingHom ≫ x₀')
    {x₂ x₂' : Spec (CommRingCat.of (MvPowerSeries (Fin 2 × (InfinitePlace E × Unit)) ℂ)) ⟶ T.left}
    (hc₂_open : ∀ a c : 𝓞 E, LandsIn x₂ ((a • px + c • py).left ⁻¹ᵁ N.opens i))
    (hc₂'_open : ∀ a c : 𝓞 E, LandsIn x₂' ((a • px + c • py).left ⁻¹ᵁ N.opens i))
    (hread₂ : New.MarkedFrame.ReadsMarkedGerms (atGeneric V.expMap) (fun u ↦ t₀ u.2.1) x₂)
    (hread₂' : New.MarkedFrame.ReadsMarkedGerms (atGeneric V'.expMap) (fun u ↦ t u.2.1) x₂')
    (hconj₂ :
      let e := placeEquivOfRingEquiv E τ
      specMap (MvPowerSeries.map (τ : ℂ →+* ℂ)) ≫ x₂ =
        specMap (MvPowerSeries.rename (R := ℂ) (Prod.map id (Prod.map e.symm id))).toRingHom ≫ x₂')
    (f : (MvPowerSeries (InfinitePlace E × Unit) ℂ)ˣ)
    (hf : New.MarkedFrame.ReadsNormalizedCoord (fun z ↦ θ z i) (fun p ↦ t₀ p.1) f)
    (f' : (MvPowerSeries (InfinitePlace E × Unit) ℂ)ˣ)
    (hf' : New.MarkedFrame.ReadsNormalizedCoord (fun z ↦ θ' z i) (fun p ↦ t p.1) f')
    (h_scalar :
      let e : InfinitePlace E ≃ InfinitePlace E := placeEquivOfRingEquiv E τ
      ∀ γ : Unit → E,
        ∃ (γ' : Unit → E)
          (_ : @finiteImage E Unit _ cE W₀ γ - @finiteImage E Unit _ cE W₁ γ' ∈ stdLattice E Unit)
          (N_tor : ℕ) (_ : 1 ≤ N_tor) (j : ι)
          (x_γ x_γ' : Spec (CommRingCat.of (MvPowerSeries (InfinitePlace E × Unit) ℂ)) ⟶ A.left)
          (B_γ B_γ' : (MvPowerSeries (InfinitePlace E × Unit) ℂ)ˣ),
          N_tor • @realImage E Unit _ cE W₀ (-γ) ∈ U.lattice ∧
          N_tor • @realImage E Unit _ cE W₁ (-γ') ∈ U'.lattice ∧
          θ (@realImage E Unit _ cE W₀ (-γ)) j ≠ 0 ∧
          θ' (@realImage E Unit _ cE W₁ (-γ')) j ≠ 0 ∧
          LandsIn x_γ (N.opens j) ∧
          LandsIn x_γ' (N.opens j) ∧
          LandsIn x_γ (((N.pull (N_tor • 𝟙 A).left).mul (N.pow (N_tor ^ 2)).inv).opens (i, fun _ ↦ j)) ∧
          LandsIn x_γ' (((N.pull (N_tor • 𝟙 A).left).mul (N.pow (N_tor ^ 2)).inv).opens (i, fun _ ↦ j)) ∧
          New.MarkedFrame.ReadsMarkedGerms (fun z ↦ atGeneric U.expMap (z + @realImage E Unit _ cE W₀ (-γ)))
            (fun p ↦ t₀ p.1) x_γ ∧
          New.MarkedFrame.ReadsMarkedGerms (fun z ↦ atGeneric U'.expMap (z + @realImage E Unit _ cE W₁ (-γ')))
            (fun p ↦ t p.1) x_γ' ∧
          specMap (MvPowerSeries.map (τ : ℂ →+* ℂ)) ≫ x_γ =
            specMap (MvPowerSeries.rename (R := ℂ) (Prod.map e.symm id)).toRingHom ≫ x_γ' ∧
          New.MarkedFrame.ReadsNormalizedCoord
            ((fockForm _).thetaShift (@realImage E Unit _ cE W₀ (-γ)) (fun w ↦ θ w j))
            (fun p ↦ t₀ p.1) B_γ ∧
          New.MarkedFrame.ReadsNormalizedCoord
            ((fockForm _).thetaShift (@realImage E Unit _ cE W₁ (-γ')) (fun w ↦ θ' w j))
            (fun p ↦ t p.1) B_γ' ∧
          τ ((fockForm _).thetaShift (@realImage E Unit _ cE W₀ (-γ)) (fun w ↦ θ w j) 0) =
            ((@stdLattice.selfDualAddChar E _ cE W₁
              (stdLattice.half (E := E) *
                star (@finiteImage E Unit _ cE W₀ γ - @finiteImage E Unit _ cE W₁ γ') ⬝ᵥ
                @finiteImage E Unit _ cE W₁ γ') : ℂ)⁻¹ *
              (@stdLattice.semichar E Unit _ cE W₁ _
                (@finiteImage E Unit _ cE W₀ γ - @finiteImage E Unit _ cE W₁ γ'))⁻¹) *
            ((fockForm _).thetaShift (@realImage E Unit _ cE W₁ (-γ')) (fun w ↦ θ' w j) 0)) :
    ∃ F_τ : @𝒮 E _ cE W₁ Unit _ _ 1 (stdSpace E Unit),
      F_τ ∈ @Space.finitePart E _ cE W₁ Unit _ _ 1 (stdSpace E Unit) ∧
      ∀ x : Unit → 𝔸f E,
        @Space.IsJetConjugateToPi E _ cE W₀ Unit _ _ 1 (stdSpace E Unit)
          E _ cE W₁ (stdSpace E Unit) (τ : ℂ →+* ℂ) (placeEquivOfRingEquiv E τ) t₀ t
          (@Space.ϱ E _ cE W₀ Unit _ _ 1 (stdSpace E Unit) (@finVec E _ cE W₀ Unit x)
            (@Space.vacElem E _ cE W₀ Unit _ _ 1 (stdSpace E Unit)))
          (@Space.ϱ E _ cE W₁ Unit _ _ 1 (stdSpace E Unit) (@finVec E _ cE W₁ Unit x) F_τ) := by
  let : WeilData E := W₀
  have hpe : (cE.conjBy τ).toPlaceEmbedding = cE.toPlaceEmbedding :=
    (conjBy_toPlaceEmbedding_eq_self_iff_fixes_reflexField (E := E) τ).2 hτ
  have h_cE_conj :
      WithPlaceEmbedding.instCMType (E := E) (pe' := (cE.conjBy τ).toPlaceEmbedding) = cE := by
    have h_cm : WithPlaceEmbedding.instCMType (E := E) (pe' := cE.toPlaceEmbedding) = cE := by
      rcases cE with ⟨_, _, _⟩; rfl
    rw [hpe]; exact h_cm
  let b : 𝓞 E := ⟨W₀.j⁻¹, isIntegral_inv_j W₀⟩
  have hab : ∀ i j : InfinitePlace E, Φ i (b : E) ≠ Φ j (star (b : E)) :=
    phi_inv_j_ne_phi_star_inv_j W₀
  have h_lift :
      ∀ (cE' : CMType E),
        cE' = @WithPlaceEmbedding.instCMType E _ cE (cE.conjBy τ).toPlaceEmbedding →
        ∀ (W' : @WeilData E _ cE')
          (_ : ∀ z : 𝔸f E, τ (@stdLattice.selfDualAddChar E _ cE W₀ z) =
            @stdLattice.selfDualAddChar E _ cE' W' z)
          (_ : ∀ z : 𝔸f E, z ∈ Ô E →
            τ (@stdLattice.semichar E Unit _ cE W₀ _ (fun _ : Unit ↦ z)) =
              @stdLattice.semichar E Unit _ cE' W' _ (fun _ : Unit ↦ z))
          (U'' : Uniformisation A (InfinitePlace E × Unit → ℂ))
          (V'' : Uniformisation T (Fin 2 × (InfinitePlace E × Unit) → ℂ))
          (χ'' : (InfinitePlace E × Unit → ℂ) → ℂ)
          (θ'' : (InfinitePlace E × Unit → ℂ) → ι → ℂ)
          (H'' : HasThetaCoords U''.lattice (atGeneric U''.expMap) N
            (pullForm ((1 : ℕ) • ContinuousLinearMap.id ℂ _) (fockForm _)) χ'' θ'')
          (_ : Variety.thetaEval H'' s_sec =
            c₂ • @Space.entireTheta E _ cE' W' Unit _ _ 1 (@stdSpace E _ cE' Unit _ _)
              (@Space.vacElem E _ cE' W' Unit _ _ 1 (@stdSpace E _ cE' Unit _ _)))
          (_ : ∀ z, V''.expMap z ≫ px = U''.expMap (fun i ↦ z (0, i)))
          (_ : ∀ z, V''.expMap z ≫ py = U''.expMap (fun i ↦ z (1, i)))
          (_ : ∀ (b' : 𝓞 E) z,
            U''.expMap (@cmActionFock E Unit _ cE' ⟨(b' : E), b'.2⟩ z) = b' • U''.expMap z)
          (_ : θ'' 0 i ≠ 0)
          (_ : New.MarkedFrame.ReadsMarkedGerms (atGeneric U''.expMap) (fun p ↦ t p.1) x₀')
          (_ : New.MarkedFrame.ReadsMarkedGerms (atGeneric V''.expMap) (fun u ↦ t u.2.1) x₂')
          (_ : New.MarkedFrame.ReadsNormalizedCoord (fun z ↦ θ'' z i) (fun p ↦ t p.1) f')
          (_ :
            let e : InfinitePlace E ≃ InfinitePlace E := @placeEquivOfRingEquiv E _ cE τ
            ∀ γ : Unit → E,
              ∃ (γ' : Unit → E)
                (_ : @finiteImage E Unit _ cE W₀ γ - @finiteImage E Unit _ cE' W' γ' ∈ stdLattice E Unit)
                (N_tor : ℕ) (_ : 1 ≤ N_tor) (j : ι)
                (x_γ x_γ' : Spec (CommRingCat.of (MvPowerSeries (InfinitePlace E × Unit) ℂ)) ⟶ A.left)
                (B_γ B_γ' : (MvPowerSeries (InfinitePlace E × Unit) ℂ)ˣ),
                N_tor • @realImage E Unit _ cE W₀ (-γ) ∈ U.lattice ∧
                N_tor • @realImage E Unit _ cE' W' (-γ') ∈ U''.lattice ∧
                θ (@realImage E Unit _ cE W₀ (-γ)) j ≠ 0 ∧
                θ'' (@realImage E Unit _ cE' W' (-γ')) j ≠ 0 ∧
                LandsIn x_γ (N.opens j) ∧
                LandsIn x_γ' (N.opens j) ∧
                LandsIn x_γ (((N.pull (N_tor • 𝟙 A).left).mul (N.pow (N_tor ^ 2)).inv).opens (i, fun _ ↦ j)) ∧
                LandsIn x_γ' (((N.pull (N_tor • 𝟙 A).left).mul (N.pow (N_tor ^ 2)).inv).opens (i, fun _ ↦ j)) ∧
                New.MarkedFrame.ReadsMarkedGerms (fun z ↦ atGeneric U.expMap (z + @realImage E Unit _ cE W₀ (-γ)))
                  (fun p ↦ t₀ p.1) x_γ ∧
                New.MarkedFrame.ReadsMarkedGerms (fun z ↦ atGeneric U''.expMap (z + @realImage E Unit _ cE' W' (-γ')))
                  (fun p ↦ t p.1) x_γ' ∧
                specMap (MvPowerSeries.map (τ : ℂ →+* ℂ)) ≫ x_γ =
                  specMap (MvPowerSeries.rename (R := ℂ) (Prod.map e.symm id)).toRingHom ≫ x_γ' ∧
                New.MarkedFrame.ReadsNormalizedCoord
                  ((fockForm _).thetaShift (@realImage E Unit _ cE W₀ (-γ)) (fun w ↦ θ w j))
                  (fun p ↦ t₀ p.1) B_γ ∧
                New.MarkedFrame.ReadsNormalizedCoord
                  ((fockForm _).thetaShift (@realImage E Unit _ cE' W' (-γ')) (fun w ↦ θ'' w j))
                  (fun p ↦ t p.1) B_γ' ∧
                τ ((fockForm _).thetaShift (@realImage E Unit _ cE W₀ (-γ)) (fun w ↦ θ w j) 0) =
                  ((@stdLattice.selfDualAddChar E _ cE' W'
                    (stdLattice.half (E := E) *
                      star (@finiteImage E Unit _ cE W₀ γ - @finiteImage E Unit _ cE' W' γ') ⬝ᵥ
                      @finiteImage E Unit _ cE' W' γ') : ℂ)⁻¹ *
                    (@stdLattice.semichar E Unit _ cE' W' _
                      (@finiteImage E Unit _ cE W₀ γ - @finiteImage E Unit _ cE' W' γ'))⁻¹) *
                  ((fockForm _).thetaShift (@realImage E Unit _ cE' W' (-γ')) (fun w ↦ θ'' w j) 0)),
          ∀ x : Unit → 𝔸f E,
            @Space.IsJetConjugateToPi E _ cE W₀ Unit _ _ 1 (@stdSpace E _ cE Unit _ _)
              E _ cE' W' (@stdSpace E _ cE' Unit _ _) (τ : ℂ →+* ℂ) (@placeEquivOfRingEquiv E _ cE τ) t₀ t
              (@Space.ϱ E _ cE W₀ Unit _ _ 1 (@stdSpace E _ cE Unit _ _) (@finVec E _ cE W₀ Unit x)
                (@Space.vacElem E _ cE W₀ Unit _ _ 1 (@stdSpace E _ cE Unit _ _)))
              (@Space.ϱ E _ cE' W' Unit _ _ 1 (@stdSpace E _ cE' Unit _ _) (@finVec E _ cE' W' Unit x)
                ((c₂ / τ c₁) • @Space.vacElem E _ cE' W' Unit _ _ 1 (@stdSpace E _ cE' Unit _ _))) := by
    rintro _ rfl W' hsd' hsemi' U'' V'' χ'' θ'' H'' hs₂' hx'' hy'' he'' hi'' hread₀'' hread₂'' hf'' h_sc'
    exact @New.MarkedFrame.isJetConjugateToPi_finVec_of_conjugate_formalPoints_and_scalarReciprocity
      E O ι _ cE W₀ _ _ A T _ _ _ τ W' hsd' hsemi'
      U V U'' V'' N χ θ χ'' θ'' t₀ t H H'' s_sec c₁ c₂ hc₁ hc₂ hs₁ hs₂'
      px py hx hy hx'' hy'' he he'' h_cub_pic b hab h_ros_pic
      i hi hi'' x₀ x₀' hx₀ hx₀' hread₀ hread₀'' hconj₀
      x₂ x₂' hc₂_open hc₂'_open hread₂ hread₂'' hconj₂ f hf f' hf'' h_sc'
  exact ⟨(c₂ / τ c₁) • @Space.vacElem E _ cE W₁ Unit _ _ 1 (stdSpace E Unit),
    (@Space.finitePart E _ cE W₁ Unit _ _ 1 (stdSpace E Unit)).smul_mem _
      (@Space.vacElem_mem_finitePart E _ cE W₁ Unit _ _ 1 (stdSpace E Unit)),
    h_lift cE h_cE_conj.symm W₁ hsd hsemi U' V' χ' θ' H' hs₂ hx' hy' he' hi' hread₀' hread₂' hf' h_scalar⟩


/-- **Eventual-stage halved Milne §4 → Milne §3 delivery into `ERH.HasOneSidedConjugateDatum`**
requiring ONLY `2 ^ ([k : ℚ] - 1) - 1` aligned bottom-CM-type coset transitions (`0` for `k = ℚ`,
`1` for real quadratic `k`) + T10 reflex-Tate rank-1 conjugations (from some stage `s₁` on): -/
theorem eventually_hasOneSidedConjugateDatum_of_tateReflex_and_alignedBottomCosets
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
      ∃ (π₀ : P.Fˣ) (b₀ : (𝔸f P.F)ˣ) (q₀ : (P.E s)ˣ)
        (W₀ : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy (σ_aligned Φ)).toPlaceEmbedding))
        (t₀ : InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy (σ_aligned Φ)).toPlaceEmbedding) → ℂ),
        IsPrincipalCosetTransition P s (S.val s) (σ_aligned Φ) π₀ b₀ q₀ W₀ t₀)
    (h_milne3 : ∀ s : ℕ, s₁ ≤ s → ∀ (Φ : P.BottomCMType) (τ : ℂ ≃+* ℂ),
      let σ₀ := if IsAlignedAtBase P Φ then σ_aligned Φ else starRingAut * σ_aligned (conjBottomCMType P Φ)
      let E₀ := WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding
      let e₀ : P.Φ s ≃ InfinitePlace E₀ := placeEquivOfRingEquiv (P.E s) σ₀
      let e_τ : InfinitePlace E₀ ≃ InfinitePlace E₀ := placeEquivOfRingEquiv E₀ τ
      (hτ : ∀ x : CMType.reflexField E₀, τ (x.val : ℂ) = (x.val : ℂ)) →
        ∀ (π₀ : P.Fˣ) (b₀ : (𝔸f P.F)ˣ) (q₀ : (P.E s)ˣ)
          (W₀ : WeilData E₀) (t₀ : InfinitePlace E₀ → ℂ),
          IsPrincipalCosetTransition P s (S.val s) σ₀ π₀ b₀ q₀ W₀ t₀ →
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
  eventually_hasOneSidedConjugateDatum_of_rawShimura S F μ_emb hμ_avg fun s hs ↦
    rawOneSidedCMThetaConjugation_of_tateReflex_and_alignedBottomCosets (S.ne_zero s) σ_aligned
      hσ_one hσ_aligned (b_emb s) (h_coset s hs) (h_milne3 s hs)

end GeneralCosetComposition

end ERH.CMReciprocityTransport

end
