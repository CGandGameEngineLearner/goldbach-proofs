import Lib.ClassField.Places.ValuationSubrings
import Lib.General.NumberTheory.LargeResidueField
import Lib.General.NumberTheory.TotallyRealBase
import New.Derivatives.Divisibility.PatternCount
import New.Derivatives.Field.FrobeniusPatternAverage
import New.Derivatives.Vacuum.Divisibility
import New.Derivatives.Vacuum.PhysicalThetaTransport

/-!
# Constructing the Native PR `#1258` Pattern-Count Inputs on the Tree's Objects

Constructs the concrete algebraic, Galois, finite-field, Teichmüller-character, and span-closure
inputs of `ERH.PatternCountContract` directly on the tree's own objects (`E`, `InfinitePlace E`,
`FinPlace E`, `galoisClosureC E`, `frobAt E`, `placeOfEmb`, `embValRing`, `IsTorus`):

* `ERH.cmFieldWord E p` & `ERH.cmFieldWord_markEquiv E p`: constructs the actual `ERH.NativeCMWord`
  on `E →+* ℂ` for **any** CM number field `E` and any prime `p` (via `New.galoisClosureC E`,
  `New.frobAt E`, `starRingEnd ℂ`, and `New.PlaceEmbedding.Φ`), with exact bijection
  `(cmFieldWord E p).Mark ≃ NumberField.InfinitePlace E`.
* `ERH.cmFieldWord_placeOfEmb_partner`: proves unconditionally that every exit `e` of
  `ERH.cmFieldWord E p` satisfies
  `placeOfEmb (ιₚ ∘ Φ (partner e τ)) = star (placeOfEmb (ιₚ ∘ Φ τ))` (discharging `h_conj` in
  `ERH.omega_ofSplitPlaces_mem_raises_of_patternCountContract`).
* `ERH.TranslatedCommonFrame.of_span_embValRing`: lifts `erh-17`'s Common-Frame representation
  eq. (7) from individual finite translates (with common polarization multiplier `N₀`) to their
  entire `embValRing`-span (`Submodule.span embValRing S_gen`, e.g. `standardData V δ`).
* `ERH.similitudeTorus` & `ERH.exists_compatible_teichmullerChars`: constructs the finite
  similitude torus subgroup `Γ ≤ (∀ i, (kI i)ˣ) × (∀ j, (kS j)ˣ × (kS j)ˣ) × (ZMod p)ˣ` with
  `Nat.Coprime (Nat.card Γ) p` and compatible injective Teichmüller characters `τI, τS, τP` into
  `ℂ_[p]ˣ` unconditionally for any finite residue fields `kI, kS`.
* `ERH.GeometricTorusInputs` & `ERH.patternCountContract_of_geometricTorusInputs`: packages ONLY
  the three irreducible geometric inputs (`Nl`, `U = D ^ p + p • H₀`, `hFsim`) + `ϖ, a, cc`
  (eliminating all 18 torus/Teichmüller fields in addition to `hquad`, `hradius`, `ht_norm`, `Y`,
  `recY`, `HasPatternForm`, and `h_rate`), and discharges `ERH.PatternCountContract`.
* `ERH.cmFieldTorusWord E p h_unram`, `ERH.cmFieldTorusEquiv`, canonical unique Teichmüller lifts
  (`ERH.teichmullerLift`, `ERH.teichmullerZMod`, `ERH.teichmullerOfEmb`, `ERH.teichmullerInert`,
  `ERH.teichmullerSplit`, `ERH.cmTorusWeight`, `ERH.cmTorusNorm`), and unified
  `ERH.CMFieldPatternInputs E p h_unram hp3 u` + `ERH.patternCountContract_of_cmFieldInputs`:
  canonical Frobenius-orbit decomposition directly on `ResField w` with zero `W`, `eMark`,
  `h_conj`, `kI/kS/τI/τS/τP/Γ/π/N/ϖ/a/cc`, or `Classical.choose` Teichmüller characters.
* `ERH.cmLatticePatternInputs` & `ERH.patternCountContract_cmLattice`: non-trivial geometric
  instantiation on any `C : New.CMLattice d` over any degree-2 CM field `E` inert at odd `p`.
* `ERH.TranslatedCommonFrame.of_thetaModel`, `ERH.patternCountContract_of_thetaModel`,
  `ERH.weightedSchurDivisibility_of_thetaModel`, and
  `ERH.weightedSchurDivisibility_of_thetaModel_cmFieldInputs`: wires `ERH.ThetaModel`
  (Fields 2 & 6) + `ERH.CMFieldPatternInputs` directly into `ERH.PatternCountContract` and
  `ERH.WeightedSchurDivisibility` (both on the exact primitive `ERH.ThetaModel` span for arbitrary
  `δ : 𝓞 P.F` and arbitrary `p`-integral per-place scale `s_eff`, and as an 8-line corollary on
  `P.standardData V 1` for `(P.frobExitSet s p, P.partner s p, P.frobPatternWeight s p)` at every
  good unramified odd prime `p ≥ 3`), feeding
  `New.omega_mem_raises_of_weightedSchurDivisibility_jetSeriesPi` directly.
-/

noncomputable section

open Finset MvPowerSeries New New.Raynaud New.CarryWeight NumberField
open scoped Classical

namespace ERH

/-! ## 1. Native CM Word on Any CM Number Field `E` (`galoisClosureC E` & `frobAt E`) -/

section CMFieldWord

variable (E : Type) [Field E] [CMType E] (p : ℕ) [hp : Fact p.Prime] [PadicPlace p]

private def cmFrobPerm : Equiv.Perm (E →+* ℂ) where
  toFun σ :=
    ((galoisClosureC E).val.comp ((frobAt E (p := p)).toAlgHom.comp
      (toGaloisClosureC E σ))).toRingHom
  invFun σ :=
    ((galoisClosureC E).val.comp ((frobAt E (p := p))⁻¹.toAlgHom.comp
      (toGaloisClosureC E σ))).toRingHom
  left_inv σ := by
    ext x
    have h_to : toGaloisClosureC E ((galoisClosureC E).val.comp ((frobAt E (p := p)).toAlgHom.comp
        (toGaloisClosureC E σ))).toRingHom x = (frobAt E (p := p)) (toGaloisClosureC E σ x) := rfl
    change (((frobAt E (p := p))⁻¹ (toGaloisClosureC E _ x) : galoisClosureC E) : ℂ) = σ x
    rw [h_to, ← AlgEquiv.mul_apply, inv_mul_cancel]
    rfl
  right_inv σ := by
    ext x
    have h_to : toGaloisClosureC E ((galoisClosureC E).val.comp ((frobAt E (p := p))⁻¹.toAlgHom.comp
        (toGaloisClosureC E σ))).toRingHom x = (frobAt E (p := p))⁻¹ (toGaloisClosureC E σ x) := rfl
    change (((frobAt E (p := p)) (toGaloisClosureC E _ x) : galoisClosureC E) : ℂ) = σ x
    rw [h_to, ← AlgEquiv.mul_apply, mul_inv_cancel]
    rfl

private theorem cmFrobPerm_iterate_apply (e : ℕ) (σ : E →+* ℂ) (x : E) :
    ((cmFrobPerm E p)^[e] σ) x = (((frobAt E (p := p) ^ e) (toGaloisClosureC E σ x) :
      galoisClosureC E) : ℂ) := by
  induction e generalizing σ with
  | zero => rfl
  | succ e ih =>
    rw [Function.iterate_succ_apply, ih]
    have h_to : toGaloisClosureC E (cmFrobPerm E p σ) x =
        (frobAt E (p := p)) (toGaloisClosureC E σ x) := rfl
    rw [h_to, pow_succ, AlgEquiv.mul_apply]

/-- **The native CM word on any CM number field `E` at a prime `p`:**
* `g` is the action of `New.frobAt E ∈ Gal(galoisClosureC E / ℚ)` on complex embeddings `E →+* ℂ`;
* `c` is complex conjugation `(starRingEnd ℂ).comp ·`;
* `mark σ` holds iff `σ = Φ (InfinitePlace.mk σ)` lies in the CM type of `E`. -/
def cmFieldWord : NativeCMWord (E →+* ℂ) where
  g := cmFrobPerm E p
  c σ := (starRingEnd ℂ).comp σ
  mark σ := σ = PlaceEmbedding.Φ (InfinitePlace.mk σ)
  hc σ := by ext x; simp
  comm σ := by
    ext x
    have h_star_to : toGaloisClosureC E ((starRingEnd ℂ).comp σ) x =
        star (toGaloisClosureC E σ x) := by
      apply Subtype.ext
      change star (σ x) = ((star (toGaloisClosureC E σ x) : galoisClosureC E) : ℂ)
      exact (map_star_complex (galoisClosureC E).val.toRingHom (toGaloisClosureC E σ x)).symm
    change star (((frobAt E (p := p)) (toGaloisClosureC E σ x) : galoisClosureC E) : ℂ) =
      (((frobAt E (p := p)) (toGaloisClosureC E ((starRingEnd ℂ).comp σ) x) :
        galoisClosureC E) : ℂ)
    rw [h_star_to]
    exact (map_star_complex
      ((galoisClosureC E).val.toRingHom.comp (frobAt E (p := p)).toRingHom)
      (toGaloisClosureC E σ x)).symm
  cm σ := by
    have h_mk : InfinitePlace.mk ((starRingEnd ℂ).comp σ) = InfinitePlace.mk σ :=
      InfinitePlace.mk_eq_iff.2 (Or.inr (by ext x; simp [ComplexEmbedding.conjugate]))
    have h_ne : PlaceEmbedding.Φ (InfinitePlace.mk σ) ≠
        (starRingEnd ℂ).comp (PlaceEmbedding.Φ (InfinitePlace.mk σ)) := by
      intro h_eq
      obtain ⟨y, hy⟩ : ∃ y : E, star y ≠ y := by
        by_contra h
        push Not at h
        exact IsCMField.complexConj_ne_one E (AlgEquiv.ext h)
      have h1 := RingHom.congr_fun h_eq y
      simp only [RingHom.comp_apply, starRingEnd_apply] at h1
      rw [← map_star_complex (PlaceEmbedding.Φ (InfinitePlace.mk σ)) y] at h1
      exact hy ((PlaceEmbedding.Φ (InfinitePlace.mk σ)).injective h1.symm)
    have h_cases : σ = PlaceEmbedding.Φ (InfinitePlace.mk σ) ∨
        (starRingEnd ℂ).comp σ = PlaceEmbedding.Φ (InfinitePlace.mk σ) := by
      have h := InfinitePlace.mk_eq_iff.1 (PlaceEmbedding.mk_Φ (InfinitePlace.mk σ)).symm
      rcases h with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (by rw [← h1]; ext x; simp [ComplexEmbedding.conjugate])
    rw [h_mk]
    constructor
    · intro h1 h2
      rw [h2, PlaceEmbedding.mk_Φ] at h1
      exact h_ne h1.symm
    · intro h2
      exact h_cases.resolve_left h2

/-- Exact bijection identifying the marked embeddings of `ERH.cmFieldWord E p` with
`NumberField.InfinitePlace E`. -/
def cmFieldWord_markEquiv : (cmFieldWord E p).Mark ≃ InfinitePlace E where
  toFun r := InfinitePlace.mk r.1
  invFun v := ⟨PlaceEmbedding.Φ v, by
    change PlaceEmbedding.Φ v = PlaceEmbedding.Φ (InfinitePlace.mk _)
    rw [PlaceEmbedding.mk_Φ]⟩
  left_inv r := Subtype.ext r.2.symm
  right_inv v := PlaceEmbedding.mk_Φ v

/-- **Unconditional conjugate-place partner identity on any CM number field `E`:**
for every `τ : InfinitePlace E` and every exit `e ∈ (cmFieldWord E p).exitTimes _`, the partner
place induced by `ιₚ ∘ Φ (partner e τ)` is `star (placeOfEmb (ιₚ ∘ Φ τ))` (discharging `h_conj`
of `ERH.omega_ofSplitPlaces_mem_raises_of_patternCountContract`). -/
theorem cmFieldWord_placeOfEmb_partner (τ : InfinitePlace E) (e : ℕ)
    (he : e ∈ (cmFieldWord E p).exitTimes ((cmFieldWord_markEquiv E p).symm τ)) :
    placeOfEmb (ιₚ.comp (PlaceEmbedding.Φ
        (cmFieldWord_markEquiv E p ((cmFieldWord E p).partner e
          ((cmFieldWord_markEquiv E p).symm τ))))) =
      star (placeOfEmb (ιₚ.comp (PlaceEmbedding.Φ τ))) := by
  let r₀ : (cmFieldWord E p).Mark := (cmFieldWord_markEquiv E p).symm τ
  have h_val : ((cmFieldWord E p).partner e r₀).1 =
      (starRingEnd ℂ).comp ((cmFrobPerm E p)^[e] (PlaceEmbedding.Φ τ)) :=
    (cmFieldWord E p).partner_val_of_mem_exitTimes he
  have h_phi_eq :
      PlaceEmbedding.Φ (cmFieldWord_markEquiv E p ((cmFieldWord E p).partner e r₀)) =
        (starRingEnd ℂ).comp ((cmFrobPerm E p)^[e] (PlaceEmbedding.Φ τ)) := by
    have h1 := ((cmFieldWord E p).partner e r₀).2
    change ((cmFieldWord E p).partner e r₀).1 =
      PlaceEmbedding.Φ (cmFieldWord_markEquiv E p ((cmFieldWord E p).partner e r₀)) at h1
    rw [← h1, h_val]
  have h_conj_emb :
      (starRingEnd ℂ).comp ((cmFrobPerm E p)^[e] (PlaceEmbedding.Φ τ)) =
        ((cmFrobPerm E p)^[e] (PlaceEmbedding.Φ τ)).comp (starRingEnd E) := by
    ext x
    simp only [RingHom.comp_apply, starRingEnd_apply]
    exact (map_star_complex ((cmFrobPerm E p)^[e] (PlaceEmbedding.Φ τ)) x).symm
  rw [h_phi_eq, h_conj_emb, ← RingHom.comp_assoc, placeOfEmb_comp_star]
  congr 1
  apply IsDedekindDomain.HeightOneSpectrum.ext
  ext x
  rw [mem_placeOfEmb, mem_placeOfEmb]
  let y : 𝓞 (galoisClosureC E) :=
    ⟨toGaloisClosureC E (PlaceEmbedding.Φ τ) (x : E),
      x.2.map (toGaloisClosureC E (PlaceEmbedding.Φ τ)).toRingHom.toIntAlgHom⟩
  have h_spec : ‖ιₚ (((cmFrobPerm E p)^[e] (PlaceEmbedding.Φ τ)) (x : E) -
      (PlaceEmbedding.Φ τ (x : E)) ^ (p ^ e))‖ < 1 := by
    rw [cmFrobPerm_iterate_apply]
    exact frobAtGal_pow_spec (galoisClosureC E) e y
  have h_pow_iff : ‖ιₚ ((PlaceEmbedding.Φ τ (x : E)) ^ (p ^ e))‖ < 1 ↔
      ‖ιₚ (PlaceEmbedding.Φ τ (x : E))‖ < 1 := by
    rw [map_pow, norm_pow]
    exact pow_lt_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero e hp.out.ne_zero)
  simp only [RingHom.comp_apply]
  rw [← h_pow_iff]
  constructor
  · intro h_lt
    have h_split : ιₚ ((PlaceEmbedding.Φ τ (x : E)) ^ (p ^ e)) =
        ιₚ (((cmFrobPerm E p)^[e] (PlaceEmbedding.Φ τ)) (x : E)) -
          ιₚ (((cmFrobPerm E p)^[e] (PlaceEmbedding.Φ τ)) (x : E) -
            (PlaceEmbedding.Φ τ (x : E)) ^ (p ^ e)) := by
      rw [← map_sub]; ring_nf
    rw [h_split, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h_lt (by rwa [norm_neg]))
  · intro h_lt
    have h_split : ιₚ (((cmFrobPerm E p)^[e] (PlaceEmbedding.Φ τ)) (x : E)) =
        ιₚ (((cmFrobPerm E p)^[e] (PlaceEmbedding.Φ τ)) (x : E) -
            (PlaceEmbedding.Φ τ (x : E)) ^ (p ^ e)) +
          ιₚ ((PlaceEmbedding.Φ τ (x : E)) ^ (p ^ e)) := by
      rw [← map_add]; ring_nf
    rw [h_split]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h_spec h_lt)

end CMFieldWord

/-! ## 1b. Unramified Frobenius-Orbit Decomposition into `ERH.TorusCMWord` -/

section CMFieldTorusDecomposition

variable (E : Type) [Field E] [CMType E] (p : ℕ) [hp : Fact p.Prime] [PadicPlace p]

private lemma cmFrobPerm_place_and_congr (e : ℕ) (σ : E →+* ℂ) :
    placeOfEmb (ιₚ.comp ((cmFrobPerm E p)^[e] σ)) = placeOfEmb (ιₚ.comp σ) ∧
    ∀ x : 𝓞 E, ‖ιₚ (((cmFrobPerm E p)^[e] σ) (x : E)) - ιₚ (σ (x : E)) ^ p ^ e‖ < 1 := by
  have hcongr (x : 𝓞 E) : ‖ιₚ (((cmFrobPerm E p)^[e] σ) (x : E)) - ιₚ (σ (x : E)) ^ p ^ e‖ < 1 := by
    let y : 𝓞 (galoisClosureC E) :=
      ⟨toGaloisClosureC E σ (x : E),
        x.2.map (toGaloisClosureC E σ).toRingHom.toIntAlgHom⟩
    rw [← map_pow, ← map_sub, cmFrobPerm_iterate_apply]
    exact frobAtGal_pow_spec (galoisClosureC E) e y
  refine ⟨?_, hcongr⟩
  apply IsDedekindDomain.HeightOneSpectrum.ext
  ext x
  rw [mem_placeOfEmb, mem_placeOfEmb]
  simp only [RingHom.comp_apply]
  have hpow : ‖ιₚ (σ (x : E)) ^ p ^ e‖ < 1 ↔ ‖ιₚ (σ (x : E))‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero e hp.out.ne_zero)
  rw [← hpow]
  constructor <;> intro hlt
  · have hsplit : ιₚ (σ (x : E)) ^ p ^ e =
        ιₚ (((cmFrobPerm E p)^[e] σ) (x : E)) -
          (ιₚ (((cmFrobPerm E p)^[e] σ) (x : E)) - ιₚ (σ (x : E)) ^ p ^ e) := by ring
    rw [hsplit, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt hlt (by rw [norm_neg]; exact hcongr x))
  · have hsplit : ιₚ (((cmFrobPerm E p)^[e] σ) (x : E)) =
        (ιₚ (((cmFrobPerm E p)^[e] σ) (x : E)) - ιₚ (σ (x : E)) ^ p ^ e) +
          ιₚ (σ (x : E)) ^ p ^ e := by ring
    rw [hsplit]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hcongr x) hlt)

/-- The predecessor in the formal multiplication law stays over the same finite place. -/
theorem cmFieldWord_placeOfEmb_predMark (r : (cmFieldWord E p).Mark) :
    placeOfEmb (ιₚ.comp ((cmFieldWord E p).predMark r).1) = placeOfEmb (ιₚ.comp r.1) := by
  let g := (cmFieldWord E p).g
  have hback (σ : E →+* ℂ) : placeOfEmb (ιₚ.comp (g.symm σ)) = placeOfEmb (ιₚ.comp σ) := by
    have hf : placeOfEmb (ιₚ.comp (g (g.symm σ))) = placeOfEmb (ιₚ.comp (g.symm σ)) :=
      (cmFrobPerm_place_and_congr E p 1 (g.symm σ)).1
    rw [g.apply_symm_apply] at hf
    exact hf.symm
  have hiter (n : ℕ) (σ : E →+* ℂ) :
      placeOfEmb (ιₚ.comp (g.symm^[n] σ)) = placeOfEmb (ιₚ.comp σ) := by
    induction n generalizing σ with
    | zero => rfl
    | succ n ih => exact (ih (g.symm σ)).trans (hback σ)
  exact (hiter _ (g.symm r.1)).trans (hback r.1)

/-- The algebraic p-adic embedding induced by a complex embedding at the chosen reading. -/
def toPadicEmb (e : E →+* ℂ) : E →ₐ[ℚ] PadicAlgCl p :=
  (padicEmbOfPlace (galoisClosureC E)).comp (toGaloisClosureC E e)

/-- Inclusion in the completion recovers the chosen reading of the complex embedding. -/
lemma algebraMap_toPadicEmb (e : E →+* ℂ) (x : E) :
    algebraMap (PadicAlgCl p) ℂ_[p] (toPadicEmb E p e x) = ιₚ (e x) :=
  algebraMap_padicEmbOfPlace (galoisClosureC E) (toGaloisClosureC E e x)

/-- The algebraic embedding and its completion define the same prime. -/
lemma placeOfEmb_toPadicEmb (e : E →+* ℂ) :
    placeOfEmb (toPadicEmb E p e).toRingHom = placeOfEmb (ιₚ.comp e) := by
  ext x
  rw [mem_placeOfEmb, mem_placeOfEmb]
  change ‖toPadicEmb E p e (x : E)‖ < 1 ↔ ‖ιₚ (e (x : E))‖ < 1
  rw [← norm_algebraMap' ℂ_[p] (toPadicEmb E p e (x : E)), algebraMap_toPadicEmb]

/-- The reading identifies complex embeddings with all algebraic p-adic embeddings. -/
lemma toPadicEmb_bijective : Function.Bijective (toPadicEmb E p) := by
  have hinj : Function.Injective (toPadicEmb E p) := fun e₁ e₂ h ↦ by
    ext x
    apply ιₚ.injective
    have hx := congrArg (fun f : E →ₐ[ℚ] PadicAlgCl p ↦ algebraMap (PadicAlgCl p) ℂ_[p] (f x)) h
    simpa only [algebraMap_toPadicEmb] using hx
  have hcard : Fintype.card (E →+* ℂ) = Fintype.card (E →ₐ[ℚ] PadicAlgCl p) := by
    rw [NumberField.Embeddings.card E ℂ, AlgHom.card ℚ E (PadicAlgCl p)]
  exact (Fintype.bijective_iff_injective_and_card (toPadicEmb E p)).2 ⟨hinj, hcard⟩

private lemma card_filter_placeOfEmb_eq_localDeg_complex {w : FinPlace E}
    (hw : (p : 𝓞 E) ∈ w.asIdeal) :
    #(Finset.univ.filter fun σ : E →+* ℂ ↦ placeOfEmb (ιₚ.comp σ) = w) = w.localDeg := by
  rw [← card_filter_placeOfEmb_eq_localDeg E ((mem_finPlacesAbove_iff hp.out).2 hw)]
  let e : (E →+* ℂ) ≃ (E →ₐ[ℚ] PadicAlgCl p) := Equiv.ofBijective _ (toPadicEmb_bijective E p)
  refine Finset.card_bij (fun σ _ ↦ e σ) (fun σ hσ ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
    (fun τ hτ ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    change placeOfEmb (toPadicEmb E p σ).toRingHom = w
    rw [placeOfEmb_toPadicEmb, hσ]
  · refine ⟨e.symm τ, ?_, e.apply_symm_apply τ⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
    rw [← placeOfEmb_toPadicEmb]
    change placeOfEmb (e (e.symm τ)).toRingHom = w
    rw [e.apply_symm_apply, hτ]

private lemma exists_emb_placeOfEmb_eq {w : FinPlace E} (hw : (p : 𝓞 E) ∈ w.asIdeal)
    (h_unram : w.asIdeal.ramificationIdx ℤ = 1) :
    ∃ σ : E →+* ℂ, placeOfEmb (ιₚ.comp σ) = w := by
  have hpos : 0 < #(Finset.univ.filter fun σ : E →+* ℂ ↦ placeOfEmb (ιₚ.comp σ) = w) := by
    rw [card_filter_placeOfEmb_eq_localDeg_complex E p hw, FinPlace.localDeg, h_unram, one_mul]
    have hq_gt : 1 < w.q := w.one_lt_q
    have hq_eq : w.q = p ^ w.asIdeal.inertiaDeg ℤ := w.q_eq_pow_inertiaDeg hw
    by_contra h0
    have hf0 : w.asIdeal.inertiaDeg ℤ = 0 := by omega
    rw [hf0, pow_zero] at hq_eq
    omega
  obtain ⟨σ, hσ⟩ := Finset.card_pos.1 hpos
  exact ⟨σ, (Finset.mem_filter.1 hσ).2⟩

private theorem cmFrobPerm_orbit_unramified (σ : E →+* ℂ)
    (h_unram : (placeOfEmb (ιₚ.comp σ)).asIdeal.ramificationIdx ℤ = 1) :
    (placeOfEmb (ιₚ.comp σ)).q = p ^ Function.minimalPeriod (cmFrobPerm E p) σ ∧
    ∀ τ : E →+* ℂ, placeOfEmb (ιₚ.comp τ) = placeOfEmb (ιₚ.comp σ) ↔
      ∃ i : ℕ, τ = (cmFrobPerm E p)^[i] σ := by
  set g := cmFrobPerm E p
  set w : FinPlace E := placeOfEmb (ιₚ.comp σ)
  have hw_mem : (p : 𝓞 E) ∈ w.asIdeal := natCast_mem_placeOfEmb _
  have h_localDeg : w.localDeg = w.asIdeal.inertiaDeg ℤ := by
    simp only [FinPlace.localDeg, h_unram, one_mul]
  have h_wq : w.q = p ^ w.asIdeal.inertiaDeg ℤ := w.q_eq_pow_inertiaDeg hw_mem
  set d : ℕ := Function.minimalPeriod g σ
  have hd_pos : 0 < d := by
    have hper : Function.IsPeriodicPt g (orderOf g) σ := by
      change g^[orderOf g] σ = σ
      rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one, Equiv.Perm.coe_one, id_eq]
    exact Function.minimalPeriod_pos_of_mem_periodicPts ⟨orderOf g, orderOf_pos g, hper⟩
  have hd_fix : g^[d] σ = σ := Function.iterate_minimalPeriod
  have h_f_le_d : w.asIdeal.inertiaDeg ℤ ≤ d := by
    have h_frob_quot : ∀ a : 𝓞 E ⧸ w.asIdeal, a ^ p ^ d = a := by
      intro a
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
      rw [← map_pow, eq_comm, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      have h_cong := (cmFrobPerm_place_and_congr E p d σ).2 x
      rw [show (cmFrobPerm E p)^[d] σ = σ from hd_fix] at h_cong
      rw [show w = placeOfEmb (ιₚ.comp σ) from rfl, mem_placeOfEmb]
      simpa [RingHom.comp_apply, map_sub, map_pow] using h_cong
    let _ : Field (𝓞 E ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
    let _ : Fintype (𝓞 E ⧸ w.asIdeal) := Fintype.ofFinite _
    have h_card : Fintype.card (𝓞 E ⧸ w.asIdeal) = p ^ w.asIdeal.inertiaDeg ℤ := by
      rw [← Nat.card_eq_fintype_card, ← h_wq, FinPlace.q, Ideal.absNorm_apply,
        Submodule.cardQuot_apply]
    obtain ⟨u, hu⟩ : ∃ u : (𝓞 E ⧸ w.asIdeal)ˣ,
        orderOf u = Fintype.card (𝓞 E ⧸ w.asIdeal)ˣ :=
      IsCyclic.exists_ofOrder_eq_natCard.imp fun u hu ↦ by rwa [Nat.card_eq_fintype_card] at hu
    have hu_ord : orderOf u = p ^ w.asIdeal.inertiaDeg ℤ - 1 := by
      rw [hu, Fintype.card_units, h_card]
    have hu_pow : u ^ (p ^ d - 1) = 1 := by
      apply Units.ext
      have h1 : (u : 𝓞 E ⧸ w.asIdeal) ^ p ^ d = u := h_frob_quot u
      have h_pos : 1 ≤ p ^ d := Nat.one_le_pow d p hp.out.pos
      have h2 : (u : 𝓞 E ⧸ w.asIdeal) ^ (p ^ d - 1) * u = 1 * u := by
        rw [← pow_succ, Nat.sub_add_cancel h_pos, one_mul, h1]
      exact mul_right_cancel₀ u.ne_zero h2
    have h_dvd_sub : p ^ w.asIdeal.inertiaDeg ℤ - 1 ∣ p ^ d - 1 := by
      rw [← hu_ord]; exact orderOf_dvd_of_pow_eq_one hu_pow
    have h_le_sub : p ^ w.asIdeal.inertiaDeg ℤ - 1 ≤ p ^ d - 1 :=
      Nat.le_of_dvd (Nat.sub_pos_of_lt (Nat.one_lt_pow hd_pos.ne' hp.out.one_lt)) h_dvd_sub
    have h_le_pow : p ^ w.asIdeal.inertiaDeg ℤ ≤ p ^ d := by
      have h1 := Nat.one_le_pow (w.asIdeal.inertiaDeg ℤ) p hp.out.pos
      have h2 := Nat.one_le_pow d p hp.out.pos
      omega
    exact (Nat.pow_le_pow_iff_right hp.out.one_lt).1 h_le_pow
  let O : Finset (E →+* ℂ) := (Finset.range d).image fun i ↦ g^[i] σ
  let S : Finset (E →+* ℂ) := Finset.univ.filter fun τ : E →+* ℂ ↦ placeOfEmb (ιₚ.comp τ) = w
  have hO_card : #O = d := by
    rw [Finset.card_image_of_injOn]
    · simp
    · intro i hi j hj hij
      wlog hle : i ≤ j generalizing i j
      · exact (this hj hi hij.symm (le_of_not_ge hle)).symm
      have h_sub : g^[j - i] σ = σ := by
        apply g.injective.iterate i
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le hle]
        exact hij.symm
      have h_dvd : d ∣ j - i := Function.IsPeriodicPt.minimalPeriod_dvd h_sub
      have h_lt : j - i < d := lt_of_le_of_lt (Nat.sub_le j i) (Finset.mem_range.1 hj)
      have h_zero : j - i = 0 := Nat.eq_zero_of_dvd_of_lt h_dvd h_lt
      omega
  have hO_sub_S : O ⊆ S := by
    intro τ hτ
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hτ
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (cmFrobPerm_place_and_congr E p i σ).1⟩
  have hS_card : #S = w.asIdeal.inertiaDeg ℤ := by
    rw [← h_localDeg]
    exact card_filter_placeOfEmb_eq_localDeg_complex E p hw_mem
  have hd_eq_f : d = w.asIdeal.inertiaDeg ℤ :=
    le_antisymm (by linarith [Finset.card_le_card hO_sub_S]) h_f_le_d
  have hO_eq_S : O = S := Finset.eq_of_subset_of_card_le hO_sub_S (by omega)
  refine ⟨by rw [h_wq, hd_eq_f], fun τ ↦ ?_⟩
  constructor
  · intro hτ
    have h_mem : τ ∈ O := hO_eq_S ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, hτ⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h_mem
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact (cmFrobPerm_place_and_congr E p i σ).1

/-- Self-conjugate (inert over `E⁺`) finite places of a CM field `E` above `p`. -/
abbrev CMInertPlace (E : Type) [Field E] [CMType E] (p : ℕ) : Type :=
  {w : FinPlace E // (p : 𝓞 E) ∈ w.asIdeal ∧ star w = w}

private abbrev CMSplitPlace (E : Type) [Field E] [CMType E] (p : ℕ) : Type :=
  {w : FinPlace E // (p : 𝓞 E) ∈ w.asIdeal ∧ star w ≠ w}

private def splitPairSetoid (E : Type) [Field E] [CMType E] (p : ℕ) :
    Setoid (CMSplitPlace E p) where
  r w₁ w₂ := w₁.1 = w₂.1 ∨ w₁.1 = star w₂.1
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := fun h ↦ h.elim (fun h1 ↦ Or.inl h1.symm)
        (fun h1 ↦ Or.inr (by rw [h1, star_star]))
      trans := fun h₁₂ h₂₃ ↦ by
        rcases h₁₂ with h1 | h1 <;> rcases h₂₃ with h2 | h2
        · exact Or.inl (h1.trans h2)
        · exact Or.inr (h1.trans h2)
        · exact Or.inr (h1.trans (congrArg star h2))
        · exact Or.inl (by rw [h1, h2, star_star]) }

/-- Unordered conjugate pairs `{w, star w}` (`star w ≠ w`) of finite places of `E` above `p`. -/
def CMSplitPair (E : Type) [Field E] [CMType E] (p : ℕ) : Type :=
  Quotient (splitPairSetoid E p)

/-- Canonical representative finite place `w` of a conjugate split pair `j : CMSplitPair E p`. -/
noncomputable def splitPairRep {E : Type} [Field E] [CMType E] {p : ℕ} (j : CMSplitPair E p) :
    FinPlace E :=
  Quotient.out j |>.1

lemma splitPairRep_mem {E : Type} [Field E] [CMType E] {p : ℕ} (j : CMSplitPair E p) :
    (p : 𝓞 E) ∈ (splitPairRep j).asIdeal :=
  (Quotient.out j).2.1

lemma splitPairRep_star_ne {E : Type} [Field E] [CMType E] {p : ℕ} (j : CMSplitPair E p) :
    star (splitPairRep j) ≠ splitPairRep j :=
  (Quotient.out j).2.2

noncomputable instance instFintypeCMInertPlace : Fintype (CMInertPlace E p) :=
  Fintype.ofEquiv
    {w : finPlacesAbove E p // star w.1 = w.1}
    { toFun := fun w ↦ ⟨w.1.1, (mem_finPlacesAbove_iff hp.out).1 w.1.2, w.2⟩
      invFun := fun w ↦ ⟨⟨w.1, (mem_finPlacesAbove_iff hp.out).2 w.2.1⟩, w.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private noncomputable instance instFintypeCMSplitPlace : Fintype (CMSplitPlace E p) :=
  Fintype.ofEquiv
    {w : finPlacesAbove E p // star w.1 ≠ w.1}
    { toFun := fun w ↦ ⟨w.1.1, (mem_finPlacesAbove_iff hp.out).1 w.1.2, w.2⟩
      invFun := fun w ↦ ⟨⟨w.1, (mem_finPlacesAbove_iff hp.out).2 w.2.1⟩, w.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

noncomputable instance instFintypeCMSplitPair : Fintype (CMSplitPair E p) :=
  let _ : Fintype (CMSplitPlace E p) := instFintypeCMSplitPlace E p
  @Quotient.fintype (CMSplitPlace E p) _ (splitPairSetoid E p) (fun _ _ ↦ Classical.dec _)

private noncomputable def inertBaseEmb
    (h_unram : ∀ w : FinPlace E, (p : 𝓞 E) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1)
    (i : CMInertPlace E p) : E →+* ℂ :=
  (exists_emb_placeOfEmb_eq E p i.2.1 (h_unram i.1 i.2.1)).choose

private lemma placeOfEmb_inertBaseEmb
    (h_unram : ∀ w : FinPlace E, (p : 𝓞 E) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1)
    (i : CMInertPlace E p) :
    placeOfEmb (ιₚ.comp (inertBaseEmb E p h_unram i)) = i.1 :=
  (exists_emb_placeOfEmb_eq E p i.2.1 (h_unram i.1 i.2.1)).choose_spec

private noncomputable def splitBaseEmb
    (h_unram : ∀ w : FinPlace E, (p : 𝓞 E) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1)
    (j : CMSplitPair E p) : E →+* ℂ :=
  (exists_emb_placeOfEmb_eq E p (splitPairRep_mem j) (h_unram _ (splitPairRep_mem j))).choose

private lemma placeOfEmb_splitBaseEmb
    (h_unram : ∀ w : FinPlace E, (p : 𝓞 E) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1)
    (j : CMSplitPair E p) :
    placeOfEmb (ιₚ.comp (splitBaseEmb E p h_unram j)) = splitPairRep j :=
  (exists_emb_placeOfEmb_eq E p (splitPairRep_mem j) (h_unram _ (splitPairRep_mem j))).choose_spec

private lemma cmFrobPerm_comm_conj (σ : E →+* ℂ) :
    cmFrobPerm E p ((starRingEnd ℂ).comp σ) = (starRingEnd ℂ).comp (cmFrobPerm E p σ) :=
  ((cmFieldWord E p).comm σ).symm

private lemma cmFrobPerm_iterate_conj (n : ℕ) (σ : E →+* ℂ) :
    (cmFrobPerm E p)^[n] ((starRingEnd ℂ).comp σ) =
      (starRingEnd ℂ).comp ((cmFrobPerm E p)^[n] σ) := by
  induction n generalizing σ with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, cmFrobPerm_comm_conj, ih]

private lemma placeOfEmb_conj_eq_star (σ : E →+* ℂ) :
    placeOfEmb (ιₚ.comp ((starRingEnd ℂ).comp σ)) = star (placeOfEmb (ιₚ.comp σ)) := by
  have h : (starRingEnd ℂ).comp σ = σ.comp (starRingEnd E) := by
    ext x
    simp only [RingHom.comp_apply, starRingEnd_apply]
    exact (map_star_complex σ x).symm
  rw [h, ← RingHom.comp_assoc, placeOfEmb_comp_star]

private lemma conj_ne_self (σ : E →+* ℂ) : (starRingEnd ℂ).comp σ ≠ σ := by
  intro h_eq
  obtain ⟨y, hy⟩ : ∃ y : E, star y ≠ y := by
    by_contra h
    push Not at h
    exact IsCMField.complexConj_ne_one E (AlgEquiv.ext h)
  have h1 := RingHom.congr_fun h_eq y
  simp only [RingHom.comp_apply, starRingEnd_apply] at h1
  rw [← map_star_complex σ y] at h1
  exact hy (σ.injective h1)

private lemma inert_halfPeriod
    (h_unram : ∀ w : FinPlace E, (p : 𝓞 E) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1)
    (i : CMInertPlace E p) :
    let d := Function.minimalPeriod (cmFrobPerm E p) (inertBaseEmb E p h_unram i)
    0 < d / 2 ∧ 2 * (d / 2) = d ∧
    (starRingEnd ℂ).comp (inertBaseEmb E p h_unram i) =
      (cmFrobPerm E p)^[d / 2] (inertBaseEmb E p h_unram i) := by
  set g := cmFrobPerm E p
  set σ₀ := inertBaseEmb E p h_unram i
  set d := Function.minimalPeriod g σ₀
  have h_orb := cmFrobPerm_orbit_unramified E p σ₀
    (by rw [placeOfEmb_inertBaseEmb]; exact h_unram i.1 i.2.1)
  have h_place_conj : placeOfEmb (ιₚ.comp ((starRingEnd ℂ).comp σ₀)) = placeOfEmb (ιₚ.comp σ₀) := by
    rw [placeOfEmb_conj_eq_star, placeOfEmb_inertBaseEmb, i.2.2]
  obtain ⟨k, hk⟩ := (h_orb.2 ((starRingEnd ℂ).comp σ₀)).1 h_place_conj
  have hd_pos : 0 < d := by
    have hper : Function.IsPeriodicPt g (orderOf g) σ₀ := by
      change g^[orderOf g] σ₀ = σ₀
      rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one, Equiv.Perm.coe_one, id_eq]
    exact Function.minimalPeriod_pos_of_mem_periodicPts ⟨orderOf g, orderOf_pos g, hper⟩
  let k₀ := k % d
  have hk₀_lt : k₀ < d := Nat.mod_lt k hd_pos
  have hk₀_eq : (starRingEnd ℂ).comp σ₀ = g^[k₀] σ₀ := by
    rw [hk]
    exact (Function.iterate_mod_minimalPeriod_eq (f := g) (x := σ₀) (n := k)).symm
  have hk₀_ne : k₀ ≠ 0 := by
    intro h0
    rw [h0, Function.iterate_zero, id_eq] at hk₀_eq
    exact conj_ne_self E σ₀ hk₀_eq
  have h2k_fix : g^[2 * k₀] σ₀ = σ₀ := by
    rw [two_mul, Function.iterate_add_apply, ← hk₀_eq, cmFrobPerm_iterate_conj, ← hk₀_eq]
    exact (cmFieldWord E p).hc σ₀
  have hd_dvd : d ∣ 2 * k₀ := Function.IsPeriodicPt.minimalPeriod_dvd h2k_fix
  obtain ⟨q, hq⟩ := hd_dvd
  have hq_eq : q = 1 := by
    have hq_pos : 0 < q := by
      rcases Nat.eq_zero_or_pos q with rfl | hpos
      · omega
      · exact hpos
    have hq_lt : q < 2 := by nlinarith
    omega
  have h2k_eq_d : 2 * k₀ = d := by rw [hq, hq_eq, mul_one]
  have hk₀_div : d / 2 = k₀ := by omega
  dsimp only
  rw [hk₀_div]
  exact ⟨by omega, h2k_eq_d, hk₀_eq⟩

/-- **Unramified Frobenius-orbit `ERH.TorusCMWord` on any CM number field `E`:**
decomposes `ERH.cmFieldWord E p` directly on `CMInertPlace E p` and `CMSplitPair E p` with
`2 * m i = f(w_i)` at self-conjugate places and `h j = f(w_j)` at split conjugate pairs. -/
noncomputable def cmFieldTorusWord
    (h_unram : ∀ w : FinPlace E, (p : 𝓞 E) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1) :
    TorusCMWord (CMInertPlace E p) (CMSplitPair E p) where
  m i := Function.minimalPeriod (cmFrobPerm E p) (inertBaseEmb E p h_unram i) / 2
  h j := Function.minimalPeriod (cmFrobPerm E p) (splitBaseEmb E p h_unram j)
  hm i := (inert_halfPeriod E p h_unram i).1
  hh j := by
    have hper : Function.IsPeriodicPt (cmFrobPerm E p) (orderOf (cmFrobPerm E p))
        (splitBaseEmb E p h_unram j) := by
      change (cmFrobPerm E p)^[orderOf (cmFrobPerm E p)] (splitBaseEmb E p h_unram j) =
        splitBaseEmb E p h_unram j
      rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one, Equiv.Perm.coe_one, id_eq]
    exact Function.minimalPeriod_pos_of_mem_periodicPts ⟨_, orderOf_pos _, hper⟩
  b i x :=
    ((if (cmFieldWord E p).mark
      ((cmFrobPerm E p)^[x % (2 * (Function.minimalPeriod (cmFrobPerm E p) (inertBaseEmb E p h_unram i) / 2))]
        (inertBaseEmb E p h_unram i)) then (1 : ℤ) else 0) : ℚ)
  bZ i x :=
    if (cmFieldWord E p).mark
      ((cmFrobPerm E p)^[x % (2 * (Function.minimalPeriod (cmFrobPerm E p) (inertBaseEmb E p h_unram i) / 2))]
        (inertBaseEmb E p h_unram i)) then 1 else 0
  hbZ _ _ := by split_ifs <;> rfl
  hb i x := by split_ifs <;> simp
  hbc i x := by
    set g := cmFrobPerm E p
    set σ₀ := inertBaseEmb E p h_unram i
    set d := Function.minimalPeriod g σ₀
    obtain ⟨_, h2m, hconj⟩ := inert_halfPeriod E p h_unram i
    have h_step : g^[(x + d / 2) % (2 * (d / 2))] σ₀ =
        (starRingEnd ℂ).comp (g^[x % (2 * (d / 2))] σ₀) := by
      rw [h2m, Function.iterate_mod_minimalPeriod_eq, Function.iterate_mod_minimalPeriod_eq,
        Function.iterate_add_apply, ← hconj, cmFrobPerm_iterate_conj]
    simp only [Nat.mod_mod]
    rw [h_step]
    by_cases hmark : (cmFieldWord E p).mark (g^[x % (2 * (d / 2))] σ₀)
    · have hnot : ¬ (cmFieldWord E p).mark ((starRingEnd ℂ).comp (g^[x % (2 * (d / 2))] σ₀)) :=
        mt ((cmFieldWord E p).cm (g^[x % (2 * (d / 2))] σ₀)).1 (not_not.2 hmark)
      simp [hmark, hnot]
    · have hyes : (cmFieldWord E p).mark ((starRingEnd ℂ).comp (g^[x % (2 * (d / 2))] σ₀)) :=
        ((cmFieldWord E p).cm (g^[x % (2 * (d / 2))] σ₀)).2 hmark
      simp [hmark, hyes]
  b' j x :=
    ((if (cmFieldWord E p).mark
      ((cmFrobPerm E p)^[x % Function.minimalPeriod (cmFrobPerm E p) (splitBaseEmb E p h_unram j)]
        (splitBaseEmb E p h_unram j)) then (1 : ℤ) else 0) : ℚ)
  bZ' j x :=
    if (cmFieldWord E p).mark
      ((cmFrobPerm E p)^[x % Function.minimalPeriod (cmFrobPerm E p) (splitBaseEmb E p h_unram j)]
        (splitBaseEmb E p h_unram j)) then 1 else 0
  hbZ' _ _ := by split_ifs <;> rfl
  hb' j x := by split_ifs <;> simp

private noncomputable def fromTorusPos
    (h_unram : ∀ w : FinPlace E, (p : 𝓞 E) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1) :
    TorusPos (cmFieldTorusWord E p h_unram).m (cmFieldTorusWord E p h_unram).h → (E →+* ℂ)
  | Sum.inl ⟨i, x⟩ => (cmFrobPerm E p)^[x.1] (inertBaseEmb E p h_unram i)
  | Sum.inr ⟨j, (x, false)⟩ => (cmFrobPerm E p)^[x.1] (splitBaseEmb E p h_unram j)
  | Sum.inr ⟨j, (x, true)⟩ =>
      (starRingEnd ℂ).comp ((cmFrobPerm E p)^[x.1] (splitBaseEmb E p h_unram j))

private lemma placeOfEmb_fromTorusPos
    (h_unram : ∀ w : FinPlace E, (p : 𝓞 E) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1) :
    ∀ r : TorusPos (cmFieldTorusWord E p h_unram).m (cmFieldTorusWord E p h_unram).h,
      placeOfEmb (ιₚ.comp (fromTorusPos E p h_unram r)) =
        match r with
        | Sum.inl ⟨i, _⟩ => i.1
        | Sum.inr ⟨j, (_, false)⟩ => splitPairRep j
        | Sum.inr ⟨j, (_, true)⟩ => star (splitPairRep j) := by
  rintro (⟨i, x⟩ | ⟨j, x, o⟩)
  · simp [fromTorusPos, (cmFrobPerm_place_and_congr E p x.1 _).1, placeOfEmb_inertBaseEmb]
  · cases o
    · simp [fromTorusPos, (cmFrobPerm_place_and_congr E p x.1 _).1, placeOfEmb_splitBaseEmb]
    · simp [fromTorusPos, placeOfEmb_conj_eq_star, (cmFrobPerm_place_and_congr E p x.1 _).1,
        placeOfEmb_splitBaseEmb]

omit hp [PadicPlace p] in
private lemma splitPair_eq_of_rep_eq {j₁ j₂ : CMSplitPair E p}
    (h : splitPairRep j₁ = splitPairRep j₂ ∨ splitPairRep j₁ = star (splitPairRep j₂)) :
    j₁ = j₂ := by
  have hrel : (splitPairSetoid E p).r (Quotient.out j₁) (Quotient.out j₂) := h
  rw [← Quotient.out_eq j₁, ← Quotient.out_eq j₂]
  exact Quotient.sound hrel

private lemma fromTorusPos_bijective
    (h_unram : ∀ w : FinPlace E, (p : 𝓞 E) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1) :
    Function.Bijective (fromTorusPos E p h_unram) := by
  set g := cmFrobPerm E p
  have h_iter_inj {σ : E →+* ℂ} {a b : ℕ}
      (ha : a < Function.minimalPeriod g σ) (hb : b < Function.minimalPeriod g σ)
      (hab : g^[a] σ = g^[b] σ) : a = b := by
    wlog hle : a ≤ b generalizing a b
    · exact (this hb ha hab.symm (le_of_not_ge hle)).symm
    have hsub : g^[b - a] σ = σ := by
      apply g.injective.iterate a
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le hle]
      exact hab.symm
    have hdvd := Function.IsPeriodicPt.minimalPeriod_dvd hsub
    have hzero : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (lt_of_le_of_lt (Nat.sub_le b a) hb)
    omega
  constructor
  · intro r₁ r₂ heq
    have hpl := congrArg (fun σ : E →+* ℂ ↦ placeOfEmb (ιₚ.comp σ)) heq
    rw [placeOfEmb_fromTorusPos, placeOfEmb_fromTorusPos] at hpl
    rcases r₁ with ⟨i₁, x₁⟩ | ⟨j₁, x₁, o₁⟩ <;> rcases r₂ with ⟨i₂, x₂⟩ | ⟨j₂, x₂, o₂⟩
    · dsimp only at hpl
      obtain rfl : i₁ = i₂ := Subtype.ext hpl
      have h2m : 2 * (cmFieldTorusWord E p h_unram).m i₁ =
          Function.minimalPeriod g (inertBaseEmb E p h_unram i₁) :=
        (inert_halfPeriod E p h_unram i₁).2.1
      have hx : x₁.1 = x₂.1 := h_iter_inj (h2m ▸ x₁.2) (h2m ▸ x₂.2) heq
      exact congrArg Sum.inl (Sigma.ext rfl (heq_of_eq (Fin.ext hx)))
    · exfalso
      cases o₂
      · dsimp only at hpl; exact splitPairRep_star_ne j₂ (by rw [← hpl, i₁.2.2])
      · dsimp only at hpl
        exact splitPairRep_star_ne j₂ (by
          have h1 : star (splitPairRep j₂) = i₁.1 := hpl.symm
          have h2 := congrArg star h1
          rw [star_star, i₁.2.2] at h2
          exact h1.trans h2.symm)
    · exfalso
      cases o₁
      · dsimp only at hpl; exact splitPairRep_star_ne j₁ (by rw [hpl, i₂.2.2])
      · dsimp only at hpl
        exact splitPairRep_star_ne j₁ (by
          have h1 : star (splitPairRep j₁) = i₂.1 := hpl
          have h2 := congrArg star h1
          rw [star_star, i₂.2.2] at h2
          exact h1.trans h2.symm)
    · cases o₁ <;> cases o₂
      · dsimp only at hpl
        obtain rfl : j₁ = j₂ := splitPair_eq_of_rep_eq E p (Or.inl hpl)
        have hlt₁ : x₁.1 < Function.minimalPeriod g (splitBaseEmb E p h_unram j₁) := x₁.2
        have hlt₂ : x₂.1 < Function.minimalPeriod g (splitBaseEmb E p h_unram j₁) := x₂.2
        have hx : x₁.1 = x₂.1 := h_iter_inj hlt₁ hlt₂ heq
        exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Prod.ext (Fin.ext hx) rfl)))
      · exfalso
        dsimp only at hpl
        obtain rfl : j₁ = j₂ := splitPair_eq_of_rep_eq E p (Or.inr hpl)
        exact splitPairRep_star_ne j₁ hpl.symm
      · exfalso
        dsimp only at hpl
        obtain rfl : j₁ = j₂ := splitPair_eq_of_rep_eq E p (Or.inr (by rw [← hpl, star_star]))
        exact splitPairRep_star_ne j₁ hpl
      · dsimp only at hpl
        obtain rfl : j₁ = j₂ := splitPair_eq_of_rep_eq E p (Or.inl (by
          have := congrArg star hpl; simpa only [star_star] using this))
        have heq' : g^[x₁.1] (splitBaseEmb E p h_unram j₁) = g^[x₂.1] (splitBaseEmb E p h_unram j₁) := by
          have h := congrArg ((starRingEnd ℂ).comp ·) heq
          ext y
          have hy := RingHom.congr_fun h y
          simpa [fromTorusPos] using hy
        have hlt₁ : x₁.1 < Function.minimalPeriod g (splitBaseEmb E p h_unram j₁) := x₁.2
        have hlt₂ : x₂.1 < Function.minimalPeriod g (splitBaseEmb E p h_unram j₁) := x₂.2
        have hx : x₁.1 = x₂.1 := h_iter_inj hlt₁ hlt₂ heq'
        exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Prod.ext (Fin.ext hx) rfl)))
  · intro σ
    set w : FinPlace E := placeOfEmb (ιₚ.comp σ)
    have hw_mem : (p : 𝓞 E) ∈ w.asIdeal := natCast_mem_placeOfEmb _
    by_cases hstar : star w = w
    · let i : CMInertPlace E p := ⟨w, hw_mem, hstar⟩
      have h_orb := cmFrobPerm_orbit_unramified E p (inertBaseEmb E p h_unram i)
        (by rw [placeOfEmb_inertBaseEmb]; exact h_unram w hw_mem)
      obtain ⟨k, hk⟩ := (h_orb.2 σ).1 (by rw [placeOfEmb_inertBaseEmb])
      have h2m : 2 * (cmFieldTorusWord E p h_unram).m i =
          Function.minimalPeriod g (inertBaseEmb E p h_unram i) :=
        (inert_halfPeriod E p h_unram i).2.1
      have hd_pos : 0 < 2 * (cmFieldTorusWord E p h_unram).m i := by
        have := (cmFieldTorusWord E p h_unram).hm i; omega
      refine ⟨Sum.inl ⟨i, ⟨k % (2 * (cmFieldTorusWord E p h_unram).m i), Nat.mod_lt k hd_pos⟩⟩, ?_⟩
      change g^[k % (2 * (cmFieldTorusWord E p h_unram).m i)] (inertBaseEmb E p h_unram i) = σ
      rw [h2m, Function.iterate_mod_minimalPeriod_eq, ← hk]
    · let j : CMSplitPair E p := Quotient.mk (splitPairSetoid E p) ⟨w, hw_mem, hstar⟩
      have hrel : splitPairRep j = w ∨ splitPairRep j = star w :=
        Quotient.exact (Quotient.out_eq j)
      have h_orb := cmFrobPerm_orbit_unramified E p (splitBaseEmb E p h_unram j)
        (by rw [placeOfEmb_splitBaseEmb]; exact h_unram _ (splitPairRep_mem j))
      have hh_pos : 0 < (cmFieldTorusWord E p h_unram).h j := (cmFieldTorusWord E p h_unram).hh j
      have hh_eq : (cmFieldTorusWord E p h_unram).h j =
          Function.minimalPeriod g (splitBaseEmb E p h_unram j) := rfl
      rcases hrel with h_eq | h_eq
      · obtain ⟨k, hk⟩ := (h_orb.2 σ).1 (by rw [placeOfEmb_splitBaseEmb]; exact h_eq.symm)
        refine ⟨Sum.inr ⟨j, (⟨k % (cmFieldTorusWord E p h_unram).h j, Nat.mod_lt k hh_pos⟩, false)⟩, ?_⟩
        change g^[k % (cmFieldTorusWord E p h_unram).h j] (splitBaseEmb E p h_unram j) = σ
        rw [hh_eq, Function.iterate_mod_minimalPeriod_eq, ← hk]
      · have h_conj_pl : placeOfEmb (ιₚ.comp ((starRingEnd ℂ).comp σ)) = splitPairRep j := by
          rw [placeOfEmb_conj_eq_star, ← h_eq]
        obtain ⟨k, hk⟩ := (h_orb.2 ((starRingEnd ℂ).comp σ)).1 (by rw [placeOfEmb_splitBaseEmb, h_conj_pl])
        refine ⟨Sum.inr ⟨j, (⟨k % (cmFieldTorusWord E p h_unram).h j, Nat.mod_lt k hh_pos⟩, true)⟩, ?_⟩
        change (starRingEnd ℂ).comp (g^[k % (cmFieldTorusWord E p h_unram).h j] (splitBaseEmb E p h_unram j)) = σ
        rw [hh_eq, Function.iterate_mod_minimalPeriod_eq, ← hk]
        exact (cmFieldWord E p).hc σ

/-- **Equivariant Frobenius-orbit bijection** identifying `(E →+* ℂ)` with the positions
`TorusPos m h` of `ERH.cmFieldTorusWord E p h_unram`. -/
noncomputable def cmFieldTorusEquiv
    (h_unram : ∀ w : FinPlace E, (p : 𝓞 E) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1) :
    (E →+* ℂ) ≃ TorusPos (cmFieldTorusWord E p h_unram).m (cmFieldTorusWord E p h_unram).h :=
  (Equiv.ofBijective (fromTorusPos E p h_unram) (fromTorusPos_bijective E p h_unram)).symm

lemma cmFieldTorusEquiv_symm_g
    (h_unram : ∀ w : FinPlace E, (p : 𝓞 E) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1)
    (r : TorusPos (cmFieldTorusWord E p h_unram).m (cmFieldTorusWord E p h_unram).h) :
    (cmFieldTorusEquiv E p h_unram).symm ((cmFieldTorusWord E p h_unram).toNativeCMWord.g r) =
      (cmFieldWord E p).g ((cmFieldTorusEquiv E p h_unram).symm r) := by
  change fromTorusPos E p h_unram ((cmFieldTorusWord E p h_unram).toNativeCMWord.g r) =
    cmFrobPerm E p (fromTorusPos E p h_unram r)
  rcases r with ⟨i, x⟩ | ⟨j, x, o⟩
  · rw [TorusCMWord.g_inl]
    set n : ℕ := x.1
    change (cmFrobPerm E p)^[(n + 1) % (2 * (cmFieldTorusWord E p h_unram).m i)]
        (inertBaseEmb E p h_unram i) =
      cmFrobPerm E p ((cmFrobPerm E p)^[n] (inertBaseEmb E p h_unram i))
    have h2m : 2 * (cmFieldTorusWord E p h_unram).m i =
        Function.minimalPeriod (cmFrobPerm E p) (inertBaseEmb E p h_unram i) :=
      (inert_halfPeriod E p h_unram i).2.1
    rw [h2m, Function.iterate_mod_minimalPeriod_eq, Function.iterate_succ_apply']
  · rw [TorusCMWord.g_inr]
    set n : ℕ := x.1
    have hh_eq : (cmFieldTorusWord E p h_unram).h j =
        Function.minimalPeriod (cmFrobPerm E p) (splitBaseEmb E p h_unram j) := rfl
    cases o
    · change (cmFrobPerm E p)^[(n + 1) % (cmFieldTorusWord E p h_unram).h j]
          (splitBaseEmb E p h_unram j) =
        cmFrobPerm E p ((cmFrobPerm E p)^[n] (splitBaseEmb E p h_unram j))
      rw [hh_eq, Function.iterate_mod_minimalPeriod_eq, Function.iterate_succ_apply']
    · change (starRingEnd ℂ).comp
          ((cmFrobPerm E p)^[(n + 1) % (cmFieldTorusWord E p h_unram).h j]
            (splitBaseEmb E p h_unram j)) =
        cmFrobPerm E p ((starRingEnd ℂ).comp ((cmFrobPerm E p)^[n] (splitBaseEmb E p h_unram j)))
      rw [hh_eq, Function.iterate_mod_minimalPeriod_eq, Function.iterate_succ_apply',
        cmFrobPerm_comm_conj]

lemma cmFieldTorusEquiv_symm_c
    (h_unram : ∀ w : FinPlace E, (p : 𝓞 E) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1)
    (r : TorusPos (cmFieldTorusWord E p h_unram).m (cmFieldTorusWord E p h_unram).h) :
    (cmFieldTorusEquiv E p h_unram).symm ((cmFieldTorusWord E p h_unram).toNativeCMWord.c r) =
      (cmFieldWord E p).c ((cmFieldTorusEquiv E p h_unram).symm r) := by
  change fromTorusPos E p h_unram ((cmFieldTorusWord E p h_unram).toNativeCMWord.c r) =
    (starRingEnd ℂ).comp (fromTorusPos E p h_unram r)
  rcases r with ⟨i, x⟩ | ⟨j, x, o⟩
  · rw [TorusCMWord.c_inl]
    set n : ℕ := x.1
    obtain ⟨_, h2m, hconj⟩ := inert_halfPeriod E p h_unram i
    have hm_eq : (cmFieldTorusWord E p h_unram).m i =
        Function.minimalPeriod (cmFrobPerm E p) (inertBaseEmb E p h_unram i) / 2 := rfl
    change (cmFrobPerm E p)^[(n + (cmFieldTorusWord E p h_unram).m i) %
        (2 * (cmFieldTorusWord E p h_unram).m i)] (inertBaseEmb E p h_unram i) =
      (starRingEnd ℂ).comp ((cmFrobPerm E p)^[n] (inertBaseEmb E p h_unram i))
    rw [hm_eq, h2m, Function.iterate_mod_minimalPeriod_eq, Function.iterate_add_apply, ← hconj,
      cmFrobPerm_iterate_conj]
  · rw [TorusCMWord.c_inr]
    cases o
    · rfl
    · change (cmFrobPerm E p)^[x.1] (splitBaseEmb E p h_unram j) =
        (starRingEnd ℂ).comp
          ((starRingEnd ℂ).comp ((cmFrobPerm E p)^[x.1] (splitBaseEmb E p h_unram j)))
      exact ((cmFieldWord E p).hc _).symm

lemma cmFieldTorusEquiv_symm_mark
    (h_unram : ∀ w : FinPlace E, (p : 𝓞 E) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1)
    (r : TorusPos (cmFieldTorusWord E p h_unram).m (cmFieldTorusWord E p h_unram).h) :
    (cmFieldWord E p).mark ((cmFieldTorusEquiv E p h_unram).symm r) ↔
      (cmFieldTorusWord E p h_unram).toNativeCMWord.mark r := by
  change (cmFieldWord E p).mark (fromTorusPos E p h_unram r) ↔
    (cmFieldTorusWord E p h_unram).toNativeCMWord.mark r
  rcases r with ⟨i, x⟩ | ⟨j, x, o⟩
  · rw [TorusCMWord.mark_inl]
    dsimp only [fromTorusPos, cmFieldTorusWord]
    have hxlt : x.1 < 2 * (Function.minimalPeriod (cmFrobPerm E p) (inertBaseEmb E p h_unram i) / 2) :=
      x.2
    rw [Nat.mod_eq_of_lt hxlt]
    split_ifs with h <;> simp [h]
  · rw [TorusCMWord.mark_inr]
    have hxlt : x.1 < Function.minimalPeriod (cmFrobPerm E p) (splitBaseEmb E p h_unram j) := x.2
    cases o
    · dsimp only [fromTorusPos, cmFieldTorusWord]
      rw [Nat.mod_eq_of_lt hxlt]
      split_ifs with h <;> simp [h]
    · dsimp only [fromTorusPos, cmFieldTorusWord]
      rw [Nat.mod_eq_of_lt hxlt]
      have hcm := (cmFieldWord E p).cm ((cmFrobPerm E p)^[x.1] (splitBaseEmb E p h_unram j))
      change (cmFieldWord E p).mark ((cmFieldWord E p).c _) ↔ _
      rw [hcm]
      split_ifs with h <;> simp [h]

/-- Exact bijection identifying the marked positions of `ERH.cmFieldTorusWord E p h_unram` with
`NumberField.InfinitePlace E`, intertwining `exitTimes`, `partner`, `radius`, `predMark`, and
`predExp` identically with `ERH.cmFieldWord E p`. -/
noncomputable def cmFieldTorus_markEquiv
    (h_unram : ∀ w : FinPlace E, (p : 𝓞 E) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1) :
    (cmFieldTorusWord E p h_unram).toNativeCMWord.Mark ≃ InfinitePlace E :=
  (NativeCMWord.markEquivOfEquiv (cmFieldTorusWord E p h_unram).toNativeCMWord (cmFieldWord E p)
    (cmFieldTorusEquiv E p h_unram).symm (cmFieldTorusEquiv_symm_mark E p h_unram)).trans
    (cmFieldWord_markEquiv E p)

lemma cmFieldTorus_exitTimes_eq
    (h_unram : ∀ w : FinPlace E, (p : 𝓞 E) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1)
    (τ : InfinitePlace E) :
    (cmFieldTorusWord E p h_unram).toNativeCMWord.exitTimes
        ((cmFieldTorus_markEquiv E p h_unram).symm τ) =
      (cmFieldWord E p).exitTimes ((cmFieldWord_markEquiv E p).symm τ) := by
  let eM := NativeCMWord.markEquivOfEquiv (cmFieldTorusWord E p h_unram).toNativeCMWord
    (cmFieldWord E p) (cmFieldTorusEquiv E p h_unram).symm (cmFieldTorusEquiv_symm_mark E p h_unram)
  have h := NativeCMWord.exitTimes_of_equiv (cmFieldTorusWord E p h_unram).toNativeCMWord
    (cmFieldWord E p) (cmFieldTorusEquiv E p h_unram).symm
    (cmFieldTorusEquiv_symm_g E p h_unram) (cmFieldTorusEquiv_symm_mark E p h_unram)
    ((cmFieldTorus_markEquiv E p h_unram).symm τ)
  rw [← h]
  congr 1
  exact eM.apply_symm_apply _

lemma cmFieldTorus_partner_eq
    (h_unram : ∀ w : FinPlace E, (p : 𝓞 E) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1)
    (e : ℕ) (τ : InfinitePlace E) :
    cmFieldTorus_markEquiv E p h_unram
        ((cmFieldTorusWord E p h_unram).toNativeCMWord.partner e
          ((cmFieldTorus_markEquiv E p h_unram).symm τ)) =
      cmFieldWord_markEquiv E p
        ((cmFieldWord E p).partner e ((cmFieldWord_markEquiv E p).symm τ)) := by
  let eM := NativeCMWord.markEquivOfEquiv (cmFieldTorusWord E p h_unram).toNativeCMWord
    (cmFieldWord E p) (cmFieldTorusEquiv E p h_unram).symm (cmFieldTorusEquiv_symm_mark E p h_unram)
  have h := NativeCMWord.partner_of_equiv (cmFieldTorusWord E p h_unram).toNativeCMWord
    (cmFieldWord E p) (cmFieldTorusEquiv E p h_unram).symm
    (cmFieldTorusEquiv_symm_g E p h_unram) (cmFieldTorusEquiv_symm_c E p h_unram)
    (cmFieldTorusEquiv_symm_mark E p h_unram) e ((cmFieldTorus_markEquiv E p h_unram).symm τ)
  have h1 : eM ((cmFieldTorus_markEquiv E p h_unram).symm τ) = (cmFieldWord_markEquiv E p).symm τ :=
    eM.apply_symm_apply _
  change cmFieldWord_markEquiv E p (eM ((cmFieldTorusWord E p h_unram).toNativeCMWord.partner e _)) = _
  rw [← h, h1]

lemma cmFieldTorus_radius_eq
    (h_unram : ∀ w : FinPlace E, (p : 𝓞 E) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1)
    (τ : InfinitePlace E) :
    (cmFieldTorusWord E p h_unram).toNativeCMWord.radius p
        ((cmFieldTorus_markEquiv E p h_unram).symm τ) =
      (cmFieldWord E p).radius p ((cmFieldWord_markEquiv E p).symm τ) := by
  let eM := NativeCMWord.markEquivOfEquiv (cmFieldTorusWord E p h_unram).toNativeCMWord
    (cmFieldWord E p) (cmFieldTorusEquiv E p h_unram).symm (cmFieldTorusEquiv_symm_mark E p h_unram)
  have h := NativeCMWord.radius_of_equiv (cmFieldTorusWord E p h_unram).toNativeCMWord
    (cmFieldWord E p) (cmFieldTorusEquiv E p h_unram).symm
    (cmFieldTorusEquiv_symm_g E p h_unram) (cmFieldTorusEquiv_symm_mark E p h_unram)
    p ((cmFieldTorus_markEquiv E p h_unram).symm τ)
  rw [← h]
  congr 1
  exact eM.apply_symm_apply _

lemma cmFieldTorus_predExp_eq
    (h_unram : ∀ w : FinPlace E, (p : 𝓞 E) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1)
    (τ : InfinitePlace E) :
    (cmFieldTorusWord E p h_unram).toNativeCMWord.predExp
        ((cmFieldTorus_markEquiv E p h_unram).symm τ) =
      (cmFieldWord E p).predExp ((cmFieldWord_markEquiv E p).symm τ) := by
  let eM := NativeCMWord.markEquivOfEquiv (cmFieldTorusWord E p h_unram).toNativeCMWord
    (cmFieldWord E p) (cmFieldTorusEquiv E p h_unram).symm (cmFieldTorusEquiv_symm_mark E p h_unram)
  have h := NativeCMWord.predExp_of_equiv (cmFieldTorusWord E p h_unram).toNativeCMWord
    (cmFieldWord E p) (cmFieldTorusEquiv E p h_unram).symm
    (cmFieldTorusEquiv_symm_g E p h_unram) (cmFieldTorusEquiv_symm_mark E p h_unram)
    ((cmFieldTorus_markEquiv E p h_unram).symm τ)
  rw [← h]
  congr 1
  exact eM.apply_symm_apply _

lemma cmFieldTorus_predMark_eq
    (h_unram : ∀ w : FinPlace E, (p : 𝓞 E) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1)
    (τ : InfinitePlace E) :
    cmFieldTorus_markEquiv E p h_unram
        ((cmFieldTorusWord E p h_unram).toNativeCMWord.predMark
          ((cmFieldTorus_markEquiv E p h_unram).symm τ)) =
      cmFieldWord_markEquiv E p
        ((cmFieldWord E p).predMark ((cmFieldWord_markEquiv E p).symm τ)) := by
  let eM := NativeCMWord.markEquivOfEquiv (cmFieldTorusWord E p h_unram).toNativeCMWord
    (cmFieldWord E p) (cmFieldTorusEquiv E p h_unram).symm (cmFieldTorusEquiv_symm_mark E p h_unram)
  have h := NativeCMWord.predMark_of_equiv (cmFieldTorusWord E p h_unram).toNativeCMWord
    (cmFieldWord E p) (cmFieldTorusEquiv E p h_unram).symm
    (cmFieldTorusEquiv_symm_g E p h_unram) (cmFieldTorusEquiv_symm_mark E p h_unram)
    ((cmFieldTorus_markEquiv E p h_unram).symm τ)
  have h1 : eM ((cmFieldTorus_markEquiv E p h_unram).symm τ) = (cmFieldWord_markEquiv E p).symm τ :=
    eM.apply_symm_apply _
  change cmFieldWord_markEquiv E p (eM ((cmFieldTorusWord E p h_unram).toNativeCMWord.predMark _)) = _
  rw [← h, h1]

omit [PadicPlace p] in
lemma resField_charP {w : FinPlace E} (hw : (p : 𝓞 E) ∈ w.asIdeal) : CharP (ResField w) p := by
  refine (CharP.charP_iff_prime_eq_zero hp.out).2 ?_
  have h0 : algebraMap (𝓞 E) (ResField w) (p : 𝓞 E) = 0 := (algebraMap_ResField_eq_zero).2 hw
  simpa using h0

lemma card_resField_inert
    (h_unram : ∀ w : FinPlace E, (p : 𝓞 E) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1)
    (i : CMInertPlace E p) [Fintype (ResField i.1)] :
    Fintype.card (ResField i.1) = p ^ (2 * (cmFieldTorusWord E p h_unram).m i) := by
  have h_orb := cmFrobPerm_orbit_unramified E p (inertBaseEmb E p h_unram i)
    (by rw [placeOfEmb_inertBaseEmb]; exact h_unram i.1 i.2.1)
  rw [placeOfEmb_inertBaseEmb] at h_orb
  have h2m : 2 * (cmFieldTorusWord E p h_unram).m i =
      Function.minimalPeriod (cmFrobPerm E p) (inertBaseEmb E p h_unram i) :=
    (inert_halfPeriod E p h_unram i).2.1
  rw [← Nat.card_eq_fintype_card, card_ResField, h_orb.1, h2m]

lemma card_resField_split
    (h_unram : ∀ w : FinPlace E, (p : 𝓞 E) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1)
    (j : CMSplitPair E p) [Fintype (ResField (splitPairRep j))] :
    Fintype.card (ResField (splitPairRep j)) = p ^ (cmFieldTorusWord E p h_unram).h j := by
  have h_orb := cmFrobPerm_orbit_unramified E p (splitBaseEmb E p h_unram j)
    (by rw [placeOfEmb_splitBaseEmb]; exact h_unram _ (splitPairRep_mem j))
  rw [placeOfEmb_splitBaseEmb] at h_orb
  rw [← Nat.card_eq_fintype_card, card_ResField, h_orb.1]
  rfl

end CMFieldTorusDecomposition

/-! ## 1c. Canonical Teichmüller Lifts into `ℂ_[p]ˣ` -/

section CanonicalTeichmuller

private lemma rootsOfUnity_residue_inj {p m : ℕ} [hp : Fact p.Prime] (hm : m.Coprime p)
    {ζ₁ ζ₂ : valRingCp p} (h₁ : ζ₁ ^ m = 1) (h₂ : ζ₂ ^ m = 1)
    (hres : IsLocalRing.residue (valRingCp p) ζ₁ = IsLocalRing.residue (valRingCp p) ζ₂) :
    ζ₁ = ζ₂ := by
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · exfalso; have := hp.out.two_le; simp at hm; omega
    · exact hpos
  let η : valRingCp p := ζ₁ * ζ₂ ^ (m - 1)
  have hη_pow : η ^ m = 1 := by
    dsimp [η]
    rw [mul_pow, ← pow_mul, mul_comm (m - 1), pow_mul, h₁, h₂, one_pow, one_mul]
  have hη_res : IsLocalRing.residue (valRingCp p) η = 1 := by
    dsimp [η]
    rw [map_mul, map_pow, hres, ← pow_succ', Nat.sub_add_cancel hm_pos, ← map_pow, h₂, map_one]
  have h_fac : (η - 1) * ∑ k ∈ Finset.range m, η ^ k = 0 := by
    rw [mul_comm, geom_sum_mul, hη_pow, sub_self]
  have h_sum_ne : ∑ k ∈ Finset.range m, η ^ k ≠ 0 := by
    intro h0
    have hres0 := congrArg (IsLocalRing.residue (valRingCp p)) h0
    simp only [map_sum, map_pow, hη_res, one_pow, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one, map_zero] at hres0
    have h_dvd : p ∣ m :=
      (CharP.cast_eq_zero_iff (IsLocalRing.ResidueField (valRingCp p)) p m).1 hres0
    exact hp.out.not_dvd_one (hm.gcd_eq_one ▸ Nat.dvd_gcd h_dvd dvd_rfl)
  have hη1 : η = 1 := sub_eq_zero.1 ((mul_eq_zero.1 h_fac).resolve_right h_sum_ne)
  calc ζ₁ = ζ₁ * ζ₂ ^ m := by rw [h₂, mul_one]
    _ = η * ζ₂ := by dsimp [η]; rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hm_pos]
    _ = ζ₂ := by rw [hη1, one_mul]

private lemma card_sub_one_coprime_char {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K]
    [Fintype K] [CharP K p] : 0 < Fintype.card K - 1 ∧ (Fintype.card K - 1).Coprime p := by
  obtain ⟨n, _, hcard⟩ := FiniteField.card K p
  have hgt : 1 < p ^ (n : ℕ) := one_lt_pow₀ hp.out.one_lt n.2.ne'
  refine ⟨by omega, ?_⟩
  rw [hcard, Nat.coprime_comm]
  refine hp.out.coprime_iff_not_dvd.2 fun hd ↦ ?_
  have hdvd : p ∣ p ^ (n : ℕ) := dvd_pow_self p n.2.ne'
  exact hp.out.not_dvd_one ((Nat.dvd_sub_iff_right hgt.le hdvd).1 hd)

private lemma exists_teichmullerLift_val {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K]
    [Fintype K] [CharP K p] (φ : K →+* IsLocalRing.ResidueField (valRingCp p)) (u : Kˣ) :
    ∃ ζ : valRingCp p, ζ ^ (Fintype.card K - 1) = 1 ∧
      IsLocalRing.residue (valRingCp p) ζ = φ (u : K) := by
  set m : ℕ := Fintype.card K - 1
  obtain ⟨hm_pos, hm_cop⟩ := card_sub_one_coprime_char (p := p) (K := K)
  have : NeZero m := ⟨hm_pos.ne'⟩
  obtain ⟨η₀, hη₀⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ_[p] m
  let η : valRingCp p := ⟨η₀, (hη₀.isOfFinOrder hm_pos.ne').norm_eq_one.le⟩
  have hη_pow : η ^ m = 1 := Subtype.ext hη₀.pow_eq_one
  let S : Finset (IsLocalRing.ResidueField (valRingCp p)) :=
    (Finset.range m).image fun k ↦ IsLocalRing.residue (valRingCp p) (η ^ k)
  have hS_card : S.card = m := by
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_range m
    · intro a ha b hb hab
      have heq := rootsOfUnity_residue_inj hm_cop
        (by rw [← pow_mul, mul_comm a, pow_mul, hη_pow, one_pow])
        (by rw [← pow_mul, mul_comm b, pow_mul, hη_pow, one_pow]) hab
      have hη_eq : η₀ ^ a = η₀ ^ b := congrArg Subtype.val heq
      exact hη₀.pow_inj (Finset.mem_range.1 ha) (Finset.mem_range.1 hb) hη_eq
  let P_poly : Polynomial (IsLocalRing.ResidueField (valRingCp p)) := Polynomial.X ^ m - 1
  have hP_ne : P_poly ≠ 0 := by
    simpa [P_poly] using Polynomial.X_pow_sub_C_ne_zero (R := IsLocalRing.ResidueField (valRingCp p))
      hm_pos (1 : IsLocalRing.ResidueField (valRingCp p))
  have hS_sub : S.val ⊆ P_poly.roots := by
    intro a ha
    have ha' : a ∈ S := ha
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 ha'
    rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot]
    simp only [P_poly, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, ← map_pow]
    rw [← pow_mul, mul_comm k m, pow_mul, hη_pow, one_pow, map_one, sub_self]
  have h_roots_le : P_poly.roots.card ≤ m :=
    (Polynomial.card_roots' P_poly).trans
      ((Polynomial.natDegree_sub_le _ _).trans (max_le (Polynomial.natDegree_X_pow_le _) (by simp)))
  have hS_eq : S.val = P_poly.roots :=
    Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset S.nodup).2 hS_sub) (by
      rw [Finset.card_def] at hS_card; omega)
  have hu_pow : (u : K) ^ m = 1 := by
    have hcard : Fintype.card Kˣ = m := Fintype.card_units K
    have h1 := pow_card_eq_one (x := u)
    rw [hcard] at h1
    exact congrArg Units.val h1
  have hφ_root : φ (u : K) ∈ P_poly.roots := by
    rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot]
    simp only [P_poly, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, ← map_pow, hu_pow, map_one, sub_self]
  have hφ_S : φ (u : K) ∈ S := by rw [← Finset.mem_val, hS_eq]; exact hφ_root
  obtain ⟨k, -, hk⟩ := Finset.mem_image.1 hφ_S
  exact ⟨η ^ k, by rw [← pow_mul, mul_comm k m, pow_mul, hη_pow, one_pow], hk⟩

/-- **Canonical Teichmüller character** `Kˣ →* ℂ_[p]ˣ` associated to any embedding
`φ : K →+* ResidueField (valRingCp p)` of a finite field `K` of characteristic `p`: sends each
`u : Kˣ` to the **unique** `(card K - 1)`-th root of unity in `(valRingCp p)ˣ` reducing to `φ u`. -/
noncomputable def teichmullerLift {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Fintype K]
    [CharP K p] (φ : K →+* IsLocalRing.ResidueField (valRingCp p)) : Kˣ →* ℂ_[p]ˣ where
  toFun u :=
    let h := exists_teichmullerLift_val φ u
    Units.mk0 (h.choose : ℂ_[p]) (by
      intro h0
      have h1 : h.choose = 0 := Subtype.ext h0
      have hpow := h.choose_spec.1
      rw [h1, zero_pow (card_sub_one_coprime_char (p := p) (K := K)).1.ne'] at hpow
      exact zero_ne_one hpow)
  map_one' := by
    apply Units.ext
    have h := exists_teichmullerLift_val φ 1
    change (h.choose : ℂ_[p]) = 1
    have heq := rootsOfUnity_residue_inj (card_sub_one_coprime_char (p := p) (K := K)).2
      h.choose_spec.1 (one_pow _) (by rw [h.choose_spec.2, Units.val_one, map_one, map_one])
    exact congrArg Subtype.val heq
  map_mul' u v := by
    apply Units.ext
    have hu := exists_teichmullerLift_val φ u
    have hv := exists_teichmullerLift_val φ v
    have huv := exists_teichmullerLift_val φ (u * v)
    change (huv.choose : ℂ_[p]) = (hu.choose : ℂ_[p]) * (hv.choose : ℂ_[p])
    have heq := rootsOfUnity_residue_inj (ζ₂ := hu.choose * hv.choose)
      (card_sub_one_coprime_char (p := p) (K := K)).2
      huv.choose_spec.1 (by rw [mul_pow, hu.choose_spec.1, hv.choose_spec.1, one_mul])
      (by rw [huv.choose_spec.2, map_mul, hu.choose_spec.2, hv.choose_spec.2, Units.val_mul, map_mul])
    exact congrArg Subtype.val heq

lemma teichmullerLift_mem {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Fintype K] [CharP K p]
    (φ : K →+* IsLocalRing.ResidueField (valRingCp p)) (u : Kˣ) :
    (teichmullerLift φ u : ℂ_[p]) ∈ valRingCp p :=
  (exists_teichmullerLift_val φ u).choose.2

lemma teichmullerLift_pow_card_sub_one {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Fintype K]
    [CharP K p] (φ : K →+* IsLocalRing.ResidueField (valRingCp p)) (u : Kˣ) :
    teichmullerLift φ u ^ (Fintype.card K - 1) = 1 :=
  Units.ext (congrArg Subtype.val (exists_teichmullerLift_val φ u).choose_spec.1)

lemma teichmullerLift_residue {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Fintype K] [CharP K p]
    (φ : K →+* IsLocalRing.ResidueField (valRingCp p)) (u : Kˣ) :
    IsLocalRing.residue (valRingCp p) ⟨(teichmullerLift φ u : ℂ_[p]), teichmullerLift_mem φ u⟩ =
      φ (u : K) :=
  (exists_teichmullerLift_val φ u).choose_spec.2

lemma teichmullerLift_unique {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Fintype K] [CharP K p]
    (φ : K →+* IsLocalRing.ResidueField (valRingCp p)) (u : Kˣ)
    {ζ : ℂ_[p]ˣ} (hmem : (ζ : ℂ_[p]) ∈ valRingCp p) {m : ℕ} (hm : m.Coprime p) (hpow : ζ ^ m = 1)
    (hres : IsLocalRing.residue (valRingCp p) ⟨(ζ : ℂ_[p]), hmem⟩ = φ (u : K)) :
    ζ = teichmullerLift φ u := by
  have hm_cop : ((Fintype.card K - 1) * m).Coprime p :=
    (card_sub_one_coprime_char (p := p) (K := K)).2.mul_left hm
  let z₁ : valRingCp p := ⟨(ζ : ℂ_[p]), hmem⟩
  let z₂ : valRingCp p := ⟨(teichmullerLift φ u : ℂ_[p]), teichmullerLift_mem φ u⟩
  have h1 : z₁ ^ ((Fintype.card K - 1) * m) = 1 := Subtype.ext <| by
    change (ζ : ℂ_[p]) ^ ((Fintype.card K - 1) * m) = 1
    rw [mul_comm, pow_mul, ← Units.val_pow_eq_pow_val, hpow, Units.val_one, one_pow]
  have h2 : z₂ ^ ((Fintype.card K - 1) * m) = 1 := Subtype.ext <| by
    change (teichmullerLift φ u : ℂ_[p]) ^ ((Fintype.card K - 1) * m) = 1
    rw [pow_mul, ← Units.val_pow_eq_pow_val, teichmullerLift_pow_card_sub_one φ u, Units.val_one,
      one_pow]
  have heq := rootsOfUnity_residue_inj hm_cop h1 h2 (hres.trans (teichmullerLift_residue φ u).symm)
  exact Units.ext (congrArg Subtype.val heq)

lemma teichmullerLift_injective {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Fintype K] [CharP K p]
    (φ : K →+* IsLocalRing.ResidueField (valRingCp p)) : Function.Injective (teichmullerLift φ) := by
  intro u v huv
  have hres : φ (u : K) = φ (v : K) := by
    rw [← teichmullerLift_residue φ u, ← teichmullerLift_residue φ v]
    congr 2
    exact congrArg Units.val huv
  exact Units.ext (φ.injective hres)

lemma teichmullerLift_comp {p : ℕ} [Fact p.Prime] {K₁ K₂ : Type*} [Field K₁] [Fintype K₁]
    [CharP K₁ p] [Field K₂] [Fintype K₂] [CharP K₂ p]
    (φ : K₂ →+* IsLocalRing.ResidueField (valRingCp p)) (ψ : K₁ →+* K₂) (u : K₁ˣ) :
    teichmullerLift φ (Units.map ψ.toMonoidHom u) = teichmullerLift (φ.comp ψ) u := by
  refine teichmullerLift_unique (φ.comp ψ) u (teichmullerLift_mem φ _)
    (card_sub_one_coprime_char (p := p) (K := K₂)).2 (teichmullerLift_pow_card_sub_one φ _) ?_
  simpa using teichmullerLift_residue φ (Units.map ψ.toMonoidHom u)

/-- Canonical Teichmüller character `(ZMod p)ˣ →* ℂ_[p]ˣ` reducing to the identity mod `p`. -/
noncomputable def teichmullerZMod (p : ℕ) [Fact p.Prime] : (ZMod p)ˣ →* ℂ_[p]ˣ :=
  teichmullerLift (ZMod.castHom dvd_rfl (IsLocalRing.ResidueField (valRingCp p)))

lemma teichmullerZMod_injective (p : ℕ) [Fact p.Prime] : Function.Injective (teichmullerZMod p) :=
  teichmullerLift_injective _

/-- Canonical residue-field embedding `ResField (placeOfEmb (ιₚ ∘ σ)) →+* ResidueField (valRingCp p)`
induced by `ιₚ ∘ σ : 𝓞 E →+* valRingCp p`. -/
noncomputable def resFieldToCpRes {E : Type} [Field E] [NumberField E] {p : ℕ} [Fact p.Prime]
    [PadicPlace p] (σ : E →+* ℂ) :
    ResField (placeOfEmb (ιₚ.comp σ)) →+* IsLocalRing.ResidueField (valRingCp p) :=
  let w := placeOfEmb (ιₚ.comp σ)
  let φ_int : 𝓞 E →+* valRingCp p :=
    { toFun := fun x ↦ ⟨ιₚ (σ (x : E)), norm_ringOfIntegers_le (ιₚ.comp σ) x⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y ↦ Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun x y ↦ Subtype.ext (by simp) }
  let ψ : 𝓞 E →+* IsLocalRing.ResidueField (valRingCp p) :=
    (IsLocalRing.residue (valRingCp p)).comp φ_int
  let hker : RingHom.ker (algebraMap (𝓞 E) (ResField w)) = w.asIdeal := Ideal.ext fun _ ↦
    algebraMap_ResField_eq_zero
  let eQ : ResField w ≃+* 𝓞 E ⧸ w.asIdeal :=
    (RingHom.quotientKerEquivOfSurjective (algebraMap_ResField_surjective w)).symm.trans
      (Ideal.quotEquivOfEq hker)
  let liftΨ : 𝓞 E ⧸ w.asIdeal →+* IsLocalRing.ResidueField (valRingCp p) :=
    Ideal.Quotient.lift w.asIdeal ψ fun x hx ↦ by
      have hlt : ‖ιₚ (σ (x : E))‖ < 1 := (mem_placeOfEmb (ιₚ.comp σ) x).1 hx
      exact (IsLocalRing.residue_eq_zero_iff (φ_int x)).2
        (by
          rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_integer_iff_norm_eq_one]
          exact hlt.ne)
  liftΨ.comp eQ.toRingHom

lemma resFieldToCpRes_algebraMap {E : Type} [Field E] [NumberField E] {p : ℕ} [Fact p.Prime]
    [PadicPlace p] (σ : E →+* ℂ) (x : 𝓞 E) :
    resFieldToCpRes σ (algebraMap (𝓞 E) (ResField (placeOfEmb (ιₚ.comp σ))) x) =
      IsLocalRing.residue (valRingCp p) ⟨ιₚ (σ (x : E)), norm_ringOfIntegers_le (ιₚ.comp σ) x⟩ := by
  let w := placeOfEmb (ιₚ.comp σ)
  let hker : RingHom.ker (algebraMap (𝓞 E) (ResField w)) = w.asIdeal := Ideal.ext fun _ ↦
    algebraMap_ResField_eq_zero
  have he : ((RingHom.quotientKerEquivOfSurjective (algebraMap_ResField_surjective w)).symm.trans
      (Ideal.quotEquivOfEq hker)) (algebraMap (𝓞 E) (ResField w) x) =
        Ideal.Quotient.mk w.asIdeal x := by
    change Ideal.quotEquivOfEq hker
        ((RingHom.quotientKerEquivOfSurjective (algebraMap_ResField_surjective w)).symm
          (algebraMap (𝓞 E) (ResField w) x)) = Ideal.Quotient.mk w.asIdeal x
    have h1 : (RingHom.quotientKerEquivOfSurjective (algebraMap_ResField_surjective w)).symm
        (algebraMap (𝓞 E) (ResField w) x) = Ideal.Quotient.mk _ x := by
      apply (RingHom.quotientKerEquivOfSurjective (algebraMap_ResField_surjective w)).injective
      rw [RingEquiv.apply_symm_apply]
      rfl
    rw [h1]
    rfl
  dsimp only [resFieldToCpRes]
  rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
  erw [he]
  rfl

/-- Ring isomorphism between `ResField w₁` and `ResField w₂` induced by an equality `w₁ = w₂`. -/
def resFieldEquivOfEq {E : Type} [Field E] [NumberField E] {w₁ w₂ : FinPlace E} (h : w₁ = w₂) :
    ResField w₁ ≃+* ResField w₂ := by
  subst h; exact RingEquiv.refl _

private lemma resFieldEquivOfEq_algebraMap {E : Type} [Field E] [NumberField E]
    {w₁ w₂ : FinPlace E} (h : w₁ = w₂) (x : 𝓞 E) :
    resFieldEquivOfEq h (algebraMap (𝓞 E) (ResField w₁) x) = algebraMap (𝓞 E) (ResField w₂) x := by
  subst h; rfl

@[instance_reducible]
private noncomputable def instFintypeResFieldOfEmb {E : Type} [Field E] [NumberField E]
    {p : ℕ} [Fact p.Prime] [PadicPlace p] (σ : E →+* ℂ) :
    Fintype (ResField (placeOfEmb (ιₚ.comp σ))) :=
  Fintype.ofFinite _

private lemma instCharPResFieldOfEmb {E : Type} [Field E] [NumberField E]
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] (σ : E →+* ℂ) :
    CharP (ResField (placeOfEmb (ιₚ.comp σ))) p :=
  (CharP.charP_iff_prime_eq_zero hp.out).2 (by
    have h0 : algebraMap (𝓞 E) (ResField (placeOfEmb (ιₚ.comp σ))) (p : 𝓞 E) = 0 :=
      algebraMap_ResField_eq_zero.2 (natCast_mem_placeOfEmb (ιₚ.comp σ))
    simpa using h0)

/-- **Canonical Teichmüller character at a complex embedding `σ : E →+* ℂ`:**
maps `(ResField (placeOfEmb (ιₚ ∘ σ)))ˣ →* ℂ_[p]ˣ` via `ERH.teichmullerLift (resFieldToCpRes σ)`. -/
noncomputable def teichmullerOfEmb {E : Type} [Field E] [NumberField E] {p : ℕ} [hp : Fact p.Prime]
    [PadicPlace p] (σ : E →+* ℂ) :
    (ResField (placeOfEmb (ιₚ.comp σ)))ˣ →* ℂ_[p]ˣ :=
  let _ := instFintypeResFieldOfEmb σ
  let _ := instCharPResFieldOfEmb σ
  teichmullerLift (resFieldToCpRes σ)

lemma teichmullerOfEmb_injective {E : Type} [Field E] [NumberField E] {p : ℕ} [Fact p.Prime]
    [PadicPlace p] (σ : E →+* ℂ) : Function.Injective (teichmullerOfEmb σ) := by
  let _ := instFintypeResFieldOfEmb σ
  let _ := instCharPResFieldOfEmb σ
  exact teichmullerLift_injective (resFieldToCpRes σ)

lemma teichmullerOfEmb_algebraMap_zmod {E : Type} [Field E] [NumberField E] {p : ℕ}
    [hp : Fact p.Prime] [PadicPlace p] (σ : E →+* ℂ)
    [Algebra (ZMod p) (ResField (placeOfEmb (ιₚ.comp σ)))] (r : (ZMod p)ˣ) :
    teichmullerOfEmb σ
        (Units.map (algebraMap (ZMod p) (ResField (placeOfEmb (ιₚ.comp σ))) : ZMod p →* _) r) =
      teichmullerZMod p r := by
  let _ := instFintypeResFieldOfEmb σ
  let _ := instCharPResFieldOfEmb σ
  have hcomp : (resFieldToCpRes σ).comp (algebraMap (ZMod p) (ResField (placeOfEmb (ιₚ.comp σ)))) =
      ZMod.castHom dvd_rfl (IsLocalRing.ResidueField (valRingCp p)) := by
    ext x
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective x
    simp
  change teichmullerLift (resFieldToCpRes σ)
      (Units.map (algebraMap (ZMod p) (ResField (placeOfEmb (ιₚ.comp σ)))).toMonoidHom r) =
    teichmullerLift _ r
  rw [teichmullerLift_comp, hcomp]

lemma teichmullerOfEmb_pow_p_pow {E : Type} [Field E] [CMType E] {p : ℕ} [hp : Fact p.Prime]
    [PadicPlace p] (σ : E →+* ℂ) (k : ℕ) (u : (ResField (placeOfEmb (ιₚ.comp σ)))ˣ) :
    teichmullerOfEmb σ u ^ p ^ k =
      teichmullerOfEmb ((cmFrobPerm E p)^[k] σ)
        (Units.map (resFieldEquivOfEq (cmFrobPerm_place_and_congr E p k σ).1.symm).toMonoidHom u) := by
  let σ' := (cmFrobPerm E p)^[k] σ
  let hw : placeOfEmb (ιₚ.comp σ') = placeOfEmb (ιₚ.comp σ) := (cmFrobPerm_place_and_congr E p k σ).1
  let _ := instFintypeResFieldOfEmb σ
  let _ := instCharPResFieldOfEmb σ
  let _ := instFintypeResFieldOfEmb σ'
  let _ := instCharPResFieldOfEmb σ'
  obtain ⟨x, hx⟩ := algebraMap_ResField_surjective (placeOfEmb (ιₚ.comp σ)) (u : ResField (placeOfEmb (ιₚ.comp σ)))
  have hmem : ((teichmullerOfEmb σ u ^ p ^ k : ℂ_[p]ˣ) : ℂ_[p]) ∈ valRingCp p := by
    rw [Units.val_pow_eq_pow_val]
    exact pow_mem (teichmullerLift_mem (resFieldToCpRes σ) u) _
  have hpow : (teichmullerOfEmb σ u ^ p ^ k) ^ (Fintype.card (ResField (placeOfEmb (ιₚ.comp σ))) - 1) = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    exact (congrArg (· ^ p ^ k) (teichmullerLift_pow_card_sub_one (resFieldToCpRes σ) u)).trans (one_pow _)
  refine teichmullerLift_unique (resFieldToCpRes σ') _ hmem
    (card_sub_one_coprime_char (p := p) (K := ResField (placeOfEmb (ιₚ.comp σ)))).2 hpow ?_
  have hcast :
      ((Units.map (resFieldEquivOfEq hw.symm).toMonoidHom u :
        (ResField (placeOfEmb (ιₚ.comp σ')))ˣ) : ResField (placeOfEmb (ιₚ.comp σ'))) =
      algebraMap (𝓞 E) (ResField (placeOfEmb (ιₚ.comp σ'))) x := by
    change resFieldEquivOfEq hw.symm (u : ResField (placeOfEmb (ιₚ.comp σ))) = _
    rw [← hx]
    exact resFieldEquivOfEq_algebraMap hw.symm x
  rw [hcast, resFieldToCpRes_algebraMap]
  have hres_lhs :
      IsLocalRing.residue (valRingCp p) ⟨((teichmullerOfEmb σ u ^ p ^ k : ℂ_[p]ˣ) : ℂ_[p]), hmem⟩ =
        (resFieldToCpRes σ (u : ResField (placeOfEmb (ιₚ.comp σ)))) ^ p ^ k := by
    have hsub : (⟨((teichmullerOfEmb σ u ^ p ^ k : ℂ_[p]ˣ) : ℂ_[p]), hmem⟩ : valRingCp p) =
        (⟨(teichmullerOfEmb σ u : ℂ_[p]), teichmullerLift_mem (resFieldToCpRes σ) u⟩ :
          valRingCp p) ^ p ^ k :=
      Subtype.ext (by
        change ((teichmullerOfEmb σ u ^ p ^ k : ℂ_[p]ˣ) : ℂ_[p]) =
          (teichmullerOfEmb σ u : ℂ_[p]) ^ p ^ k
        exact Units.val_pow_eq_pow_val (teichmullerOfEmb σ u) (p ^ k))
    rw [hsub, map_pow]
    exact congrArg (· ^ p ^ k) (teichmullerLift_residue (resFieldToCpRes σ) u)
  rw [hres_lhs, ← hx, resFieldToCpRes_algebraMap, ← map_pow]
  have hdiff : ‖((⟨ιₚ (σ (x : E)), norm_ringOfIntegers_le (ιₚ.comp σ) x⟩ ^ p ^ k -
      ⟨ιₚ (σ' (x : E)), norm_ringOfIntegers_le (ιₚ.comp σ') x⟩ : valRingCp p) : ℂ_[p])‖ < 1 := by
    change ‖ιₚ (σ (x : E)) ^ p ^ k - ιₚ (σ' (x : E))‖ < 1
    rw [norm_sub_rev]
    exact (cmFrobPerm_place_and_congr E p k σ).2 x
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal,
    mem_nonunits_iff, isUnit_integer_iff_norm_eq_one]
  exact hdiff.ne

end CanonicalTeichmuller

/-! ## 2. Lifting `ERH.TranslatedCommonFrame` to `embValRing`-Spans (Standard Data) -/

private theorem TranslatedCommonFrame.of_span_embValRing_h_rep {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {Φ n' n M : Type} [Fintype Φ] [Fintype n'] [Fintype n] [AddCommGroup M] [Module ℂ M]
    (J : M →ₗ[ℂ] MvPowerSeries (Φ × n' × n) ℂ)
    {u : MvPowerSeries (Φ × Unit) ℂ_[p]} {t : Φ → ℂ_[p]}
    (s_scale : Φ → ℂ_[p]) (N₀ : ℕ) (S_gen : Set M)
    (h_gen : ∀ f ∈ S_gen, ∃ H_f : MvPowerSeries (Φ × n' × n) ℂ_[p],
      H_f.rescale (fun z : Φ × n' × n ↦ t z.1) ∈ seriesToCp.range ∧
      ((J f).map ιₚ).rescale (fun z : Φ × n' × n ↦ s_scale z.1) =
        (∏ i : n' × n, u.subst fun z : Φ × Unit ↦ MvPowerSeries.X (z.1, i)) ^ N₀ * H_f) :
    ∀ F ∈ ({F | ∃ f ∈ (Submodule.span (embValRing (p := p)) S_gen : Set M), F = (J f).map ιₚ} :
      Set (MvPowerSeries (Φ × n' × n) ℂ_[p])),
      ∃ (N_f : ℕ) (H_f : MvPowerSeries (Φ × n' × n) ℂ_[p]),
        H_f.rescale (fun z : Φ × n' × n ↦ t z.1) ∈ seriesToCp.range ∧
        F.rescale (fun z : Φ × n' × n ↦ s_scale z.1) =
          (∏ i : n' × n, u.subst fun z : Φ × Unit ↦ MvPowerSeries.X (z.1, i)) ^ N_f * H_f := by
  rintro _ ⟨f, hf, rfl⟩
  refine ⟨N₀, ?_⟩
  change f ∈ Submodule.span (embValRing (p := p)) S_gen at hf
  refine Submodule.span_induction (fun g hg ↦ h_gen g hg) ?_ ?_ ?_ hf
  · refine ⟨0, by simp, ?_⟩
    simp
  · rintro f₁ f₂ _ _ ⟨H₁, hH₁, heq₁⟩ ⟨H₂, hH₂, heq₂⟩
    refine ⟨H₁ + H₂, ?_, ?_⟩
    · rw [map_add]; exact add_mem hH₁ hH₂
    · rw [map_add, map_add, map_add, heq₁, heq₂, mul_add]
  · rintro r g _ ⟨H, hH, heq⟩
    let rCp : valRingCp p := ⟨ιₚ (r : ℂ), r.property⟩
    refine ⟨C (rCp : ℂ_[p]) * H, ?_, ?_⟩
    · rw [map_mul]
      have hC : (C (rCp : ℂ_[p]) : MvPowerSeries (Φ × n' × n) ℂ_[p]).rescale
          (fun z : Φ × n' × n ↦ t z.1) ∈ seriesToCp.range := by
        refine ⟨C rCp, ?_⟩
        ext d
        rw [coeff_rescale]
        by_cases hd : d = 0
        · subst hd; simp [rCp]
        · simp [coeff_C, hd]
      exact mul_mem hC hH
    · have hsmul : ((J ((r : ℂ) • g)).map ιₚ) = C (rCp : ℂ_[p]) * (J g).map ιₚ := by
        ext d
        simp [map_smul, coeff_C_mul, rCp]
      have h_resc_C : (C (rCp : ℂ_[p]) : MvPowerSeries (Φ × n' × n) ℂ_[p]).rescale
          (fun z : Φ × n' × n ↦ s_scale z.1) = C (rCp : ℂ_[p]) := by
        ext d
        rw [coeff_rescale]
        by_cases hd : d = 0
        · subst hd; simp
        · simp [coeff_C, hd]
      change ((J ((r : ℂ) • g)).map ιₚ).rescale (fun z ↦ s_scale z.1) = _
      rw [hsmul, map_mul, h_resc_C, heq]
      ring

/-- **Span closure of `ERH.TranslatedCommonFrame` (`erh-17` eq. (1)):**
if a `ℂ`-linear jet map `J : M →ₗ[ℂ] MvPowerSeries (Φ × n' × n) ℂ` (such as `V.jetSeries c`)
satisfies the common-frame representation eq. (7) with fixed polarization multiplier `N₀` on every
generator `f ∈ S_gen` (such as individual finite Heisenberg translates of the integral vacuum),
then the ENTIRE `embValRing`-span `Submodule.span embValRing S_gen` (matching `standardData V δ`)
satisfies `ERH.TranslatedCommonFrame`. -/
noncomputable def TranslatedCommonFrame.of_span_embValRing {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {Φ n' n M : Type} [Fintype Φ] [Fintype n'] [Fintype n] [AddCommGroup M] [Module ℂ M]
    (J : M →ₗ[ℂ] MvPowerSeries (Φ × n' × n) ℂ)
    {u : MvPowerSeries (Φ × Unit) ℂ_[p]} {t : Φ → ℂ_[p]}
    (s_scale : Φ → ℂ_[p]) (hs_unit : ∀ τ : Φ, ‖s_scale τ‖ = 1)
    (N₀ : ℕ) (S_gen : Set M)
    (h_gen : ∀ f ∈ S_gen, ∃ H_f : MvPowerSeries (Φ × n' × n) ℂ_[p],
      H_f.rescale (fun z : Φ × n' × n ↦ t z.1) ∈ seriesToCp.range ∧
      ((J f).map ιₚ).rescale (fun z : Φ × n' × n ↦ s_scale z.1) =
        (∏ i : n' × n, u.subst fun z : Φ × Unit ↦ MvPowerSeries.X (z.1, i)) ^ N₀ * H_f) :
    TranslatedCommonFrame p u t
      {F | ∃ f ∈ (Submodule.span (embValRing (p := p)) S_gen : Set M), F = (J f).map ιₚ} where
  s_scale := s_scale
  hs_unit := hs_unit
  h_rep := TranslatedCommonFrame.of_span_embValRing_h_rep J s_scale N₀ S_gen h_gen

/-! ## 3. Constructing the Finite Similitude Torus & Compatible Teichmüller Characters -/

section SimilitudeTorusConstruction

variable (p : ℕ) [hp : Fact p.Prime] {ι κ : Type} [Fintype ι] [Fintype κ]
  (kI : ι → Type) [∀ i, Field (kI i)] [∀ i, Fintype (kI i)] [∀ i, Algebra (ZMod p) (kI i)]
  (kS : κ → Type) [∀ j, Field (kS j)] [∀ j, Fintype (kS j)] [∀ j, Algebra (ZMod p) (kS j)]
  (m : ι → ℕ)

/-- **The finite similitude torus subgroup**
`{γ ∈ (∀ i, (kI i)ˣ) × (∀ j, (kS j)ˣ × (kS j)ˣ) × (ZMod p)ˣ | IsTorus kI kS m γ}`. -/
def similitudeTorus :
    Subgroup ((∀ i, (kI i)ˣ) × (∀ j, (kS j)ˣ × (kS j)ˣ) × (ZMod p)ˣ) where
  carrier := {γ | IsTorus kI kS m γ}
  one_mem' := ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩
  mul_mem' {a b} ha hb := by
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · simp only [Prod.fst_mul, Pi.mul_apply, mul_pow, ha.1 i, hb.1 i, Prod.snd_mul, map_mul]
    · simp only [Prod.snd_mul, Prod.fst_mul, Pi.mul_apply]
      calc (a.2.1 j).1 * (b.2.1 j).1 * ((a.2.1 j).2 * (b.2.1 j).2)
          = ((a.2.1 j).1 * (a.2.1 j).2) * ((b.2.1 j).1 * (b.2.1 j).2) := mul_mul_mul_comm _ _ _ _
        _ = Units.map (algebraMap (ZMod p) (kS j) : ZMod p →* kS j) (a.2.2 * b.2.2) := by
            rw [ha.2 j, hb.2 j, map_mul]
  inv_mem' {a} ha := by
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · simp only [Prod.fst_inv, Pi.inv_apply, inv_pow, ha.1 i, Prod.snd_inv, map_inv]
    · simp only [Prod.snd_inv, Prod.fst_inv, Pi.inv_apply, ← mul_inv, ha.2 j, map_inv]

/-- The order of `ERH.similitudeTorus p kI kS m` is ALWAYS coprime to `p` (since it divides the
product of `(p^(2 m i) - 1)`, `(p^(h j) - 1)^2`, and `p - 1`). -/
theorem card_similitudeTorus_coprime {h : κ → ℕ}
    (hm : ∀ i, 0 < m i) (hh : ∀ j, 0 < h j)
    (hcardI : ∀ i, Fintype.card (kI i) = p ^ (2 * m i))
    (hcardS : ∀ j, Fintype.card (kS j) = p ^ h j) :
    (Nat.card (similitudeTorus p kI kS m)).Coprime p := by
  have h_sub_cop (k : ℕ) (hk : 0 < k) : (p ^ k - 1).Coprime p := by
    have h1 : 1 ≤ p ^ k := Nat.one_le_pow k p hp.out.pos
    rw [Nat.coprime_comm]
    refine hp.out.coprime_iff_not_dvd.2 fun hd ↦ ?_
    have h_dvd_pow : p ∣ p ^ k := dvd_pow_self p hk.ne'
    have h_one : p ∣ 1 := (Nat.dvd_sub_iff_right h1 h_dvd_pow).1 hd
    exact hp.out.not_dvd_one h_one
  have h_unit_card (K : Type) [Field K] [Fintype K] {k : ℕ} (hk : 0 < k)
      (hc : Fintype.card K = p ^ k) : (Nat.card Kˣ).Coprime p := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, hc]
    exact h_sub_cop k hk
  have h_amb :
      (Nat.card ((∀ i, (kI i)ˣ) × (∀ j, (kS j)ˣ × (kS j)ˣ) × (ZMod p)ˣ)).Coprime p := by
    simp only [Nat.card_prod, Nat.card_pi]
    refine Nat.Coprime.mul_left ?_ (Nat.Coprime.mul_left ?_ ?_)
    · exact Nat.Coprime.prod_left fun i _ ↦
        h_unit_card (kI i) (by have := hm i; omega) (hcardI i)
    · exact Nat.Coprime.prod_left fun j _ ↦ by
        have hj := h_unit_card (kS j) (hh j) (hcardS j)
        exact hj.mul_left hj
    · rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
      simpa using h_sub_cop 1 one_pos
  exact h_amb.coprime_dvd_left (Subgroup.card_subgroup_dvd_card _)

private theorem exists_coprime_modEq {n d u : ℕ} (hn_pos : 0 < n) (hd_pos : 0 < d) (hdn : d ∣ n)
    (hu : u.Coprime d) : ∃ v : ℕ, v ≡ u [MOD d] ∧ v.Coprime n := by
  let A : ℕ := ∏ q ∈ n.primeFactors.filter (· ∣ d), q ^ n.factorization q
  let B : ℕ := ∏ q ∈ n.primeFactors.filter (fun q ↦ ¬ q ∣ d), q ^ n.factorization q
  have hAB : A * B = n := by
    rw [Finset.prod_filter_mul_prod_filter_not]
    have h1 : (n.factorization.prod fun q k ↦ q ^ k).factorization = n.factorization :=
      Nat.factorization_prod_pow_eq_self fun q hq ↦
        Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hq)
    have hne : n.factorization.prod (fun q k ↦ q ^ k) ≠ 0 := by
      rw [Finsupp.prod, Nat.support_factorization]
      exact Finset.prod_ne_zero_iff.2 fun q hq ↦
        pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero
    simpa [Finsupp.prod, Nat.support_factorization] using
      Nat.factorization_inj hne hn_pos.ne' h1
  have hcopAB : A.Coprime B := by
    refine Nat.Coprime.prod_left fun q hq ↦ Nat.Coprime.prod_right fun r hr ↦ ?_
    have hq_mem := Finset.mem_filter.1 hq
    have hr_mem := Finset.mem_filter.1 hr
    have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_mem.1
    have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr_mem.1
    have hne : q ≠ r := fun h ↦ hr_mem.2 (h ▸ hq_mem.2)
    exact ((hq_p.coprime_iff_not_dvd.2 fun h ↦ hne ((hr_p.dvd_iff_eq hq_p.ne_one).1 h).symm).pow_left
      _).pow_right _
  have hdA : d ∣ A := by
    have hA_ne : A ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hAB; exact hn_pos.ne' hAB.symm
    rw [← Nat.factorization_le_iff_dvd hd_pos.ne' hA_ne]
    intro q
    by_cases hqd : q ∣ d
    · by_cases hqp : q.Prime
      · have hqn : q ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨hqp, hqd.trans hdn, hn_pos.ne'⟩
        have hq_mem : q ∈ n.primeFactors.filter (· ∣ d) := Finset.mem_filter.2 ⟨hqn, hqd⟩
        have hpow_dvd : q ^ n.factorization q ∣ A := Finset.dvd_prod_of_mem _ hq_mem
        have h1 : d.factorization q ≤ n.factorization q :=
          (Nat.factorization_le_iff_dvd hd_pos.ne' hn_pos.ne').2 hdn q
        have h2 : n.factorization q ≤ A.factorization q := by
          have := (Nat.factorization_le_iff_dvd (pow_ne_zero _ hqp.ne_zero) hA_ne).2 hpow_dvd q
          simpa [Nat.factorization_pow, hqp.factorization_self] using this
        exact h1.trans h2
      · simp [Nat.factorization_eq_zero_of_not_prime d hqp]
    · simp [Nat.factorization_eq_zero_of_not_dvd hqd]
  let crt := Nat.chineseRemainder hcopAB u 1
  refine ⟨crt.val, crt.property.1.of_dvd hdA, ?_⟩
  rw [← hAB]
  refine Nat.Coprime.mul_right ?_ ?_
  · refine Nat.Coprime.prod_right fun q hq ↦ ?_
    have hq_mem := Finset.mem_filter.1 hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq_mem.1
    have hq_fac_ne : n.factorization q ≠ 0 := Finsupp.mem_support_iff.1
      (by rw [Nat.support_factorization]; exact hq_mem.1)
    have hqA : q ∣ A := (dvd_pow_self q hq_fac_ne).trans (Finset.dvd_prod_of_mem _ hq)
    have h_modq : crt.val ≡ u [MOD q] := crt.property.1.of_dvd hqA
    have huq : ¬ q ∣ u := fun h ↦ hqp.not_dvd_one (hu.gcd_eq_one ▸ Nat.dvd_gcd h hq_mem.2)
    have hvq : ¬ q ∣ crt.val := fun h ↦ huq ((Nat.ModEq.dvd_iff h_modq dvd_rfl).1 h)
    exact (hqp.coprime_iff_not_dvd.2 hvq).symm.pow_right _
  · refine Nat.Coprime.prod_right fun q hq ↦ ?_
    have hq_mem := Finset.mem_filter.1 hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq_mem.1
    have hq_fac_ne : n.factorization q ≠ 0 := Finsupp.mem_support_iff.1
      (by rw [Nat.support_factorization]; exact hq_mem.1)
    have hqB : q ∣ B := (dvd_pow_self q hq_fac_ne).trans (Finset.dvd_prod_of_mem _ hq)
    have h_modq : crt.val ≡ 1 [MOD q] := crt.property.2.of_dvd hqB
    have hvq : ¬ q ∣ crt.val := fun h ↦ hqp.not_dvd_one ((Nat.ModEq.dvd_iff h_modq dvd_rfl).1 h)
    exact (hqp.coprime_iff_not_dvd.2 hvq).symm.pow_right _

private theorem exists_compatible_char_of_card (K : Type) [Field K] [Fintype K]
    [Algebra (ZMod p) K] {d : ℕ} (hd : 0 < d) (hcard : Fintype.card K = p ^ d)
    (τP : (ZMod p)ˣ →* ℂ_[p]ˣ) (hinjP : Function.Injective τP) :
    ∃ τ : Kˣ →* ℂ_[p]ˣ, Function.Injective τ ∧
      ∀ r : (ZMod p)ˣ, τ (Units.map (algebraMap (ZMod p) K : ZMod p →* K) r) = τP r := by
  have hp1 : 1 < p := hp.out.one_lt
  have hordK : Fintype.card Kˣ = p ^ d - 1 := by rw [Fintype.card_units, hcard]
  have hordP : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
  have h_posK : 0 < p ^ d - 1 := Nat.sub_pos_of_lt (one_lt_pow₀ hp1 hd.ne')
  have h_posP : 0 < p - 1 := by omega
  have hdvd : p - 1 ∣ p ^ d - 1 := by simpa using Nat.sub_dvd_pow_sub_pow p 1 d
  let q : ℕ := (p ^ d - 1) / (p - 1)
  have hq_mul : (p - 1) * q = p ^ d - 1 := Nat.mul_div_cancel' hdvd
  have hq_pos : 0 < q := Nat.pos_of_ne_zero fun hq0 ↦ by rw [hq0, mul_zero] at hq_mul; omega
  obtain ⟨gK, hgK⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord_gK : orderOf gK = p ^ d - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hgK, Nat.card_eq_fintype_card, hordK]
  let fMap : (ZMod p)ˣ →* Kˣ := Units.map (algebraMap (ZMod p) K : ZMod p →* K)
  have hfMap_inj : Function.Injective fMap := fun x y h ↦
    Units.ext ((algebraMap (ZMod p) K).injective (congrArg Units.val h))
  have h_sub_range : ∀ x : Kˣ, x ^ (p - 1) = 1 → x ∈ Set.range fMap := by
    intro x hx
    let S : Finset Kˣ := Finset.univ.filter fun y : Kˣ ↦ y ^ (p - 1) = 1
    let R : Finset Kˣ := Finset.univ.image fMap
    have hR_sub : R ⊆ S := by
      intro y hy
      obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hy
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rw [← map_pow, ZMod.units_pow_card_sub_one_eq_one, map_one]
    have hR_card : R.card = p - 1 := by
      rw [Finset.card_image_of_injective _ hfMap_inj, Finset.card_univ, hordP]
    have hS_card : S.card ≤ p - 1 := by
      let P_poly : Polynomial K := Polynomial.X ^ (p - 1) - 1
      have hP_ne : P_poly ≠ 0 := by
        simpa [P_poly] using Polynomial.X_pow_sub_C_ne_zero (R := K) h_posP (1 : K)
      have h_roots : (S.image Units.val).val ⊆ P_poly.roots := by
        intro a ha
        have ha' : a ∈ S.image Units.val := ha
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 ha'
        rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot]
        have hy' : y ^ (p - 1) = 1 := (Finset.mem_filter.1 hy).2
        simp [P_poly, ← Units.val_pow_eq_pow_val, hy']
      calc S.card = (S.image Units.val).card :=
            (Finset.card_image_of_injective _ Units.val_injective).symm
        _ ≤ P_poly.roots.card :=
            Multiset.card_le_card ((Multiset.le_iff_subset (S.image Units.val).nodup).2 h_roots)
        _ ≤ P_poly.natDegree := Polynomial.card_roots' P_poly
        _ ≤ p - 1 := by
            refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
            · exact Polynomial.natDegree_X_pow_le (p - 1)
            · simp
    have hRS : R = S := Finset.eq_of_subset_of_card_le hR_sub (by omega)
    have hxR : x ∈ R := hRS ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩
    obtain ⟨r, -, hr⟩ := Finset.mem_image.1 hxR
    exact ⟨r, hr⟩
  have hgKq_pow : (gK ^ q) ^ (p - 1) = 1 := by
    rw [← pow_mul, mul_comm q, hq_mul, ← hord_gK, pow_orderOf_eq_one]
  obtain ⟨r₀, hr₀⟩ := h_sub_range (gK ^ q) hgKq_pow
  have hord_gKq : orderOf (gK ^ q) = p - 1 := by
    rw [orderOf_pow' gK hq_pos.ne', hord_gK, ← hq_mul, Nat.gcd_mul_left_left,
      Nat.mul_div_cancel _ hq_pos]
  have hord_r₀ : orderOf r₀ = p - 1 := by
    rw [← orderOf_injective fMap hfMap_inj r₀, hr₀, hord_gKq]
  have hr₀_gen : ∀ r : (ZMod p)ˣ, r ∈ Subgroup.zpowers r₀ := by
    intro r
    have hcard_zp : Nat.card (Subgroup.zpowers r₀) = Nat.card (ZMod p)ˣ := by
      rw [Nat.card_zpowers, hord_r₀, Nat.card_eq_fintype_card, hordP]
    have htop : Subgroup.zpowers r₀ = ⊤ := Subgroup.eq_top_of_card_eq _ hcard_zp
    rw [htop]
    trivial
  have : NeZero (p ^ d - 1) := ⟨h_posK.ne'⟩
  obtain ⟨η₀, hη₀⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (PadicAlgCl p) (p ^ d - 1)
  have hη_prim : IsPrimitiveRoot (algebraMap (PadicAlgCl p) ℂ_[p] η₀) (p ^ d - 1) :=
    hη₀.map_of_injective (algebraMap (PadicAlgCl p) ℂ_[p]).injective
  let η : ℂ_[p]ˣ := Units.mk0 (algebraMap (PadicAlgCl p) ℂ_[p] η₀) (hη_prim.ne_zero h_posK.ne')
  have hord_η : orderOf η = p ^ d - 1 := by
    rw [← orderOf_units, Units.val_mk0]
    exact hη_prim.eq_orderOf.symm
  have hord_ηq : orderOf (η ^ q) = p - 1 := by
    rw [orderOf_pow' η hq_pos.ne', hord_η, ← hq_mul, Nat.gcd_mul_left_left,
      Nat.mul_div_cancel _ hq_pos]
  have hord_τr₀ : orderOf (τP r₀) = p - 1 := by
    rw [orderOf_injective τP hinjP r₀, hord_r₀]
  have h_mem_ηq : τP r₀ ∈ Subgroup.zpowers (η ^ q) := by
    let S : Finset ℂ_[p] := (Finset.range (p - 1)).image fun k ↦ ((η ^ q) ^ k : ℂ_[p]ˣ).val
    have hS_card : S.card = p - 1 := by
      rw [Finset.card_image_of_injOn]
      · exact Finset.card_range _
      · intro a ha b hb hab
        have h_eq : (η ^ q) ^ a = (η ^ q) ^ b := Units.ext hab
        have hmod : a ≡ b [MOD orderOf (η ^ q)] := pow_eq_pow_iff_modEq.1 h_eq
        rw [hord_ηq] at hmod
        rw [Nat.ModEq, Nat.mod_eq_of_lt (Finset.mem_range.1 ha),
          Nat.mod_eq_of_lt (Finset.mem_range.1 hb)] at hmod
        exact hmod
    let P_poly : Polynomial ℂ_[p] := Polynomial.X ^ (p - 1) - 1
    have hP_ne : P_poly ≠ 0 := by
      simpa [P_poly] using Polynomial.X_pow_sub_C_ne_zero (R := ℂ_[p]) h_posP (1 : ℂ_[p])
    have hS_sub : S.val ⊆ P_poly.roots := by
      intro a ha
      have ha' : a ∈ S := ha
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 ha'
      rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot]
      simp only [P_poly, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one, ← Units.val_pow_eq_pow_val]
      rw [← pow_mul, mul_comm k (p - 1), pow_mul, ← hord_ηq, pow_orderOf_eq_one, one_pow,
        Units.val_one, sub_self]
    have h_card_le : P_poly.roots.card ≤ p - 1 :=
      (Polynomial.card_roots' P_poly).trans
        ((Polynomial.natDegree_sub_le _ _).trans (max_le (Polynomial.natDegree_X_pow_le _) (by simp)))
    have h_eq_roots : S.val = P_poly.roots :=
      Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset S.nodup).2 hS_sub) (by
        rw [Finset.card_def] at hS_card; omega)
    have hτ_root : (τP r₀ : ℂ_[p]) ∈ P_poly.roots := by
      rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot]
      simp only [P_poly, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one, ← Units.val_pow_eq_pow_val, ← hord_τr₀, pow_orderOf_eq_one,
        Units.val_one, sub_self]
    have hτ_S : (τP r₀ : ℂ_[p]) ∈ S := by rw [← Finset.mem_val, h_eq_roots]; exact hτ_root
    obtain ⟨k, -, hk⟩ := Finset.mem_image.1 hτ_S
    exact ⟨k, Units.ext (by simpa using hk)⟩
  obtain ⟨u_z, hu_z⟩ := h_mem_ηq
  let u : ℕ := (u_z % ((p - 1 : ℕ) : ℤ)).toNat
  have hu_pow : (η ^ q) ^ u = τP r₀ := by
    have h_mod_nn : 0 ≤ u_z % ((p - 1 : ℕ) : ℤ) := Int.emod_nonneg _ (Nat.cast_ne_zero.2 h_posP.ne')
    have h_eq_z : (η ^ q) ^ (u : ℤ) = τP r₀ := by
      rw [show (u : ℤ) = u_z % ((p - 1 : ℕ) : ℤ) from Int.toNat_of_nonneg h_mod_nn, ← hord_ηq,
        zpow_mod_orderOf]
      exact hu_z
    rwa [zpow_natCast] at h_eq_z
  have hu_cop : u.Coprime (p - 1) := by
    by_cases hp2 : p = 2
    · subst hp2; simp
    · have hu_ne' : u ≠ 0 := by
        intro hu0
        rw [hu0, pow_zero] at hu_pow
        have h1 := hord_τr₀
        rw [← hu_pow, orderOf_one] at h1
        have := hp.out.two_le
        omega
      have h_ord := congrArg orderOf hu_pow
      rw [hord_τr₀, orderOf_pow' (η ^ q) hu_ne', hord_ηq] at h_ord
      have h_gcd : (p - 1).gcd u = 1 := by
        have h_dvd_g : (p - 1).gcd u ∣ p - 1 := Nat.gcd_dvd_left _ _
        have h_mul := Nat.div_mul_cancel h_dvd_g
        rw [h_ord] at h_mul
        nlinarith
      exact (Nat.gcd_comm u (p - 1)).trans h_gcd
  obtain ⟨v, hv_mod, hv_cop⟩ := exists_coprime_modEq h_posK h_posP hdvd hu_cop
  let ζ : ℂ_[p]ˣ := η ^ v
  have hord_ζ : orderOf ζ = p ^ d - 1 := by
    by_cases hv0 : v = 0
    · rw [hv0, Nat.coprime_zero_left] at hv_cop
      dsimp [ζ]
      rw [hv0, pow_zero, orderOf_one, hv_cop]
    · rw [orderOf_pow' η hv0, hord_η, hv_cop.symm.gcd_eq_one, Nat.div_one]
  have hζq : ζ ^ q = τP r₀ := by
    calc ζ ^ q = (η ^ q) ^ v := by dsimp [ζ]; rw [← pow_mul, mul_comm v q, pow_mul]
      _ = (η ^ q) ^ u := by
        rw [← pow_mod_orderOf, hord_ηq, hv_mod, ← hord_ηq, pow_mod_orderOf]
      _ = τP r₀ := hu_pow
  have h_exists_k : ∀ x : Kˣ, ∃ k : ℕ, gK ^ k = x := fun x ↦ by
    obtain ⟨z, hz⟩ := hgK x
    refine ⟨(z % ((p ^ d - 1 : ℕ) : ℤ)).toNat, ?_⟩
    have h_nn : 0 ≤ z % ((p ^ d - 1 : ℕ) : ℤ) := Int.emod_nonneg _ (Nat.cast_ne_zero.2 h_posK.ne')
    have h1 : gK ^ ((z % ((p ^ d - 1 : ℕ) : ℤ)).toNat : ℤ) = x := by
      rw [Int.toNat_of_nonneg h_nn, ← hord_gK, zpow_mod_orderOf]
      exact hz
    rwa [zpow_natCast] at h1
  choose expOf hexpOf using h_exists_k
  have h_well : ∀ a b : ℕ, gK ^ a = gK ^ b → ζ ^ a = ζ ^ b := fun a b hab ↦ by
    have hmod : a ≡ b [MOD p ^ d - 1] := by simpa [hord_gK] using pow_eq_pow_iff_modEq.1 hab
    exact pow_eq_pow_iff_modEq.2 (by simpa [hord_ζ] using hmod)
  let τ : Kˣ →* ℂ_[p]ˣ :=
    { toFun := fun x ↦ ζ ^ expOf x
      map_one' := h_well (expOf 1) 0 (by rw [hexpOf 1, pow_zero])
      map_mul' := fun x y ↦ by
        rw [← pow_add]
        exact h_well (expOf (x * y)) (expOf x + expOf y) (by rw [hexpOf, pow_add, hexpOf, hexpOf]) }
  have hτ_pow : ∀ k : ℕ, τ (gK ^ k) = ζ ^ k := fun k ↦ h_well (expOf (gK ^ k)) k (hexpOf (gK ^ k))
  refine ⟨τ, ?_, ?_⟩
  · intro x y hxy
    have hmod : expOf x ≡ expOf y [MOD p ^ d - 1] := by
      simpa [hord_ζ] using pow_eq_pow_iff_modEq.1 hxy
    have hpow : gK ^ expOf x = gK ^ expOf y := pow_eq_pow_iff_modEq.2 (by simpa [hord_gK] using hmod)
    rw [← hexpOf x, ← hexpOf y, hpow]
  · intro r
    obtain ⟨z, rfl⟩ := hr₀_gen r
    rw [map_zpow, map_zpow, map_zpow, hr₀, hτ_pow q, hζq]

omit [Fintype ι] [Fintype κ] in
/-- **Unconditional existence of compatible injective Teichmüller characters into `ℂ_[p]ˣ`** for
any finite residue fields `kI` (`card = p^(2 m i)`) and `kS` (`card = p^(h j)`). -/
theorem exists_compatible_teichmullerChars {h : κ → ℕ}
    (hm : ∀ i, 0 < m i) (hh : ∀ j, 0 < h j)
    (hcardI : ∀ i, Fintype.card (kI i) = p ^ (2 * m i))
    (hcardS : ∀ j, Fintype.card (kS j) = p ^ h j) :
    ∃ (τI : ∀ i, (kI i)ˣ →* ℂ_[p]ˣ) (τS : ∀ j, (kS j)ˣ →* ℂ_[p]ˣ) (τP : (ZMod p)ˣ →* ℂ_[p]ˣ),
      (∀ i, Function.Injective (τI i)) ∧ (∀ j, Function.Injective (τS j)) ∧
      Function.Injective τP ∧
      (∀ i (r : (ZMod p)ˣ),
        τI i (Units.map (algebraMap (ZMod p) (kI i) : ZMod p →* kI i) r) = τP r) ∧
      (∀ j (r : (ZMod p)ˣ),
        τS j (Units.map (algebraMap (ZMod p) (kS j) : ZMod p →* kS j) r) = τP r) := by
  have h_posP : 0 < p - 1 := by have := hp.out.one_lt; omega
  have hordP : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
  obtain ⟨gP, hgP⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord_gP : orderOf gP = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hgP, Nat.card_eq_fintype_card, hordP]
  have : NeZero (p - 1) := ⟨h_posP.ne'⟩
  obtain ⟨ζ₀, hζ₀⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (PadicAlgCl p) (p - 1)
  have hζ_prim : IsPrimitiveRoot (algebraMap (PadicAlgCl p) ℂ_[p] ζ₀) (p - 1) :=
    hζ₀.map_of_injective (algebraMap (PadicAlgCl p) ℂ_[p]).injective
  let ζP : ℂ_[p]ˣ := Units.mk0 (algebraMap (PadicAlgCl p) ℂ_[p] ζ₀) (hζ_prim.ne_zero h_posP.ne')
  have hord_ζP : orderOf ζP = p - 1 := by
    rw [← orderOf_units, Units.val_mk0]; exact hζ_prim.eq_orderOf.symm
  have h_exP : ∀ r : (ZMod p)ˣ, ∃ k : ℕ, gP ^ k = r := fun r ↦ by
    obtain ⟨z, hz⟩ := hgP r
    refine ⟨(z % ((p - 1 : ℕ) : ℤ)).toNat, ?_⟩
    have h_nn : 0 ≤ z % ((p - 1 : ℕ) : ℤ) := Int.emod_nonneg _ (Nat.cast_ne_zero.2 h_posP.ne')
    have h1 : gP ^ ((z % ((p - 1 : ℕ) : ℤ)).toNat : ℤ) = r := by
      rw [Int.toNat_of_nonneg h_nn, ← hord_gP, zpow_mod_orderOf]
      exact hz
    rwa [zpow_natCast] at h1
  choose expP hexpP using h_exP
  have h_wellP : ∀ a b : ℕ, gP ^ a = gP ^ b → ζP ^ a = ζP ^ b := fun a b hab ↦
    pow_eq_pow_iff_modEq.2 (by simpa [hord_ζP, hord_gP] using pow_eq_pow_iff_modEq.1 hab)
  let τP : (ZMod p)ˣ →* ℂ_[p]ˣ :=
    { toFun := fun r ↦ ζP ^ expP r
      map_one' := h_wellP (expP 1) 0 (by rw [hexpP 1, pow_zero])
      map_mul' := fun x y ↦ by
        rw [← pow_add]
        exact h_wellP (expP (x * y)) (expP x + expP y) (by rw [hexpP, pow_add, hexpP, hexpP]) }
  have hinjP : Function.Injective τP := fun x y hxy ↦ by
    have hmod : expP x ≡ expP y [MOD p - 1] := by
      simpa [hord_ζP] using pow_eq_pow_iff_modEq.1 hxy
    rw [← hexpP x, ← hexpP y]
    exact pow_eq_pow_iff_modEq.2 (by simpa [hord_gP] using hmod)
  have hI : ∀ i, ∃ τ : (kI i)ˣ →* ℂ_[p]ˣ, Function.Injective τ ∧
      ∀ r : (ZMod p)ˣ, τ (Units.map (algebraMap (ZMod p) (kI i) : ZMod p →* kI i) r) = τP r :=
    fun i ↦ exists_compatible_char_of_card p (kI i) (by have := hm i; omega) (hcardI i) τP hinjP
  have hS : ∀ j, ∃ τ : (kS j)ˣ →* ℂ_[p]ˣ, Function.Injective τ ∧
      ∀ r : (ZMod p)ˣ, τ (Units.map (algebraMap (ZMod p) (kS j) : ZMod p →* kS j) r) = τP r :=
    fun j ↦ exists_compatible_char_of_card p (kS j) (hh j) (hcardS j) τP hinjP
  choose τI hinjI hcompI using hI
  choose τS hinjS hcompS using hS
  exact ⟨τI, τS, τP, hinjI, hinjS, hinjP, hcompI, hcompS⟩

end SimilitudeTorusConstruction

/-! ## 4. Minimal Geometric-Only Torus Discharge of `ERH.PatternCountContract` -/

/-- **Minimal geometric-only native inputs on a CM Frobenius torus word (`physical-sharpness-inputs.md`
§§2–4, `erh-11` E-11147):**
contains ONLY the residue fields `(kI, kS)`, a uniformizer root `ϖ` (`p - 1 ∣ N`, `‖ϖ‖^N = p⁻¹`),
unit scale factors `cc`, and the **three irreducible geometric inputs** (`Nl`, `U = D^p + p • H₀`,
`hFsim`) quantified over the canonical similitude torus `ERH.similitudeTorus p kI kS W.m` and
compatible Teichmüller characters constructed unconditionally by
`ERH.exists_compatible_teichmullerChars`.

**Every algebraic/combinatorial/torus ingredient** (`τI, τS, τP, hinj*, hcomp*, Γ, π, hπ, hcard,
hquad, hradius, ht_norm, Y, recY, HasPatternForm, h_rate`) is constructed automatically. -/
structure GeometricTorusInputs (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p)
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (W : TorusCMWord ι κ) (u : MvPowerSeries (W.toNativeCMWord.Mark × Unit) ℂ_[p]) where
  kI : ι → Type
  [instFieldI : ∀ i, Field (kI i)]
  [instFintypeI : ∀ i, Fintype (kI i)]
  [instAlgI : ∀ i, Algebra (ZMod p) (kI i)]
  hcardI : ∀ i, Fintype.card (kI i) = p ^ (2 * W.m i)
  kS : κ → Type
  [instFieldS : ∀ j, Field (kS j)]
  [instFintypeS : ∀ j, Fintype (kS j)]
  [instAlgS : ∀ j, Algebra (ZMod p) (kS j)]
  hcardS : ∀ j, Fintype.card (kS j) = p ^ W.h j
  ϖ : valRingCp p
  N : ℕ
  hN : (p - 1) ∣ N
  hϖ_norm : ‖(ϖ : ℂ_[p])‖ ^ N = (p : ℝ)⁻¹
  a : W.toNativeCMWord.Mark → ℕ
  ha : ∀ r, (a r : ℚ) = N * markRadius p W.m W.h W.b W.bZ W.b' W.bZ' (W.markEquiv r)
  cc : W.toNativeCMWord.Mark → valRingCp p
  hcc_unit : ∀ r, ‖(cc r : ℂ_[p])‖ = 1
  Fc : MvPowerSeries W.toNativeCMWord.Mark ℂ_[p]
  hFc1 : constantCoeff Fc = 1
  Nl : W.toNativeCMWord.Mark → MvPowerSeries W.toNativeCMWord.Mark (valRingCp p)
  N' : W.toNativeCMWord.Mark → MvPowerSeries W.toNativeCMWord.Mark (valRingCp p)
  hN' : ∀ j (e : W.toNativeCMWord.Mark →₀ ℕ), e.degree < 2 → coeff e (N' j) = 0
  hNN' : ∀ j, Nl j = -X (W.toNativeCMWord.predMark j) ^ p ^ W.toNativeCMWord.predExp j +
    (p : valRingCp p) • N' j
  hNeq : ∀ (τI : ∀ i, (kI i)ˣ →* ℂ_[p]ˣ) (τS : ∀ j, (kS j)ˣ →* ℂ_[p]ˣ)
    (τP : (ZMod p)ˣ →* ℂ_[p]ˣ),
    (∀ i (r : (ZMod p)ˣ), τI i (Units.map (algebraMap (ZMod p) (kI i) : ZMod p →* kI i) r) = τP r) →
    (∀ j (r : (ZMod p)ˣ), τS j (Units.map (algebraMap (ZMod p) (kS j) : ZMod p →* kS j) r) = τP r) →
    ∀ (γ : similitudeTorus p kI kS W.m) j,
      let wI : ι → ℕ → similitudeTorus p kI kS W.m →* ℂ_[p]ˣ := fun i t ↦
        { toFun := fun g ↦ τI i (g.1.1 i) ^ p ^ t
          map_one' := by simp
          map_mul' := fun g₁ g₂ ↦ by simp [mul_pow] }
      let wS : κ → ℕ → similitudeTorus p kI kS W.m →* ℂ_[p]ˣ := fun j t ↦
        { toFun := fun g ↦ τS j (g.1.2.1 j).1 ^ p ^ t
          map_one' := by simp
          map_mul' := fun g₁ g₂ ↦ by simp [mul_pow] }
      let wS' : κ → ℕ → similitudeTorus p kI kS W.m →* ℂ_[p]ˣ := fun j t ↦
        { toFun := fun g ↦ τS j (g.1.2.1 j).2 ^ p ^ t
          map_one' := by simp
          map_mul' := fun g₁ g₂ ↦ by simp [mul_pow] }
      rescale (fun i : W.toNativeCMWord.Mark ↦
          (markData W.bZ' wI wS wS' (W.markEquiv i) γ : ℂ_[p])) (seriesToCp (Nl j)) =
        (markData W.bZ' wI wS wS' (W.markEquiv j) γ : ℂ_[p]) • seriesToCp (Nl j)
  hu_eq : ∀ Yc : W.toNativeCMWord.Mark → MvPowerSeries W.toNativeCMWord.Mark ℂ_[p],
    (∀ j, constantCoeff (Yc j) = 0) →
    (∀ j (d : W.toNativeCMWord.Mark →₀ ℕ), d.degree ≤ 1 →
      coeff d (Yc j) = coeff d (X j : MvPowerSeries W.toNativeCMWord.Mark ℂ_[p])) →
    (∀ j, rescale (fun _ ↦ (p : ℂ_[p])) (Yc j) =
      (p : ℂ_[p]) • (Yc j + (seriesToCp (Nl j)).subst Yc)) →
    u.rescale (fun x : W.toNativeCMWord.Mark × Unit ↦ ((cc x.1 * ϖ ^ a x.1 : valRingCp p) : ℂ_[p])) =
      rename (Equiv.prodPUnit W.toNativeCMWord.Mark).symm (Fc.subst Yc)
  U : (MvPowerSeries W.toNativeCMWord.Mark (valRingCp p))ˣ
  D : MvPowerSeries W.toNativeCMWord.Mark (valRingCp p)
  H₀ : MvPowerSeries W.toNativeCMWord.Mark (valRingCp p)
  hu : constantCoeff (U : MvPowerSeries W.toNativeCMWord.Mark (valRingCp p)) = 1
  hpow : (U : MvPowerSeries W.toNativeCMWord.Mark (valRingCp p)) = D ^ p + (p : valRingCp p) • H₀
  hFmul : (rescale (fun _ ↦ (p : ℂ_[p])) Fc).subst (fun j ↦ seriesToCp (X j + Nl j)) =
    Fc ^ p ^ 2 *
      rescale (fun i : W.toNativeCMWord.Mark ↦ ((cc i * ϖ ^ a i : valRingCp p) : ℂ_[p]))
        (seriesToCp (U : MvPowerSeries W.toNativeCMWord.Mark (valRingCp p)))
  hFsim : ∀ (τI : ∀ i, (kI i)ˣ →* ℂ_[p]ˣ) (τS : ∀ j, (kS j)ˣ →* ℂ_[p]ˣ)
    (τP : (ZMod p)ˣ →* ℂ_[p]ˣ),
    (∀ i (r : (ZMod p)ˣ), τI i (Units.map (algebraMap (ZMod p) (kI i) : ZMod p →* kI i) r) = τP r) →
    (∀ j (r : (ZMod p)ˣ), τS j (Units.map (algebraMap (ZMod p) (kS j) : ZMod p →* kS j) r) = τP r) →
    ∀ (γ : similitudeTorus p kI kS W.m),
      let wI : ι → ℕ → similitudeTorus p kI kS W.m →* ℂ_[p]ˣ := fun i t ↦
        { toFun := fun g ↦ τI i (g.1.1 i) ^ p ^ t
          map_one' := by simp
          map_mul' := fun g₁ g₂ ↦ by simp [mul_pow] }
      let wS : κ → ℕ → similitudeTorus p kI kS W.m →* ℂ_[p]ˣ := fun j t ↦
        { toFun := fun g ↦ τS j (g.1.2.1 j).1 ^ p ^ t
          map_one' := by simp
          map_mul' := fun g₁ g₂ ↦ by simp [mul_pow] }
      let wS' : κ → ℕ → similitudeTorus p kI kS W.m →* ℂ_[p]ˣ := fun j t ↦
        { toFun := fun g ↦ τS j (g.1.2.1 j).2 ^ p ^ t
          map_one' := by simp
          map_mul' := fun g₁ g₂ ↦ by simp [mul_pow] }
      ∃ V : MvPowerSeries W.toNativeCMWord.Mark (valRingCp p), constantCoeff V = 1 ∧
        rescale (fun i : W.toNativeCMWord.Mark ↦
            (markData W.bZ' wI wS wS' (W.markEquiv i) γ : ℂ_[p])) (mvLogOf Fc) =
          (τP γ.1.2.2 : ℂ_[p]) • mvLogOf Fc + mvLogOf (seriesToCp V)

attribute [instance] GeometricTorusInputs.instFieldI GeometricTorusInputs.instFintypeI
  GeometricTorusInputs.instAlgI GeometricTorusInputs.instFieldS GeometricTorusInputs.instFintypeS
  GeometricTorusInputs.instAlgS

private theorem GeometricTorusInputs.exists_toNativeTorusFormalParamInputs {p : ℕ} [Fact p.Prime]
    {hp3 : 3 ≤ p} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {W : TorusCMWord ι κ} {u : MvPowerSeries (W.toNativeCMWord.Mark × Unit) ℂ_[p]}
    (G : GeometricTorusInputs p hp3 W u) :
    ∃ T : NativeTorusFormalParamInputs p hp3 W u,
      (fun τ : W.toNativeCMWord.Mark ↦ ((T.cc τ * T.ϖ ^ T.a τ : valRingCp p) : ℂ_[p])) =
        fun τ : W.toNativeCMWord.Mark ↦ ((G.cc τ * G.ϖ ^ G.a τ : valRingCp p) : ℂ_[p]) := by
  obtain ⟨τI, τS, τP, hspec⟩ :=
    exists_compatible_teichmullerChars p G.kI G.kS W.m W.hm W.hh G.hcardI G.hcardS
  exact ⟨
  { kI := G.kI
    instFieldI := G.instFieldI
    instFintypeI := G.instFintypeI
    instAlgI := G.instAlgI
    hcardI := G.hcardI
    kS := G.kS
    instFieldS := G.instFieldS
    instFintypeS := G.instFintypeS
    instAlgS := G.instAlgS
    hcardS := G.hcardS
    τI := τI
    τS := τS
    τP := τP
    hinjI := hspec.1
    hinjS := hspec.2.1
    hinjP := hspec.2.2.1
    hcompI := hspec.2.2.2.1
    hcompS := hspec.2.2.2.2
    Γ := similitudeTorus p G.kI G.kS W.m
    π := (similitudeTorus p G.kI G.kS W.m).subtype
    hπ := fun γ hγ ↦ ⟨⟨γ, hγ⟩, rfl⟩
    hcard := card_similitudeTorus_coprime p G.kI G.kS W.m W.hm W.hh G.hcardI G.hcardS
    ϖ := G.ϖ
    N := G.N
    hN := G.hN
    hϖ_norm := G.hϖ_norm
    a := G.a
    ha := G.ha
    cc := G.cc
    hcc_unit := G.hcc_unit
    Fc := G.Fc
    hFc1 := G.hFc1
    Nl := G.Nl
    N' := G.N'
    hN' := G.hN'
    hNN' := G.hNN'
    hNeq := G.hNeq τI τS τP hspec.2.2.2.1 hspec.2.2.2.2
    hu_eq := G.hu_eq
    U := G.U
    D := G.D
    H₀ := G.H₀
    hu := G.hu
    hpow := G.hpow
    hFmul := G.hFmul
    hFsim := G.hFsim τI τS τP hspec.2.2.2.1 hspec.2.2.2.2 }, rfl⟩

/-- Constructs `ERH.NativeTorusFormalParamInputs` from `ERH.GeometricTorusInputs` by supplying
`ERH.similitudeTorus` and `ERH.exists_compatible_teichmullerChars` unconditionally. -/
noncomputable def GeometricTorusInputs.toNativeTorusFormalParamInputs {p : ℕ} [Fact p.Prime]
    {hp3 : 3 ≤ p} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {W : TorusCMWord ι κ} {u : MvPowerSeries (W.toNativeCMWord.Mark × Unit) ℂ_[p]}
    (G : GeometricTorusInputs p hp3 W u) :
    NativeTorusFormalParamInputs p hp3 W u :=
  G.exists_toNativeTorusFormalParamInputs.choose

/-- **Minimal geometric-only discharge of `ERH.PatternCountContract`:** constructs the similitude
torus, compatible Teichmüller characters, exponential chart, and critical-monomial first-radius
bounds automatically from `ERH.GeometricTorusInputs` + `ERH.TranslatedCommonFrame`. -/
theorem patternCountContract_of_geometricTorusInputs {p : ℕ} [Fact p.Prime] {hp3 : 3 ≤ p}
    {ι κ n' n : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [Fintype n'] [Fintype n] {W : TorusCMWord ι κ}
    {u : MvPowerSeries (W.toNativeCMWord.Mark × Unit) ℂ_[p]}
    {ℱ : Set (MvPowerSeries (W.toNativeCMWord.Mark × n' × n) ℂ_[p])}
    (G : GeometricTorusInputs p hp3 W u)
    (C : TranslatedCommonFrame p u
      (fun τ : W.toNativeCMWord.Mark ↦ ((G.cc τ * G.ϖ ^ G.a τ : valRingCp p) : ℂ_[p])) ℱ) :
    ERH.PatternCountContract W.toNativeCMWord.exitTimes W.toNativeCMWord.partner 1 ℱ := by
  have ht := G.exists_toNativeTorusFormalParamInputs.choose_spec
  exact patternCountContract_of_torusFormalParameters G.toNativeTorusFormalParamInputs (ht.symm ▸ C)

/-! ## 5. Unified CM-Field Pattern-Count Interface (`ERH.CMFieldPatternInputs`) -/

section UnifiedCMFieldInputs

/-- Residue field at a self-conjugate place `i : CMInertPlace E p`, carrying its canonical
`ZMod p`-algebra structure. -/
def CMResFieldInert (E : Type) [Field E] [CMType E] (p : ℕ) (i : CMInertPlace E p) : Type :=
  ResField i.1

/-- Residue field at the chosen representative `splitPairRep j` of a conjugate split pair
`j : CMSplitPair E p`, carrying its canonical `ZMod p`-algebra structure. -/
def CMResFieldSplit (E : Type) [Field E] [CMType E] (p : ℕ) (j : CMSplitPair E p) : Type :=
  ResField (splitPairRep j)

noncomputable instance instFieldCMResFieldInert {E : Type} [Field E] [CMType E] {p : ℕ}
    (i : CMInertPlace E p) : Field (CMResFieldInert E p i) :=
  inferInstanceAs (Field (ResField i.1))

noncomputable instance instFieldCMResFieldSplit {E : Type} [Field E] [CMType E] {p : ℕ}
    (j : CMSplitPair E p) : Field (CMResFieldSplit E p j) :=
  inferInstanceAs (Field (ResField (splitPairRep j)))

noncomputable instance instFintypeCMResFieldInert {E : Type} [Field E] [CMType E] {p : ℕ}
    (i : CMInertPlace E p) : Fintype (CMResFieldInert E p i) :=
  Fintype.ofFinite (ResField i.1)

noncomputable instance instFintypeCMResFieldSplit {E : Type} [Field E] [CMType E] {p : ℕ}
    (j : CMSplitPair E p) : Fintype (CMResFieldSplit E p j) :=
  Fintype.ofFinite (ResField (splitPairRep j))

noncomputable instance instCharPCMResFieldInert {E : Type} [Field E] [CMType E] {p : ℕ}
    [Fact p.Prime] (i : CMInertPlace E p) : CharP (CMResFieldInert E p i) p :=
  resField_charP E p i.2.1

noncomputable instance instCharPCMResFieldSplit {E : Type} [Field E] [CMType E] {p : ℕ}
    [Fact p.Prime] (j : CMSplitPair E p) : CharP (CMResFieldSplit E p j) p :=
  resField_charP E p (splitPairRep_mem j)

noncomputable instance instAlgCMResFieldInert {E : Type} [Field E] [CMType E] {p : ℕ}
    [Fact p.Prime] (i : CMInertPlace E p) : Algebra (ZMod p) (CMResFieldInert E p i) :=
  ZMod.algebra (CMResFieldInert E p i) p

noncomputable instance instAlgCMResFieldSplit {E : Type} [Field E] [CMType E] {p : ℕ}
    [Fact p.Prime] (j : CMSplitPair E p) : Algebra (ZMod p) (CMResFieldSplit E p j) :=
  ZMod.algebra (CMResFieldSplit E p j) p

variable (E : Type) [Field E] [CMType E] (p : ℕ) [hp : Fact p.Prime] [PadicPlace p]
  (h_unram : ∀ w : FinPlace E, (p : 𝓞 E) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1)

/-- Canonical Teichmüller character `(CMResFieldInert E p i)ˣ →* ℂ_[p]ˣ` induced by the base
embedding `inertBaseEmb E p h_unram i`. -/
noncomputable def teichmullerInert (i : CMInertPlace E p) :
    (CMResFieldInert E p i)ˣ →* ℂ_[p]ˣ :=
  (teichmullerOfEmb (inertBaseEmb E p h_unram i)).comp
    (Units.map (resFieldEquivOfEq (placeOfEmb_inertBaseEmb E p h_unram i).symm).toMonoidHom)

/-- Canonical Teichmüller character `(CMResFieldSplit E p j)ˣ →* ℂ_[p]ˣ` induced by the base
embedding `splitBaseEmb E p h_unram j`. -/
noncomputable def teichmullerSplit (j : CMSplitPair E p) :
    (CMResFieldSplit E p j)ˣ →* ℂ_[p]ˣ :=
  (teichmullerOfEmb (splitBaseEmb E p h_unram j)).comp
    (Units.map (resFieldEquivOfEq (placeOfEmb_splitBaseEmb E p h_unram j).symm).toMonoidHom)

lemma teichmullerInert_injective (i : CMInertPlace E p) :
    Function.Injective (teichmullerInert E p h_unram i) := by
  refine (teichmullerOfEmb_injective _).comp fun u v huv ↦ Units.ext ?_
  exact (resFieldEquivOfEq (placeOfEmb_inertBaseEmb E p h_unram i).symm).injective
    (congrArg Units.val huv)

lemma teichmullerSplit_injective (j : CMSplitPair E p) :
    Function.Injective (teichmullerSplit E p h_unram j) := by
  refine (teichmullerOfEmb_injective _).comp fun u v huv ↦ Units.ext ?_
  exact (resFieldEquivOfEq (placeOfEmb_splitBaseEmb E p h_unram j).symm).injective
    (congrArg Units.val huv)

lemma teichmullerInert_algebraMap_zmod (i : CMInertPlace E p) (r : (ZMod p)ˣ) :
    teichmullerInert E p h_unram i
        (Units.map (algebraMap (ZMod p) (CMResFieldInert E p i) : ZMod p →* _) r) =
      teichmullerZMod p r := by
  let σ := inertBaseEmb E p h_unram i
  have hw : placeOfEmb (ιₚ.comp σ) = i.1 := placeOfEmb_inertBaseEmb E p h_unram i
  let _ : CharP (ResField (placeOfEmb (ιₚ.comp σ))) p :=
    resField_charP E p (natCast_mem_placeOfEmb (ιₚ.comp σ))
  let _ : Algebra (ZMod p) (ResField (placeOfEmb (ιₚ.comp σ))) :=
    ZMod.algebra (ResField (placeOfEmb (ιₚ.comp σ))) p
  have hmap : Units.map (resFieldEquivOfEq hw.symm).toMonoidHom
      (Units.map (algebraMap (ZMod p) (CMResFieldInert E p i) :
        ZMod p →* CMResFieldInert E p i) r) =
      Units.map (algebraMap (ZMod p) (ResField (placeOfEmb (ιₚ.comp σ))) :
        ZMod p →* ResField (placeOfEmb (ιₚ.comp σ))) r := by
    apply Units.ext
    change resFieldEquivOfEq hw.symm (algebraMap (ZMod p) (CMResFieldInert E p i) (r : ZMod p)) =
      algebraMap (ZMod p) (ResField (placeOfEmb (ιₚ.comp σ))) (r : ZMod p)
    obtain ⟨n, hn⟩ := ZMod.intCast_surjective (r : ZMod p)
    rw [← hn, map_intCast, map_intCast]
    exact map_intCast (resFieldEquivOfEq hw.symm) n
  change teichmullerOfEmb σ (Units.map (resFieldEquivOfEq hw.symm).toMonoidHom
    (Units.map (algebraMap (ZMod p) (CMResFieldInert E p i) :
      ZMod p →* CMResFieldInert E p i) r)) = _
  rw [hmap]
  exact teichmullerOfEmb_algebraMap_zmod σ r

lemma teichmullerSplit_algebraMap_zmod (j : CMSplitPair E p) (r : (ZMod p)ˣ) :
    teichmullerSplit E p h_unram j
        (Units.map (algebraMap (ZMod p) (CMResFieldSplit E p j) : ZMod p →* _) r) =
      teichmullerZMod p r := by
  let σ := splitBaseEmb E p h_unram j
  have hw : placeOfEmb (ιₚ.comp σ) = splitPairRep j := placeOfEmb_splitBaseEmb E p h_unram j
  let _ : CharP (ResField (placeOfEmb (ιₚ.comp σ))) p :=
    resField_charP E p (natCast_mem_placeOfEmb (ιₚ.comp σ))
  let _ : Algebra (ZMod p) (ResField (placeOfEmb (ιₚ.comp σ))) :=
    ZMod.algebra (ResField (placeOfEmb (ιₚ.comp σ))) p
  have hmap : Units.map (resFieldEquivOfEq hw.symm).toMonoidHom
      (Units.map (algebraMap (ZMod p) (CMResFieldSplit E p j) :
        ZMod p →* CMResFieldSplit E p j) r) =
      Units.map (algebraMap (ZMod p) (ResField (placeOfEmb (ιₚ.comp σ))) :
        ZMod p →* ResField (placeOfEmb (ιₚ.comp σ))) r := by
    apply Units.ext
    change resFieldEquivOfEq hw.symm (algebraMap (ZMod p) (CMResFieldSplit E p j) (r : ZMod p)) =
      algebraMap (ZMod p) (ResField (placeOfEmb (ιₚ.comp σ))) (r : ZMod p)
    obtain ⟨n, hn⟩ := ZMod.intCast_surjective (r : ZMod p)
    rw [← hn, map_intCast, map_intCast]
    exact map_intCast (resFieldEquivOfEq hw.symm) n
  change teichmullerOfEmb σ (Units.map (resFieldEquivOfEq hw.symm).toMonoidHom
    (Units.map (algebraMap (ZMod p) (CMResFieldSplit E p j) :
      ZMod p →* CMResFieldSplit E p j) r)) = _
  rw [hmap]
  exact teichmullerOfEmb_algebraMap_zmod σ r

/-- **The canonical finite similitude torus on any CM field `E` at an unramified prime `p`:**
`similitudeTorus` on the actual residue fields `ResField w` above `p`. -/
abbrev cmSimilitudeTorus :
    Subgroup ((∀ i : CMInertPlace E p, (CMResFieldInert E p i)ˣ) ×
      (∀ j : CMSplitPair E p, (CMResFieldSplit E p j)ˣ × (CMResFieldSplit E p j)ˣ) ×
      (ZMod p)ˣ) :=
  similitudeTorus p (CMResFieldInert E p) (CMResFieldSplit E p) (cmFieldTorusWord E p h_unram).m

/-- **Canonical diagonal Teichmüller weight on `InfinitePlace E`** induced by `cmSimilitudeTorus`
and the canonical embedding Teichmüller characters `teichmullerInert`, `teichmullerSplit`. -/
noncomputable def cmTorusWeight (τ : InfinitePlace E) :
    cmSimilitudeTorus E p h_unram →* ℂ_[p]ˣ :=
  let W := cmFieldTorusWord E p h_unram
  let wI : CMInertPlace E p → ℕ → cmSimilitudeTorus E p h_unram →* ℂ_[p]ˣ := fun i t ↦
    { toFun := fun g ↦ teichmullerInert E p h_unram i (g.1.1 i) ^ p ^ t
      map_one' := by simp
      map_mul' := fun g₁ g₂ ↦ by simp [mul_pow] }
  let wS : CMSplitPair E p → ℕ → cmSimilitudeTorus E p h_unram →* ℂ_[p]ˣ := fun j t ↦
    { toFun := fun g ↦ teichmullerSplit E p h_unram j (g.1.2.1 j).1 ^ p ^ t
      map_one' := by simp
      map_mul' := fun g₁ g₂ ↦ by simp [mul_pow] }
  let wS' : CMSplitPair E p → ℕ → cmSimilitudeTorus E p h_unram →* ℂ_[p]ˣ := fun j t ↦
    { toFun := fun g ↦ teichmullerSplit E p h_unram j (g.1.2.1 j).2 ^ p ^ t
      map_one' := by simp
      map_mul' := fun g₁ g₂ ↦ by simp [mul_pow] }
  markData W.bZ' wI wS wS' (W.markEquiv ((cmFieldTorus_markEquiv E p h_unram).symm τ))

/-- **Canonical similitude norm character** `cmSimilitudeTorus E p h_unram →* ℂ_[p]ˣ`, sending
`γ ↦ teichmullerZMod p γ.1.2.2`. -/
noncomputable def cmTorusNorm : cmSimilitudeTorus E p h_unram →* ℂ_[p]ˣ where
  toFun g := teichmullerZMod p g.1.2.2
  map_one' := by simp
  map_mul' g₁ g₂ := by simp

/-- **The unified minimal geometric interface on any CM field `E` at an unramified odd prime
`p ≥ 3` (`physical-sharpness-inputs.md` §§2–4, `erh-11` E-11147):**
indexed directly by `NumberField.InfinitePlace E`, with ALL algebraic/combinatorial/torus/root
ingredients (`cmFieldTorusWord`, `ResField w`, `cmSimilitudeTorus`, `teichmullerInert`,
`teichmullerSplit`, `teichmullerZMod`, `radiusDenom`, `varpi`, `radiusExp`, `scaleUnit`)
constructed canonically and unconditionally.

Contains ONLY:
1. the Cartier scale `t : InfinitePlace E → valRingCp p` of exact norm `p ^ (-radius τ)`;
2. the formal-parameter theta frame `Fc` and `[p]`-multiplication `Nl = -X_{predMark}^(p^predExp) + p • N'`,
   equivariant for the canonical Teichmüller weights `cmTorusWeight`;
3. the `[p]`-multiplication quotient `U = D ^ p + p • H₀`;
4. the logarithmic similitude law `hFsim` for the canonical `cmTorusWeight` and `cmTorusNorm`. -/
structure CMFieldPatternInputs (hp3 : 3 ≤ p)
    (u : MvPowerSeries (InfinitePlace E × Unit) ℂ_[p]) where
  t : InfinitePlace E → valRingCp p
  ht_norm : ∀ τ : InfinitePlace E,
    ‖(t τ : ℂ_[p])‖ = (p : ℝ) ^ (-(cmFieldWord E p).radius p ((cmFieldWord_markEquiv E p).symm τ))
  Fc : MvPowerSeries (InfinitePlace E) ℂ_[p]
  hFc1 : constantCoeff Fc = 1
  Nl : InfinitePlace E → MvPowerSeries (InfinitePlace E) (valRingCp p)
  hNl : ∀ τ : InfinitePlace E, ∃ N' : MvPowerSeries (InfinitePlace E) (valRingCp p),
    (∀ e : InfinitePlace E →₀ ℕ, e.degree < 2 → coeff e N' = 0) ∧
    Nl τ =
      -X (cmFieldWord_markEquiv E p ((cmFieldWord E p).predMark ((cmFieldWord_markEquiv E p).symm τ))) ^
          p ^ (cmFieldWord E p).predExp ((cmFieldWord_markEquiv E p).symm τ) +
        (p : valRingCp p) • N'
  hNeq : ∀ (γ : cmSimilitudeTorus E p h_unram) (τ : InfinitePlace E),
    rescale (fun σ : InfinitePlace E ↦ (cmTorusWeight E p h_unram σ γ : ℂ_[p]))
        (seriesToCp (Nl τ)) =
      (cmTorusWeight E p h_unram τ γ : ℂ_[p]) • seriesToCp (Nl τ)
  hu_eq : ∀ Yc : InfinitePlace E → MvPowerSeries (InfinitePlace E) ℂ_[p],
    (∀ τ, constantCoeff (Yc τ) = 0) →
    (∀ τ (d : InfinitePlace E →₀ ℕ), d.degree ≤ 1 →
      coeff d (Yc τ) = coeff d (X τ : MvPowerSeries (InfinitePlace E) ℂ_[p])) →
    (∀ τ, rescale (fun _ ↦ (p : ℂ_[p])) (Yc τ) =
      (p : ℂ_[p]) • (Yc τ + (seriesToCp (Nl τ)).subst Yc)) →
    u.rescale (fun x : InfinitePlace E × Unit ↦ (t x.1 : ℂ_[p])) =
      rename (Equiv.prodPUnit (InfinitePlace E)).symm (Fc.subst Yc)
  hFmul : ∃ D H₀ : MvPowerSeries (InfinitePlace E) (valRingCp p),
    (rescale (fun _ ↦ (p : ℂ_[p])) Fc).subst (fun τ ↦ seriesToCp (X τ + Nl τ)) =
      Fc ^ p ^ 2 * rescale (fun τ : InfinitePlace E ↦ (t τ : ℂ_[p]))
        (seriesToCp (D ^ p + (p : valRingCp p) • H₀))
  hFsim : ∀ γ : cmSimilitudeTorus E p h_unram,
    ∃ V : MvPowerSeries (InfinitePlace E) (valRingCp p), constantCoeff V = 1 ∧
      rescale (fun τ : InfinitePlace E ↦ (cmTorusWeight E p h_unram τ γ : ℂ_[p])) (mvLogOf Fc) =
        (cmTorusNorm E p h_unram γ : ℂ_[p]) • mvLogOf Fc + mvLogOf (seriesToCp V)

private lemma coeff_rename_equiv {α β A : Type*} [CommRing A] (e : α ≃ β)
    (F : MvPowerSeries α A) (d : β →₀ ℕ) :
    coeff d (rename e F) = coeff (d.comapDomain e e.injective.injOn) F := by
  have h_emb : Finsupp.embDomain e.toEmbedding (d.comapDomain e e.injective.injOn) = d := by
    ext x
    rw [Finsupp.embDomain_apply, dite_eq_left ⟨e.symm x, e.apply_symm_apply x⟩,
      Finsupp.comapDomain_apply]
    congr 1
    exact Classical.choose_spec (⟨e.symm x, e.apply_symm_apply x⟩ : ∃ y, e y = x)
  conv_lhs => rw [← h_emb]
  exact coeff_embDomain_rename e.toEmbedding F _

private lemma comapDomain_equiv_eq_embDomain_symm {α β : Type*} (e : α ≃ β) (d : β →₀ ℕ) :
    d.comapDomain e e.injective.injOn = Finsupp.embDomain e.symm.toEmbedding d := by
  ext x
  rw [Finsupp.embDomain_apply, dite_eq_left ⟨e x, e.symm_apply_apply x⟩, Finsupp.comapDomain_apply]
  congr 1
  exact (e.symm.injective
    ((Classical.choose_spec (⟨e x, e.symm_apply_apply x⟩ : ∃ y, e.symm y = x)).trans
      (e.symm_apply_apply x).symm)).symm

private lemma rename_seriesToCp {α β : Type} {p : ℕ} [Fact p.Prime] (e : α ≃ β)
    (F : MvPowerSeries α (valRingCp p)) :
    rename e (seriesToCp F) = seriesToCp (rename e F) := by
  ext d
  change coeff d (rename e (seriesToCp F)) = ((coeff d (rename e F) : valRingCp p) : ℂ_[p])
  rw [coeff_rename_equiv, coeff_rename_equiv]
  rfl

/-- Renaming the variables transports a diagonal scale by the inverse equivalence. -/
lemma rename_rescale {α β A : Type*} [CommRing A] (e : α ≃ β) (a : α → A)
    (F : MvPowerSeries α A) :
    rename e (rescale a F) = rescale (fun y ↦ a (e.symm y)) (rename e F) := by
  ext d
  rw [coeff_rename_equiv, coeff_rescale, coeff_rescale, coeff_rename_equiv,
    comapDomain_equiv_eq_embDomain_symm, Finsupp.prod_embDomain]
  rfl

private lemma embDomain_equiv_symm {α β : Type*} (e : α ≃ β) (d : β →₀ ℕ) :
    Finsupp.embDomain e.toEmbedding (Finsupp.embDomain e.symm.toEmbedding d) = d := by
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [Finsupp.embDomain_add, Finsupp.embDomain_add, ha, hb]
  | single x k => rw [Finsupp.embDomain_single, Finsupp.embDomain_single]; simp

private lemma degree_embDomain {α β : Type*} (e : α ↪ β) (d : α →₀ ℕ) :
    (Finsupp.embDomain e d).degree = d.degree := by
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [Finsupp.embDomain_add, map_add, map_add, ha, hb]
  | single x k => rw [Finsupp.embDomain_single, Finsupp.degree_single, Finsupp.degree_single]

private lemma rename_eq_subst_X {α β A : Type*} [CommRing A] [Finite α] [Finite β] (e : α ≃ β)
    (H : MvPowerSeries α A) :
    rename e H = H.subst (fun i ↦ (X (e i) : MvPowerSeries β A)) := by
  have hX : HasSubst (fun i : α ↦ (X (e i) : MvPowerSeries β A)) :=
    hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_X _
  ext d
  rw [coeff_rename_equiv, coeff_subst hX, comapDomain_equiv_eq_embDomain_symm]
  have hprod (a : α →₀ ℕ) :
      a.prod (fun x k ↦ (X (e x) : MvPowerSeries β A) ^ k) =
        monomial (Finsupp.embDomain e.toEmbedding a) 1 := by
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb =>
      rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _), ha, hb,
        monomial_mul_monomial, one_mul, Finsupp.embDomain_add]
    | single x k =>
      rw [Finsupp.prod_single_index (h := fun x k ↦ (X (e x) : MvPowerSeries β A) ^ k)
          (pow_zero _), X_pow_eq, Finsupp.embDomain_single]
      rfl
  have h_emb : Finsupp.embDomain e.toEmbedding (Finsupp.embDomain e.symm.toEmbedding d) = d :=
    embDomain_equiv_symm e d
  rw [finsum_eq_single _ (Finsupp.embDomain e.symm.toEmbedding d)]
  · rw [hprod, h_emb, coeff_monomial, ite_eq_left rfl, smul_eq_mul, mul_one]
  · intro a ha
    rw [hprod, coeff_monomial, ite_eq_right, smul_zero]
    intro heq
    apply ha
    apply Finsupp.embDomain_injective e.toEmbedding
    exact heq.symm.trans h_emb.symm

private lemma rename_subst_equiv {α β A : Type*} [CommRing A] [Finite α] [Finite β] (e : α ≃ β)
    (F : MvPowerSeries α A) (G : α → MvPowerSeries α A) (hG : ∀ i, constantCoeff (G i) = 0) :
    rename e (F.subst G) = (rename e F).subst (fun j ↦ rename e (G (e.symm j))) := by
  have hGe : HasSubst (fun j : β ↦ rename e (G (e.symm j))) :=
    hasSubst_of_constantCoeff_zero fun j ↦ by rw [constantCoeff_rename, hG]
  have hX : HasSubst (fun i : α ↦ (X (e i) : MvPowerSeries β A)) :=
    hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_X _
  have h_lhs : rename e (F.subst G) = F.subst (fun i ↦ rename e (G i)) := by
    rw [rename_eq_subst_X e (F.subst G),
      subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hG) hX]
    congr 1
    funext i
    exact (rename_eq_subst_X e (G i)).symm
  have h_rhs : (rename e F).subst (fun j ↦ rename e (G (e.symm j))) =
      F.subst (fun i ↦ rename e (G i)) := by
    rw [rename_eq_subst_X e F, subst_comp_subst_apply hX hGe]
    congr 1
    funext i
    rw [subst_X hGe, e.symm_apply_apply]
  exact h_lhs.trans h_rhs.symm

private lemma rename_mvLogOf {α β : Type} [Finite α] [Finite β] {p : ℕ} [Fact p.Prime] (e : α ≃ β)
    (F : MvPowerSeries α ℂ_[p]) (hF : constantCoeff F = 1) :
    rename e (mvLogOf F) = mvLogOf (rename e F) := by
  have h1 : PowerSeries.HasSubst (F - 1) := .of_constantCoeff_zero (by simp [hF])
  have hX : HasSubst (fun i : α ↦ (X (e i) : MvPowerSeries β ℂ_[p])) :=
    hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_X _
  rw [mvLogOf, mvLogOf, rename_eq_subst_X e, PowerSeries.subst,
    subst_comp_subst_apply h1.const hX]
  change (PowerSeries.log ℂ_[p]).subst ((F - 1).subst fun i ↦ X (e i)) = _
  rw [← rename_eq_subst_X e, map_sub, map_one]

private theorem CMFieldPatternInputs.exists_toNativeTorus {hp3 : 3 ≤ p}
    {u : MvPowerSeries (InfinitePlace E × Unit) ℂ_[p]}
    (G : CMFieldPatternInputs E p h_unram hp3 u) :
    ∃ T : NativeTorusFormalParamInputs p hp3 (cmFieldTorusWord E p h_unram)
      (rename ((cmFieldTorus_markEquiv E p h_unram).symm.prodCongr (Equiv.refl Unit)) u),
      (fun r : (cmFieldTorusWord E p h_unram).toNativeCMWord.Mark ↦
        ((T.cc r * T.ϖ ^ T.a r : valRingCp p) : ℂ_[p])) =
      fun r : (cmFieldTorusWord E p h_unram).toNativeCMWord.Mark ↦
        (G.t (cmFieldTorus_markEquiv E p h_unram r) : ℂ_[p]) := by
  let W := cmFieldTorusWord E p h_unram
  let eMark := cmFieldTorus_markEquiv E p h_unram
  let tW : W.toNativeCMWord.Mark → valRingCp p := fun r ↦ G.t (eMark r)
  have htW : ∀ r : W.toNativeCMWord.Mark,
      ‖(tW r : ℂ_[p])‖ = (p : ℝ) ^ (-W.toNativeCMWord.radius p r) := fun r ↦ by
    have h1 := G.ht_norm (eMark r)
    have h2 := cmFieldTorus_radius_eq E p h_unram (eMark r)
    rw [eMark.symm_apply_apply] at h2
    exact h1.trans (by rw [h2])
  let ccW : W.toNativeCMWord.Mark → valRingCp p := W.scaleUnit tW htW
  have hcc_mul (r : W.toNativeCMWord.Mark) :
      ((ccW r * W.varpi p ^ W.radiusExp p r : valRingCp p) : ℂ_[p]) = (G.t (eMark r) : ℂ_[p]) :=
    congrArg Subtype.val (W.scaleUnit_mul_varpi_pow tW htW r)
  have hren_inv (F : MvPowerSeries (InfinitePlace E) ℂ_[p]) :
      rename eMark (rename eMark.symm F) = F := by
    ext d
    rw [coeff_rename_equiv, coeff_rename_equiv, comapDomain_equiv_eq_embDomain_symm,
      comapDomain_equiv_eq_embDomain_symm, Equiv.symm_symm, embDomain_equiv_symm]
  have hren_symm_inv (F : MvPowerSeries W.toNativeCMWord.Mark ℂ_[p]) :
      rename eMark.symm (rename eMark F) = F := by
    ext d
    rw [coeff_rename_equiv, coeff_rename_equiv, comapDomain_equiv_eq_embDomain_symm,
      comapDomain_equiv_eq_embDomain_symm, Equiv.symm_symm]
    exact congrArg (fun a ↦ coeff a F) (embDomain_equiv_symm eMark.symm d)
  have hren_X (τ : InfinitePlace E) :
      rename eMark.symm (X τ : MvPowerSeries (InfinitePlace E) (valRingCp p)) =
        X (eMark.symm τ) := by
    ext d
    rw [coeff_rename_equiv, comapDomain_equiv_eq_embDomain_symm, Equiv.symm_symm, coeff_X, coeff_X]
    have hiff : Finsupp.embDomain eMark.toEmbedding d = Finsupp.single τ 1 ↔
        d = Finsupp.single (eMark.symm τ) 1 := by
      constructor
      · intro h
        apply Finsupp.embDomain_injective eMark.toEmbedding
        rw [h, Finsupp.embDomain_single]
        simp
      · rintro rfl
        rw [Finsupp.embDomain_single]
        simp
    by_cases hd : d = Finsupp.single (eMark.symm τ) 1
    · rw [ite_eq_left (hiff.2 hd), ite_eq_left hd]
    · rw [ite_eq_right (mt hiff.1 hd), ite_eq_right hd]
  let wI : CMInertPlace E p → ℕ → cmSimilitudeTorus E p h_unram →* ℂ_[p]ˣ := fun i t ↦
    { toFun := fun g ↦ teichmullerInert E p h_unram i (g.1.1 i) ^ p ^ t
      map_one' := by simp
      map_mul' := fun g₁ g₂ ↦ by simp [mul_pow] }
  let wS : CMSplitPair E p → ℕ → cmSimilitudeTorus E p h_unram →* ℂ_[p]ˣ := fun j t ↦
    { toFun := fun g ↦ teichmullerSplit E p h_unram j (g.1.2.1 j).1 ^ p ^ t
      map_one' := by simp
      map_mul' := fun g₁ g₂ ↦ by simp [mul_pow] }
  let wS' : CMSplitPair E p → ℕ → cmSimilitudeTorus E p h_unram →* ℂ_[p]ˣ := fun j t ↦
    { toFun := fun g ↦ teichmullerSplit E p h_unram j (g.1.2.1 j).2 ^ p ^ t
      map_one' := by simp
      map_mul' := fun g₁ g₂ ↦ by simp [mul_pow] }
  have hweight_eq (γ : cmSimilitudeTorus E p h_unram) (r : W.toNativeCMWord.Mark) :
      cmTorusWeight E p h_unram (eMark r) γ = markData W.bZ' wI wS wS' (W.markEquiv r) γ := by
    dsimp only [cmTorusWeight]
    rw [eMark.symm_apply_apply]
  have hcardI : ∀ i : CMInertPlace E p, Fintype.card (CMResFieldInert E p i) = p ^ (2 * W.m i) :=
    fun i ↦ @card_resField_inert E _ _ p _ _ h_unram i (instFintypeCMResFieldInert i)
  have hcardS : ∀ j : CMSplitPair E p, Fintype.card (CMResFieldSplit E p j) = p ^ W.h j :=
    fun j ↦ @card_resField_split E _ _ p _ _ h_unram j (instFintypeCMResFieldSplit j)
  have h0_XN : ∀ τ : InfinitePlace E, constantCoeff (seriesToCp (X τ + G.Nl τ)) = 0 := fun τ ↦ by
    obtain ⟨N', hN', hNl_eq⟩ := G.hNl τ
    have hN0 : constantCoeff N' = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply]
      exact hN' 0 (by simp)
    change (valRingCp p).subtype (constantCoeff (X τ + G.Nl τ)) = 0
    rw [hNl_eq]
    simp [hN0, hp.out.ne_zero]
  obtain ⟨D_G, H₀_G, hFmul_G⟩ := G.hFmul
  have hU1_G : constantCoeff (D_G ^ p + (p : valRingCp p) • H₀_G) = 1 := by
    have hc := congrArg MvPowerSeries.constantCoeff hFmul_G
    have h_res_cc (a : InfinitePlace E → ℂ_[p]) (F : MvPowerSeries (InfinitePlace E) ℂ_[p]) :
        constantCoeff (rescale a F) = constantCoeff F := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, Finsupp.prod_zero_index, one_mul,
        coeff_zero_eq_constantCoeff_apply]
    have h_lhs : constantCoeff ((rescale (fun _ ↦ (p : ℂ_[p])) G.Fc).subst
        (fun τ ↦ seriesToCp (X τ + G.Nl τ))) = 1 :=
      constantCoeff_subst_of_one (by rw [h_res_cc, G.hFc1]) h0_XN
    have h_rhs : constantCoeff (G.Fc ^ p ^ 2 * rescale (fun τ : InfinitePlace E ↦ (G.t τ : ℂ_[p]))
        (seriesToCp (D_G ^ p + (p : valRingCp p) • H₀_G))) =
        ((constantCoeff (D_G ^ p + (p : valRingCp p) • H₀_G) : valRingCp p) : ℂ_[p]) := by
      rw [map_mul, map_pow, G.hFc1, one_pow, one_mul, h_res_cc]
      rfl
    rw [h_lhs, h_rhs] at hc
    exact Subtype.ext hc.symm
  have hNeq_T (γ : cmSimilitudeTorus E p h_unram) (j : W.toNativeCMWord.Mark) :
      rescale (fun i ↦ (markData W.bZ' wI wS wS' (W.markEquiv i) γ : ℂ_[p]))
          (seriesToCp (rename eMark.symm (G.Nl (eMark j)))) =
        (markData W.bZ' wI wS wS' (W.markEquiv j) γ : ℂ_[p]) •
          seriesToCp (rename eMark.symm (G.Nl (eMark j))) := by
    rw [← rename_seriesToCp]
    have h1 := G.hNeq γ (eMark j)
    have hres :
        rescale (fun i : W.toNativeCMWord.Mark ↦ (markData W.bZ' wI wS wS' (W.markEquiv i) γ : ℂ_[p]))
          (rename eMark.symm (seriesToCp (G.Nl (eMark j)))) =
        rename eMark.symm (rescale (fun σ ↦ (cmTorusWeight E p h_unram σ γ : ℂ_[p]))
          (seriesToCp (G.Nl (eMark j)))) := by
      rw [rename_rescale]
      congr 2
      funext i
      exact congrArg Units.val (hweight_eq γ i).symm
    rw [hres, h1, map_smul, ← hweight_eq γ j]
  have hu_eq_T (Yc : W.toNativeCMWord.Mark → MvPowerSeries W.toNativeCMWord.Mark ℂ_[p])
      (hYc0 : ∀ j, constantCoeff (Yc j) = 0)
      (hYc1 : ∀ j (d : W.toNativeCMWord.Mark →₀ ℕ), d.degree ≤ 1 → coeff d (Yc j) = coeff d (X j))
      (hYc_rec : ∀ j, rescale (fun _ ↦ (p : ℂ_[p])) (Yc j) =
        (p : ℂ_[p]) • (Yc j + (seriesToCp (rename eMark.symm (G.Nl (eMark j)))).subst Yc)) :
      (rename (eMark.symm.prodCongr (Equiv.refl Unit)) u).rescale
          (fun x : W.toNativeCMWord.Mark × Unit ↦
            ((ccW x.1 * W.varpi p ^ W.radiusExp p x.1 : valRingCp p) : ℂ_[p])) =
        rename (Equiv.prodPUnit W.toNativeCMWord.Mark).symm ((rename eMark.symm G.Fc).subst Yc) := by
    let YcE : InfinitePlace E → MvPowerSeries (InfinitePlace E) ℂ_[p] :=
      fun τ ↦ rename eMark (Yc (eMark.symm τ))
    have hYcE0 : ∀ τ, constantCoeff (YcE τ) = 0 := fun τ ↦ by
      rw [constantCoeff_rename, hYc0]
    have hYcE1 : ∀ τ (d : InfinitePlace E →₀ ℕ), d.degree ≤ 1 →
        coeff d (YcE τ) = coeff d (X τ : MvPowerSeries (InfinitePlace E) ℂ_[p]) := fun τ d hd ↦ by
      rw [coeff_rename_equiv, comapDomain_equiv_eq_embDomain_symm]
      rw [hYc1 (eMark.symm τ) _ ((degree_embDomain eMark.symm.toEmbedding d).trans_le hd),
        coeff_X, coeff_X]
      have hiff : Finsupp.embDomain eMark.symm.toEmbedding d = Finsupp.single (eMark.symm τ) 1 ↔
          d = Finsupp.single τ 1 := by
        constructor
        · intro h
          apply Finsupp.embDomain_injective eMark.symm.toEmbedding
          rw [h, Finsupp.embDomain_single]
          rfl
        · rintro rfl
          rw [Finsupp.embDomain_single]
          rfl
      by_cases hdeq : d = Finsupp.single τ 1
      · rw [ite_eq_left (hiff.2 hdeq), ite_eq_left hdeq]
      · rw [ite_eq_right (mt hiff.1 hdeq), ite_eq_right hdeq]
    have hYcE_rec : ∀ τ, rescale (fun _ ↦ (p : ℂ_[p])) (YcE τ) =
        (p : ℂ_[p]) • (YcE τ + (seriesToCp (G.Nl τ)).subst YcE) := fun τ ↦ by
      have hr := congrArg (rename eMark) (hYc_rec (eMark.symm τ))
      rw [rename_rescale, map_smul, map_add] at hr
      have hsub : rename eMark ((seriesToCp (rename eMark.symm (G.Nl (eMark (eMark.symm τ))))).subst Yc) =
          (seriesToCp (G.Nl τ)).subst YcE := by
        rw [eMark.apply_symm_apply, ← rename_seriesToCp, rename_subst_equiv eMark _ Yc hYc0,
          hren_inv]
      rw [hsub] at hr
      exact hr
    have hu_E := G.hu_eq YcE hYcE0 hYcE1 hYcE_rec
    have h_lhs :
        (rename (eMark.symm.prodCongr (Equiv.refl Unit)) u).rescale
            (fun x : W.toNativeCMWord.Mark × Unit ↦
              ((ccW x.1 * W.varpi p ^ W.radiusExp p x.1 : valRingCp p) : ℂ_[p])) =
          rename (eMark.symm.prodCongr (Equiv.refl Unit))
            (u.rescale (fun x : InfinitePlace E × Unit ↦ (G.t x.1 : ℂ_[p]))) := by
      rw [rename_rescale]
      congr 2
      funext x
      exact hcc_mul x.1
    rw [h_lhs, hu_E]
    have hsub : (rename eMark.symm G.Fc).subst Yc = rename eMark.symm (G.Fc.subst YcE) := by
      rw [rename_subst_equiv eMark.symm G.Fc YcE hYcE0]
      congr 1
      funext r
      change Yc r = rename eMark.symm (rename eMark (Yc (eMark.symm (eMark r))))
      rw [eMark.symm_apply_apply, hren_symm_inv]
    rw [hsub]
    ext d
    rw [coeff_rename_equiv, coeff_rename_equiv, coeff_rename_equiv, coeff_rename_equiv,
      comapDomain_equiv_eq_embDomain_symm, comapDomain_equiv_eq_embDomain_symm,
      comapDomain_equiv_eq_embDomain_symm, comapDomain_equiv_eq_embDomain_symm]
    refine congrArg (fun a ↦ coeff a (G.Fc.subst YcE)) ?_
    induction d using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb =>
      simp only [Finsupp.embDomain_add, ha, hb]
    | single x k =>
      simp only [Finsupp.embDomain_single]
      rfl
  have hFmul_T :
      (rescale (fun _ ↦ (p : ℂ_[p])) (rename eMark.symm G.Fc)).subst
          (fun j ↦ seriesToCp (X j + rename eMark.symm (G.Nl (eMark j)))) =
        (rename eMark.symm G.Fc) ^ p ^ 2 *
          rescale (fun i : W.toNativeCMWord.Mark ↦
              ((ccW i * W.varpi p ^ W.radiusExp p i : valRingCp p) : ℂ_[p]))
            (seriesToCp (rename eMark.symm (D_G ^ p + (p : valRingCp p) • H₀_G))) := by
    have hm := congrArg (rename eMark.symm) hFmul_G
    have hL : rename eMark.symm ((rescale (fun _ ↦ (p : ℂ_[p])) G.Fc).subst
        (fun τ ↦ seriesToCp (X τ + G.Nl τ))) =
        (rescale (fun _ ↦ (p : ℂ_[p])) (rename eMark.symm G.Fc)).subst
          (fun j ↦ seriesToCp (X j + rename eMark.symm (G.Nl (eMark j)))) := by
      rw [rename_subst_equiv eMark.symm _ _ h0_XN, rename_rescale]
      congr 1
      funext j
      rw [rename_seriesToCp, map_add, hren_X, Equiv.symm_symm, eMark.symm_apply_apply]
    have hR : rename eMark.symm (G.Fc ^ p ^ 2 *
        rescale (fun τ : InfinitePlace E ↦ (G.t τ : ℂ_[p]))
          (seriesToCp (D_G ^ p + (p : valRingCp p) • H₀_G))) =
        (rename eMark.symm G.Fc) ^ p ^ 2 *
          rescale (fun i : W.toNativeCMWord.Mark ↦
              ((ccW i * W.varpi p ^ W.radiusExp p i : valRingCp p) : ℂ_[p]))
            (seriesToCp (rename eMark.symm (D_G ^ p + (p : valRingCp p) • H₀_G))) := by
      rw [map_mul, map_pow, rename_rescale, rename_seriesToCp]
      congr 3
      funext i
      exact (hcc_mul i).symm
    exact hL.symm.trans (hm.trans hR)
  have hFsim_T (γ : cmSimilitudeTorus E p h_unram) :
      ∃ V : MvPowerSeries W.toNativeCMWord.Mark (valRingCp p), constantCoeff V = 1 ∧
        rescale (fun i ↦ (markData W.bZ' wI wS wS' (W.markEquiv i) γ : ℂ_[p]))
            (mvLogOf (rename eMark.symm G.Fc)) =
          (cmTorusNorm E p h_unram γ : ℂ_[p]) • mvLogOf (rename eMark.symm G.Fc) +
            mvLogOf (seriesToCp V) := by
    obtain ⟨V, hV1, hVeq⟩ := G.hFsim γ
    refine ⟨rename eMark.symm V, by rw [constantCoeff_rename, hV1], ?_⟩
    have hVcp : constantCoeff (seriesToCp V) = 1 := by
      change (valRingCp p).subtype (constantCoeff V) = 1
      rw [hV1, map_one]
    have h1 := congrArg (rename eMark.symm) hVeq
    rw [rename_rescale, map_add, map_smul, rename_mvLogOf _ _ G.hFc1,
      rename_mvLogOf _ _ hVcp, rename_seriesToCp] at h1
    have hfn :
        rescale (fun i : W.toNativeCMWord.Mark ↦ (markData W.bZ' wI wS wS' (W.markEquiv i) γ : ℂ_[p]))
          (mvLogOf (rename eMark.symm G.Fc)) =
        rescale (fun i : W.toNativeCMWord.Mark ↦
          (cmTorusWeight E p h_unram (eMark i) γ : ℂ_[p])) (mvLogOf (rename eMark.symm G.Fc)) := by
      congr 2
      funext i
      exact congrArg Units.val (hweight_eq γ i).symm
    rw [hfn]
    exact h1
  refine ⟨
    { kI := CMResFieldInert E p
      instFieldI := fun i ↦ instFieldCMResFieldInert i
      instFintypeI := fun i ↦ instFintypeCMResFieldInert i
      instAlgI := fun i ↦ instAlgCMResFieldInert i
      hcardI := hcardI
      kS := CMResFieldSplit E p
      instFieldS := fun j ↦ instFieldCMResFieldSplit j
      instFintypeS := fun j ↦ instFintypeCMResFieldSplit j
      instAlgS := fun j ↦ instAlgCMResFieldSplit j
      hcardS := hcardS
      τI := teichmullerInert E p h_unram
      τS := teichmullerSplit E p h_unram
      τP := teichmullerZMod p
      hinjI := teichmullerInert_injective E p h_unram
      hinjS := teichmullerSplit_injective E p h_unram
      hinjP := teichmullerZMod_injective p
      hcompI := teichmullerInert_algebraMap_zmod E p h_unram
      hcompS := teichmullerSplit_algebraMap_zmod E p h_unram
      Γ := cmSimilitudeTorus E p h_unram
      instGroupΓ := inferInstance
      instFintypeΓ := inferInstance
      π := (cmSimilitudeTorus E p h_unram).subtype
      hπ := fun γ hγ ↦ ⟨⟨γ, hγ⟩, rfl⟩
      hcard := card_similitudeTorus_coprime p (CMResFieldInert E p) (CMResFieldSplit E p) W.m
        W.hm W.hh hcardI hcardS
      ϖ := W.varpi p
      N := W.radiusDenom p
      hN := W.dvd_radiusDenom_p_sub_one p
      hϖ_norm := W.varpi_norm p
      a := W.radiusExp p
      ha := fun r ↦ W.radiusExp_spec r
      cc := ccW
      hcc_unit := fun r ↦ W.scaleUnit_norm tW htW r
      Fc := rename eMark.symm G.Fc
      hFc1 := by rw [constantCoeff_rename, G.hFc1]
      Nl := fun j ↦ rename eMark.symm (G.Nl (eMark j))
      N' := fun j ↦ rename eMark.symm (G.hNl (eMark j)).choose
      hN' := fun j e he ↦ by
        rw [coeff_rename_equiv, comapDomain_equiv_eq_embDomain_symm, Equiv.symm_symm]
        exact (G.hNl (eMark j)).choose_spec.1 _ ((degree_embDomain eMark.toEmbedding e).trans_lt he)
      hNN' := fun j ↦ by
        conv_lhs => rw [(G.hNl (eMark j)).choose_spec.2]
        rw [map_add, map_neg, map_pow, map_smul, hren_X]
        have hpm := cmFieldTorus_predMark_eq E p h_unram (eMark j)
        have hpe := cmFieldTorus_predExp_eq E p h_unram (eMark j)
        rw [eMark.symm_apply_apply] at hpm hpe
        congr 1
        rw [← hpm, eMark.symm_apply_apply, ← hpe]
      hNeq := hNeq_T
      hu_eq := hu_eq_T
      U := Units.map (rename eMark.symm).toMonoidHom
        (MvPowerSeries.isUnit_iff_constantCoeff.2 (by rw [hU1_G]; exact isUnit_one)).unit
      D := rename eMark.symm D_G
      H₀ := rename eMark.symm H₀_G
      hu := by
        change constantCoeff (rename eMark.symm (D_G ^ p + (p : valRingCp p) • H₀_G)) = 1
        rw [constantCoeff_rename, hU1_G]
      hpow := by
        change rename eMark.symm (D_G ^ p + (p : valRingCp p) • H₀_G) = _
        rw [map_add, map_pow, map_smul]
      hFmul := hFmul_T
      hFsim := hFsim_T }, funext hcc_mul⟩

/-- Transports `ERH.CMFieldPatternInputs` on `InfinitePlace E` to `ERH.NativeTorusFormalParamInputs`
on `ERH.cmFieldTorusWord E p h_unram` using the canonical Frobenius-orbit decomposition, canonical
Teichmüller characters, and unconditional uniformizer root `W.varpi p`. -/
noncomputable def CMFieldPatternInputs.toNativeTorus {hp3 : 3 ≤ p}
    {u : MvPowerSeries (InfinitePlace E × Unit) ℂ_[p]}
    (G : CMFieldPatternInputs E p h_unram hp3 u) :
    NativeTorusFormalParamInputs p hp3 (cmFieldTorusWord E p h_unram)
      (rename ((cmFieldTorus_markEquiv E p h_unram).symm.prodCongr (Equiv.refl Unit)) u) :=
  (G.exists_toNativeTorus E p h_unram).choose

/-- **Unified PR `#1258` Discharge Theorem on Any CM Field `E` at Any Unramified Odd Prime `p ≥ 3`:**
discharges `ERH.PatternCountContract` directly on `NumberField.InfinitePlace E` from
`ERH.CMFieldPatternInputs` + `ERH.TranslatedCommonFrame` (with ZERO `W`, `eMark`, `h_conj`,
`kI/kS/τI/τS/τP/Γ/π/N/ϖ/a/cc`, `hquad`, `hradius`, `Y`, `HasPatternForm`, or `h_rate`). -/
theorem patternCountContract_of_cmFieldInputs {hp3 : 3 ≤ p} {n' n : Type} [Fintype n'] [Fintype n]
    {u : MvPowerSeries (InfinitePlace E × Unit) ℂ_[p]}
    {ℱ : Set (MvPowerSeries (InfinitePlace E × n' × n) ℂ_[p])}
    (G : CMFieldPatternInputs E p h_unram hp3 u)
    (C : TranslatedCommonFrame p u (fun τ : InfinitePlace E ↦ (G.t τ : ℂ_[p])) ℱ) :
    ERH.PatternCountContract
      (fun τ : InfinitePlace E ↦ (cmFieldWord E p).exitTimes ((cmFieldWord_markEquiv E p).symm τ))
      (fun e (τ : InfinitePlace E) ↦
        cmFieldWord_markEquiv E p ((cmFieldWord E p).partner e ((cmFieldWord_markEquiv E p).symm τ)))
      1 ℱ := by
  let W := cmFieldTorusWord E p h_unram
  let eMark := cmFieldTorus_markEquiv E p h_unram
  let eProd : W.toNativeCMWord.Mark × n' × n ≃ InfinitePlace E × n' × n :=
    eMark.prodCongr (Equiv.refl (n' × n))
  let ℱ₁ : Set (MvPowerSeries (W.toNativeCMWord.Mark × n' × n) ℂ_[p]) :=
    {F₁ | ∃ F₂ ∈ ℱ, F₁ = rename eProd.symm F₂}
  have hcc_eq :
      (fun r : W.toNativeCMWord.Mark ↦
        (((G.toNativeTorus E p h_unram).cc r *
          (G.toNativeTorus E p h_unram).ϖ ^ (G.toNativeTorus E p h_unram).a r :
            valRingCp p) : ℂ_[p])) =
      fun r : W.toNativeCMWord.Mark ↦ (G.t (eMark r) : ℂ_[p]) :=
    (G.exists_toNativeTorus E p h_unram).choose_spec
  have C₁ : TranslatedCommonFrame p
      (rename (eMark.symm.prodCongr (Equiv.refl Unit)) u)
      (fun r : W.toNativeCMWord.Mark ↦
        (((G.toNativeTorus E p h_unram).cc r *
          (G.toNativeTorus E p h_unram).ϖ ^ (G.toNativeTorus E p h_unram).a r :
            valRingCp p) : ℂ_[p])) ℱ₁ :=
    { s_scale := fun r ↦ C.s_scale (eMark r)
      hs_unit := fun r ↦ C.hs_unit (eMark r)
      h_rep := by
        rintro _ ⟨F, hF, rfl⟩
        obtain ⟨N_f, H_f, hH_int, hF_eq⟩ := C.h_rep F hF
        refine ⟨N_f, rename eProd.symm H_f, ?_, ?_⟩
        · obtain ⟨H₀, hH₀⟩ := hH_int
          refine ⟨rename eProd.symm H₀, ?_⟩
          rw [← rename_seriesToCp, hH₀, rename_rescale]
          congr 2
          funext z
          exact (congrFun hcc_eq z.1).symm
        · have h_lhs :
              (rename eProd.symm F).rescale (fun z : W.toNativeCMWord.Mark × n' × n ↦
                C.s_scale (eMark z.1)) =
                rename eProd.symm (F.rescale fun z : InfinitePlace E × n' × n ↦ C.s_scale z.1) := by
            rw [rename_rescale]; rfl
          rw [h_lhs, hF_eq, map_mul, map_pow, map_prod]
          congr 2
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          have hren_u :
              rename eProd.symm (u.subst fun z : InfinitePlace E × Unit ↦
                (X (z.1, i) : MvPowerSeries (InfinitePlace E × n' × n) ℂ_[p])) =
              (rename (eMark.symm.prodCongr (Equiv.refl Unit)) u).subst
                (fun z : W.toNativeCMWord.Mark × Unit ↦
                  (X (z.1, i) : MvPowerSeries (W.toNativeCMWord.Mark × n' × n) ℂ_[p])) := by
            let eU : InfinitePlace E × Unit ≃ W.toNativeCMWord.Mark × Unit :=
              eMark.symm.prodCongr (Equiv.refl Unit)
            have hX1 : HasSubst (fun z : InfinitePlace E × Unit ↦
                (X (z.1, i) : MvPowerSeries (InfinitePlace E × n' × n) ℂ_[p])) :=
              hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_X _
            have hX2 : HasSubst (fun z : W.toNativeCMWord.Mark × Unit ↦
                (X (z.1, i) : MvPowerSeries (W.toNativeCMWord.Mark × n' × n) ℂ_[p])) :=
              hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_X _
            have hXp : HasSubst (fun x : InfinitePlace E × n' × n ↦
                (X (eProd.symm x) : MvPowerSeries (W.toNativeCMWord.Mark × n' × n) ℂ_[p])) :=
              hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_X _
            have hXu : HasSubst (fun z : InfinitePlace E × Unit ↦
                (X (eU z) : MvPowerSeries (W.toNativeCMWord.Mark × Unit) ℂ_[p])) :=
              hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_X _
            rw [rename_eq_subst_X eProd.symm, subst_comp_subst_apply hX1 hXp,
              rename_eq_subst_X eU u, subst_comp_subst_apply hXu hX2]
            congr 1
            funext z
            rw [subst_X hXp, subst_X hX2]
            rfl
          exact hren_u }
  have hC := (patternCountContract_of_torusFormalParameters (G.toNativeTorus E p h_unram) C₁).equiv eMark
  have hS : (fun τ : InfinitePlace E ↦ W.toNativeCMWord.exitTimes (eMark.symm τ)) =
      fun τ ↦ (cmFieldWord E p).exitTimes ((cmFieldWord_markEquiv E p).symm τ) :=
    funext fun τ ↦ cmFieldTorus_exitTimes_eq E p h_unram τ
  have hpr : (fun e (τ : InfinitePlace E) ↦ eMark (W.toNativeCMWord.partner e (eMark.symm τ))) =
      fun e τ ↦ cmFieldWord_markEquiv E p
        ((cmFieldWord E p).partner e ((cmFieldWord_markEquiv E p).symm τ)) :=
    funext fun e ↦ funext fun τ ↦ cmFieldTorus_partner_eq E p h_unram e τ
  rwa [hS, hpr] at hC

end UnifiedCMFieldInputs

/-! ## 6. Non-Trivial Geometric Instantiation on `CMLattice d` (`C.θ`) -/

section CMLatticeInstantiation

private def uniEquivMv {α R : Type*} [CommRing R] [Unique α] :
    PowerSeries R ≃+* MvPowerSeries α R where
  toFun := MvPowerSeries.rename (Equiv.ofUnique Unit α)
  invFun := MvPowerSeries.rename (Equiv.ofUnique α Unit)
  left_inv f := by
    change ((MvPowerSeries.rename (Equiv.ofUnique α Unit)).comp
      (MvPowerSeries.rename (Equiv.ofUnique Unit α))) f = f
    rw [MvPowerSeries.rename_comp_rename]
    have hcomp : ((Equiv.ofUnique α Unit : α → Unit) ∘ Equiv.ofUnique Unit α) = id :=
      funext fun x ↦ Subsingleton.elim _ _
    simp [hcomp]
  right_inv F := by
    change ((MvPowerSeries.rename (Equiv.ofUnique Unit α)).comp
      (MvPowerSeries.rename (Equiv.ofUnique α Unit))) F = F
    rw [MvPowerSeries.rename_comp_rename]
    have hcomp : ((Equiv.ofUnique Unit α : Unit → α) ∘ Equiv.ofUnique α Unit) = id :=
      funext fun x ↦ Subsingleton.elim _ _
    simp [hcomp]
  map_mul' := map_mul _
  map_add' := map_add _

private lemma uniEquivMv_coeff {α R : Type*} [CommRing R] [Unique α] (f : PowerSeries R)
    (d : α →₀ ℕ) :
    MvPowerSeries.coeff d (uniEquivMv (α := α) f) = PowerSeries.coeff (d default) f := by
  change MvPowerSeries.coeff d (MvPowerSeries.rename (Equiv.ofUnique Unit α) f) = _
  rw [coeff_rename_equiv, PowerSeries.coeff]
  refine congrArg (fun a ↦ MvPowerSeries.coeff a f) (Finsupp.ext fun u ↦ ?_)
  rw [Finsupp.comapDomain_apply, Finsupp.single_apply, ite_eq_left (Subsingleton.elim () u)]
  exact congrArg d (Subsingleton.elim _ _)

private lemma uniEquivMv_X {α R : Type*} [CommRing R] [Unique α] :
    uniEquivMv (α := α) (PowerSeries.X : PowerSeries R) = MvPowerSeries.X default := by
  change MvPowerSeries.rename (Equiv.ofUnique Unit α) (MvPowerSeries.X ()) = _
  rw [MvPowerSeries.rename_X]
  rfl

private lemma uniEquivMv_constantCoeff {α R : Type*} [CommRing R] [Unique α] (f : PowerSeries R) :
    MvPowerSeries.constantCoeff (uniEquivMv (α := α) f) = PowerSeries.constantCoeff f := by
  change MvPowerSeries.constantCoeff (MvPowerSeries.rename (Equiv.ofUnique Unit α) f) = _
  exact MvPowerSeries.constantCoeff_rename _ _

private lemma uniEquivMv_smul {α R : Type*} [CommRing R] [Unique α] (r : R) (f : PowerSeries R) :
    uniEquivMv (α := α) (r • f) = r • uniEquivMv (α := α) f := by
  ext d
  rw [uniEquivMv_coeff, MvPowerSeries.coeff_smul, uniEquivMv_coeff, PowerSeries.coeff_smul,
    smul_eq_mul]

private lemma uniEquivMv_rescale {α R : Type*} [CommRing R] [Unique α] (a : R) (f : PowerSeries R) :
    MvPowerSeries.rescale (fun _ : α ↦ a) (uniEquivMv f) = uniEquivMv (PowerSeries.rescale a f) := by
  ext d
  rw [MvPowerSeries.coeff_rescale, uniEquivMv_coeff, uniEquivMv_coeff, PowerSeries.coeff_rescale]
  congr 1
  rw [Finsupp.prod_of_support_subset d (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
    Fintype.prod_unique]

private lemma uniEquivMv_seriesToCp {α : Type} [Unique α] {p : ℕ} [Fact p.Prime]
    (f : PowerSeries (valRingCp p)) :
    seriesToCp (uniEquivMv (α := α) f) = uniEquivMv (α := α) (seriesToCp f) := by
  ext d
  rw [MvPowerSeries.coeff_map, uniEquivMv_coeff, uniEquivMv_coeff, coeff_seriesToCp]
  rfl

private lemma uniEquivMv_subst {α R : Type*} [CommRing R] [Unique α] (f g : PowerSeries R)
    (hg : PowerSeries.constantCoeff g = 0) :
    (uniEquivMv (α := α) f).subst (fun _ ↦ uniEquivMv (α := α) g) =
      uniEquivMv (α := α) (PowerSeries.subst g f) := by
  have hg_mv : MvPowerSeries.HasSubst (fun _ : α ↦ uniEquivMv (α := α) g) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ by rw [uniEquivMv_constantCoeff, hg]
  have hg_uni : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero' hg
  ext d
  rw [MvPowerSeries.coeff_subst hg_mv, uniEquivMv_coeff, PowerSeries.coeff_subst' hg_uni]
  let e : (α →₀ ℕ) ≃ ℕ :=
    { toFun := fun a ↦ a default
      invFun := fun n ↦ Finsupp.single default n
      left_inv := fun a ↦ Finsupp.ext fun x ↦ by
        rw [Finsupp.single_apply, ite_eq_left (Unique.eq_default x).symm]
        exact congrArg a (Unique.eq_default x).symm
      right_inv := fun n ↦ by simp }
  rw [← finsum_comp_equiv e.symm]
  refine finsum_congr fun n ↦ ?_
  have hprod : (Finsupp.single (default : α) n).prod (fun _ k ↦ uniEquivMv (α := α) g ^ k) =
      uniEquivMv (α := α) (g ^ n) := by
    rw [Finsupp.prod_single_index (h := fun _ k ↦ uniEquivMv (α := α) g ^ k) (pow_zero _), map_pow]
  change MvPowerSeries.coeff (Finsupp.single default n) (uniEquivMv (α := α) f) •
      MvPowerSeries.coeff d
        ((Finsupp.single (default : α) n).prod fun _ k ↦ uniEquivMv (α := α) g ^ k) = _
  rw [uniEquivMv_coeff, Finsupp.single_eq_same, hprod, uniEquivMv_coeff]

private lemma uniEquivMv_mvLogOf {α : Type} [Unique α] {p : ℕ} [Fact p.Prime] (f : PowerSeries ℂ_[p])
    (hf : PowerSeries.constantCoeff f = 1) :
    mvLogOf (uniEquivMv (α := α) f) = uniEquivMv (α := α) (PowerSeries.logOf f) := by
  have h1 : PowerSeries.HasSubst (f - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [hf])
  have h2 : MvPowerSeries.HasSubst (fun _ : Unit ↦ uniEquivMv (α := α) f - 1) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ by
      simp [uniEquivMv_constantCoeff, hf]
  ext d
  rw [mvLogOf, PowerSeries.subst, MvPowerSeries.coeff_subst h2, uniEquivMv_coeff,
    PowerSeries.logOf, PowerSeries.coeff_subst' h1]
  let e : (Unit →₀ ℕ) ≃ ℕ :=
    { toFun := fun a ↦ a ()
      invFun := fun n ↦ Finsupp.single () n
      left_inv := fun a ↦ Finsupp.ext fun x ↦ by cases x; simp
      right_inv := fun n ↦ by simp }
  rw [← finsum_comp_equiv e.symm]
  refine finsum_congr fun n ↦ ?_
  have hprod : (Finsupp.single () n).prod (fun _ k ↦ (uniEquivMv (α := α) f - 1) ^ k) =
      uniEquivMv (α := α) ((f - 1) ^ n) := by
    rw [Finsupp.prod_single_index (h := fun _ k ↦ (uniEquivMv (α := α) f - 1) ^ k) (pow_zero _),
      ← map_one (uniEquivMv (α := α)), ← map_sub, map_pow]
  change MvPowerSeries.coeff (Finsupp.single () n) (PowerSeries.log ℂ_[p]) •
      MvPowerSeries.coeff d ((Finsupp.single () n).prod fun _ k ↦ (uniEquivMv (α := α) f - 1) ^ k) = _
  rw [hprod, uniEquivMv_coeff]
  rfl

private lemma coeff_subst_unique_of_X_sq_dvd {p : ℕ} [hp : Fact p.Prime]
    {N : PowerSeries ℂ_[p]} (hN0 : PowerSeries.coeff 0 N = 0) (hN1 : PowerSeries.coeff 1 N = 0)
    {y₁ y₂ : PowerSeries ℂ_[p]} (hy₁0 : PowerSeries.constantCoeff y₁ = 0)
    (hy₂0 : PowerSeries.constantCoeff y₂ = 0) (hy₁1 : PowerSeries.coeff 1 y₁ = 1)
    (hy₂1 : PowerSeries.coeff 1 y₂ = 1)
    (heq₁ : PowerSeries.rescale (p : ℂ_[p]) y₁ = (p : ℂ_[p]) • (y₁ + PowerSeries.subst y₁ N))
    (heq₂ : PowerSeries.rescale (p : ℂ_[p]) y₂ = (p : ℂ_[p]) • (y₂ + PowerSeries.subst y₂ N)) :
    y₁ = y₂ := by
  have hp_ne : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have hy₁s : PowerSeries.HasSubst y₁ := PowerSeries.HasSubst.of_constantCoeff_zero' hy₁0
  have hy₂s : PowerSeries.HasSubst y₂ := PowerSeries.HasSubst.of_constantCoeff_zero' hy₂0
  ext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | k
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hy₁0, hy₂0]
    · rw [hy₁1, hy₂1]
    · have hpow_eq (m : ℕ) (hm : 2 ≤ m) :
          PowerSeries.coeff (k + 2) (y₁ ^ m) = PowerSeries.coeff (k + 2) (y₂ ^ m) := by
        have h_ind : ∀ m : ℕ, ∀ r < k + 2,
            PowerSeries.coeff r (y₁ ^ m) = PowerSeries.coeff r (y₂ ^ m) := by
          intro m
          induction m with
          | zero => intro r _; simp
          | succ m ihm =>
            intro r hr
            rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
            refine Finset.sum_congr rfl fun ab hab ↦ ?_
            have hsum : ab.1 + ab.2 = r := Finset.HasAntidiagonal.mem_antidiagonal.1 hab
            rw [ihm ab.1 (by omega), ih ab.2 (by omega)]
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        refine Finset.sum_congr rfl fun ab hab ↦ ?_
        have hsum : ab.1 + ab.2 = k + 2 := Finset.HasAntidiagonal.mem_antidiagonal.1 hab
        rcases Nat.eq_zero_or_pos ab.1 with h0 | hpos1
        · have h0y₁ : PowerSeries.coeff 0 (y₁ ^ m') = 0 := by
            rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, hy₁0, zero_pow (by omega)]
          have h0y₂ : PowerSeries.coeff 0 (y₂ ^ m') = 0 := by
            rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, hy₂0, zero_pow (by omega)]
          rw [h0, h0y₁, h0y₂, zero_mul, zero_mul]
        · rcases Nat.eq_zero_or_pos ab.2 with h0' | hpos2
          · rw [h0', PowerSeries.coeff_zero_eq_constantCoeff_apply,
              PowerSeries.coeff_zero_eq_constantCoeff_apply, hy₁0, hy₂0, mul_zero, mul_zero]
          · rw [h_ind m' ab.1 (by omega), ih ab.2 (by omega)]
      have hN_eq : PowerSeries.coeff (k + 2) (PowerSeries.subst y₁ N) =
          PowerSeries.coeff (k + 2) (PowerSeries.subst y₂ N) := by
        rw [PowerSeries.coeff_subst' hy₁s, PowerSeries.coeff_subst' hy₂s]
        refine finsum_congr fun m ↦ ?_
        rcases m with _ | _ | m'
        · rw [hN0, zero_smul, zero_smul]
        · rw [hN1, zero_smul, zero_smul]
        · rw [hpow_eq (m' + 2) (by omega)]
      have hc₁ := congrArg (PowerSeries.coeff (k + 2)) heq₁
      have hc₂ := congrArg (PowerSeries.coeff (k + 2)) heq₂
      simp only [PowerSeries.coeff_rescale, PowerSeries.coeff_smul, map_add, smul_eq_mul] at hc₁ hc₂
      have hsub : ((p : ℂ_[p]) ^ (k + 2) - p) * PowerSeries.coeff (k + 2) y₁ =
          ((p : ℂ_[p]) ^ (k + 2) - p) * PowerSeries.coeff (k + 2) y₂ := by
        rw [hN_eq] at hc₁
        linear_combination hc₁ - hc₂
      have hfac_ne : (p : ℂ_[p]) ^ (k + 2) - (p : ℂ_[p]) ≠ 0 := by
        intro h0
        have heq_p : ((p ^ (k + 2) : ℕ) : ℂ_[p]) = ((p : ℕ) : ℂ_[p]) := by
          push_cast; exact sub_eq_zero.1 h0
        have hnat : p ^ (k + 2) = p := Nat.cast_injective heq_p
        have hlt : p < p ^ (k + 2) := lt_self_pow₀ hp.out.one_lt (by omega)
        omega
      exact mul_left_cancel₀ hfac_ne hsub

/-- Principal-line frame `u : MvPowerSeries (InfinitePlace E × Unit) ℂ_[p]` attached to a CM
elliptic curve `C : CMLattice d` over any imaginary quadratic CM field `E` (`finrank ℚ E = 2`). -/
noncomputable def cmLatticeFrame (E : Type) [Field E] [CMType E]
    (hE2 : Module.finrank ℚ E = 2) {d p : ℕ} [Fact p.Prime] [PadicPlace p] (C : CMLattice d) :
    MvPowerSeries (InfinitePlace E × Unit) ℂ_[p] :=
  letI : Unique (InfinitePlace E) :=
    (Fintype.card_eq_one_iff_nonempty_unique.1 (by
      have h := New.finrank_eq_two_mul_card_infinitePlace E
      dsimp only [Core.numInfPlaces] at h
      rw [hE2] at h
      omega)).some
  letI : Unique (InfinitePlace E × Unit) :=
    ⟨⟨(default, ())⟩, fun ⟨a, b⟩ ↦ Prod.ext (Unique.eq_default a) (Subsingleton.elim b ())⟩
  uniEquivMv (α := InfinitePlace E × Unit) (taylorVia ιₚ C.θ)

/-- Pure univariate `CMLattice` Cartier data at an inert prime `p` (`chiK d p = -1`),
isolated from `CMType E` / `cmFieldTorusWord` to keep elaboration fast. -/
private theorem exists_cmLattice_univariate_cartier_data {d p : ℕ} [PrimeSevenModEight d]
    [hp : Fact p.Prime] [PadicPlace p] (C : CMLattice d) (hp_inert : chiK d p = -1) :
    ∃ (ϖ : valRingCp p) (E_fp Nl_1 H_T : PowerSeries (valRingCp p))
      (Y' Fc_1 : PowerSeries ℂ_[p]),
      ‖(ϖ : ℂ_[p])‖ = (p : ℝ) ^ (-varpiValuation d p) ∧
      (∀ n < 2, PowerSeries.coeff n E_fp = 0) ∧
      Nl_1 = -PowerSeries.X ^ p ^ 2 + (p : valRingCp p) • E_fp ∧
      PowerSeries.coeff 0 (seriesToCp Nl_1) = 0 ∧
      PowerSeries.coeff 1 (seriesToCp Nl_1) = 0 ∧
      (∀ ζ : ℂ_[p], ζ ^ (p ^ 2 - 1) = 1 →
        PowerSeries.rescale ζ (seriesToCp Nl_1) = ζ • seriesToCp Nl_1) ∧
      PowerSeries.constantCoeff Y' = 0 ∧
      PowerSeries.coeff 1 Y' = 1 ∧
      PowerSeries.rescale (p : ℂ_[p]) Y' =
        (p : ℂ_[p]) • (Y' + PowerSeries.subst Y' (seriesToCp Nl_1)) ∧
      PowerSeries.constantCoeff Fc_1 = 1 ∧
      PowerSeries.subst Y' Fc_1 = PowerSeries.rescale (ϖ : ℂ_[p]) (taylorVia ιₚ C.θ) ∧
      PowerSeries.subst (seriesToCp (PowerSeries.X + Nl_1)) (PowerSeries.rescale (p : ℂ_[p]) Fc_1) =
        Fc_1 ^ p ^ 2 * PowerSeries.rescale (ϖ : ℂ_[p]) (seriesToCp (1 + (p : valRingCp p) • H_T)) ∧
      (∀ ζ : ℂ_[p], ζ ^ (p ^ 2 - 1) = 1 →
        ∃ V_1 : PowerSeries (valRingCp p), PowerSeries.constantCoeff V_1 = 1 ∧
          PowerSeries.rescale ζ (PowerSeries.logOf Fc_1) =
            ζ ^ (p + 1) • PowerSeries.logOf Fc_1 + PowerSeries.logOf (seriesToCp V_1)) := by
  have hp_ns : chiK d p ≠ 1 := by rw [hp_inert]; norm_num
  have hpd : p ≠ d := by
    rintro rfl
    have := chiK_eq_zero_of_ramified (d := p) rfl
    rw [hp_inert] at this
    norm_num at this
  have hq_eq : primeNorm d p = p ^ 2 := by rw [primeNorm, ite_eq_left hp_inert]
  have hpi_eq : piPrime d p = (p : ℂ) := by rw [piPrime, ite_eq_right hpd]
  have hpiInt_eq : (piPrimeInt d : valRingCp p) = (p : valRingCp p) := Subtype.ext <| by
    rw [coe_piPrimeInt, hpi_eq, map_natCast]; rfl
  have hex_fp := C.exists_rescale_piPrime_formalParam_eq (p := p)
  let g_fp : PowerSeries (valRingCp p) := Classical.choose hex_fp
  have hspec_fp := Classical.choose_spec hex_fp
  have hg_fp : PowerSeries.rescale (ιₚ (piPrime d p)) C.formalParam =
      PowerSeries.subst C.formalParam (seriesToCp g_fp) := hspec_fp.1
  have h_degree : ∀ n, PowerSeries.coeff n g_fp ≠ 0 → ∃ i, n = 1 + i * (primeNorm d p - 1) :=
    hspec_fp.2.1
  have hg₁ : PowerSeries.coeff 1 g_fp = piPrimeInt d := hspec_fp.2.2.1
  have hb₁_unit : IsUnit (PowerSeries.coeff (primeNorm d p) g_fp) := hspec_fp.2.2.2
  rw [hq_eq] at hb₁_unit h_degree
  rw [hpi_eq] at hg_fp
  rw [hpiInt_eq] at hg₁
  let b₁ : (valRingCp p)ˣ := hb₁_unit.unit
  have hb₁ : PowerSeries.coeff (p ^ 2) g_fp = b₁ := rfl
  have hm_ne : p ^ 2 - 1 ≠ 0 := by
    have : 1 < p ^ 2 := one_lt_pow₀ hp.out.one_lt two_ne_zero; omega
  have hq_add : 1 + (p ^ 2 - 1) = p ^ 2 := by
    have : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.out.pos; omega
  have hex_ϖ₀ : ∃ ϖ₀ : ℂ_[p], ϖ₀ ^ (p ^ 2 - 1) = ((p : valRingCp p) * -b₁⁻¹ : valRingCp p) :=
    IsAlgClosed.exists_pow_nat_eq _ (Nat.pos_of_ne_zero hm_ne)
  let ϖ₀ : ℂ_[p] := Classical.choose hex_ϖ₀
  have hϖ₀_pow : ϖ₀ ^ (p ^ 2 - 1) = ((p : valRingCp p) * -b₁⁻¹ : valRingCp p) :=
    Classical.choose_spec hex_ϖ₀
  have hϖ₀_norm : ‖ϖ₀‖ = (p : ℝ) ^ (-varpiValuation d p) :=
    norm_eq_rpow_neg_varpiValuation_of_pow_eq (d := d) (p := p) b₁⁻¹.isUnit.neg
      (by rwa [hq_eq, hpiInt_eq])
  have hϖ₀_le : ‖ϖ₀‖ ≤ 1 := by
    rw [hϖ₀_norm]
    exact Real.rpow_le_one_of_one_le_of_nonpos (mod_cast hp.out.one_le)
      (neg_nonpos.2 (varpiValuation_nonneg d p))
  let ϖ : valRingCp p := ⟨ϖ₀, hϖ₀_le⟩
  have hϖ₀_ne : ϖ₀ ≠ 0 := ne_zero_of_norm_eq_rpow hϖ₀_norm
  have hp_val_ne : (p : valRingCp p) ≠ 0 := by
    intro h0; exact hp.out.ne_zero (Nat.cast_injective (congrArg Subtype.val h0))
  have hex_E := exists_rescale_eq_smul_X_sub_X_pow (p := p) hm_ne hp_val_ne h_degree hg₁
    (by rw [hq_add]; exact hb₁) hϖ₀_pow
  let E_fp : PowerSeries (valRingCp p) := Classical.choose hex_E
  have hE_dvd : PowerSeries.X ^ 2 ∣ E_fp := (Classical.choose_spec hex_E).1
  have h_scaled : PowerSeries.rescale ϖ₀ (seriesToCp g_fp) =
      (ϖ₀ * (p : ℂ_[p])) •
        seriesToCp (PowerSeries.X - PowerSeries.X ^ p ^ 2 + PowerSeries.C (p : valRingCp p) * E_fp) := by
    rw [← hq_add]
    exact (Classical.choose_spec hex_E).2
  let Nl_1 : PowerSeries (valRingCp p) := -PowerSeries.X ^ p ^ 2 + (p : valRingCp p) • E_fp
  have hNl_1_eq : (PowerSeries.X : PowerSeries (valRingCp p)) + Nl_1 =
      PowerSeries.X - PowerSeries.X ^ p ^ 2 + PowerSeries.C (p : valRingCp p) * E_fp := by
    ext n; simp [Nl_1, sub_eq_add_neg, add_assoc]
  have hE_lt2 (n : ℕ) (hn : n < 2) : PowerSeries.coeff n E_fp = 0 :=
    PowerSeries.X_pow_dvd_iff.1 hE_dvd n hn
  have hNl_1_0 : PowerSeries.coeff 0 (seriesToCp Nl_1) = 0 := by
    rw [coeff_seriesToCp]
    have hE0 : PowerSeries.constantCoeff E_fp = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact hE_lt2 0 (by omega)
    simp [Nl_1, hp.out.ne_zero, hE0]
  have hNl_1_1 : PowerSeries.coeff 1 (seriesToCp Nl_1) = 0 := by
    rw [coeff_seriesToCp]
    have hp2_ne1 : p ^ 2 ≠ 1 := by
      have := hp.out.two_le; nlinarith
    simp [Nl_1, PowerSeries.coeff_X_pow, hp2_ne1.symm, hE_lt2 1 (by omega)]
  have hNl_1_eqv (ζ : ℂ_[p]) (hζ : ζ ^ (p ^ 2 - 1) = 1) :
      PowerSeries.rescale ζ (seriesToCp Nl_1) = ζ • seriesToCp Nl_1 := by
    have hg_eqv : PowerSeries.rescale ζ (seriesToCp g_fp) = ζ • seriesToCp g_fp := by
      ext n
      rw [PowerSeries.coeff_rescale, PowerSeries.coeff_smul, smul_eq_mul, coeff_seriesToCp]
      by_cases hc : PowerSeries.coeff n g_fp = 0
      · simp [hc]
      · obtain ⟨i, rfl⟩ := h_degree n hc
        rw [pow_add, pow_one, pow_mul', hζ, one_pow, mul_one]
    have hwp_ne : ϖ₀ * (p : ℂ_[p]) ≠ 0 := mul_ne_zero hϖ₀_ne (Nat.cast_ne_zero.2 hp.out.ne_zero)
    have hres_g : PowerSeries.rescale ζ (PowerSeries.rescale ϖ₀ (seriesToCp g_fp)) =
        ζ • PowerSeries.rescale ϖ₀ (seriesToCp g_fp) := by
      rw [PowerSeries.rescale_rescale, mul_comm ϖ₀ ζ, ← PowerSeries.rescale_rescale, hg_eqv,
        rescale_smul]
    rw [h_scaled, ← hNl_1_eq, rescale_smul, smul_comm ζ (ϖ₀ * (p : ℂ_[p]))] at hres_g
    have hsum_eqv : PowerSeries.rescale ζ (seriesToCp (PowerSeries.X + Nl_1)) =
        ζ • seriesToCp (PowerSeries.X + Nl_1) := smul_right_injective _ hwp_ne hres_g
    rw [map_add, map_add, smul_add] at hsum_eqv
    have hX_eqv : PowerSeries.rescale ζ (seriesToCp (PowerSeries.X : PowerSeries (valRingCp p))) =
        ζ • seriesToCp (PowerSeries.X : PowerSeries (valRingCp p)) := by
      ext n
      rw [PowerSeries.coeff_rescale, PowerSeries.coeff_smul, coeff_seriesToCp, PowerSeries.coeff_X]
      split_ifs with h <;> simp [h]
    rw [hX_eqv] at hsum_eqv
    exact add_left_cancel hsum_eqv
  have hex_Z := (C.isSeriesGenerator_formalParam (p := p)).exists_subst_inverse
  let Z : PowerSeries ℂ_[p] := Classical.choose hex_Z
  have hspec_Z := Classical.choose_spec hex_Z
  have hZ0 : PowerSeries.constantCoeff Z = 0 := hspec_Z.1
  have hZT : PowerSeries.subst Z C.formalParam = PowerSeries.X := hspec_Z.2.1
  have hTZ : PowerSeries.subst C.formalParam Z = PowerSeries.X := hspec_Z.2.2.1
  let Y' : PowerSeries ℂ_[p] := ϖ₀⁻¹ • PowerSeries.rescale ϖ₀ C.formalParam
  let Z' : PowerSeries ℂ_[p] := ϖ₀⁻¹ • PowerSeries.rescale ϖ₀ Z
  have hY'0 : PowerSeries.constantCoeff Y' = 0 := by
    simp [Y', constantCoeff_rescale, C.constantCoeff_formalParam]
  have hY'1 : PowerSeries.coeff 1 Y' = 1 := by
    simp [Y', PowerSeries.coeff_rescale, C.coeff_one_formalParam, hϖ₀_ne]
  have hZ'0 : PowerSeries.constantCoeff Z' = 0 := by
    simp [Z', constantCoeff_rescale, hZ0]
  have hTY' : PowerSeries.rescale ϖ₀ C.formalParam = ϖ₀ • Y' := (smul_inv_smul₀ hϖ₀_ne _).symm
  have hZZ' : PowerSeries.rescale ϖ₀ Z = ϖ₀ • Z' := (smul_inv_smul₀ hϖ₀_ne _).symm
  have hY's : PowerSeries.HasSubst Y' := PowerSeries.HasSubst.of_constantCoeff_zero' hY'0
  have hZ's : PowerSeries.HasSubst Z' := PowerSeries.HasSubst.of_constantCoeff_zero' hZ'0
  have hY'Z' : PowerSeries.subst Z' Y' = PowerSeries.X := by
    dsimp only [Y']
    rw [PowerSeries.subst_smul hZ's, subst_rescale_eq_subst_smul Z' hZ's, ← hZZ',
      ← rescale_subst hZ0, hZT, PowerSeries.rescale_X, ← PowerSeries.smul_eq_C_mul, smul_smul,
      inv_mul_cancel₀ hϖ₀_ne, one_smul]
  have hZ'Y' : PowerSeries.subst Y' Z' = PowerSeries.X := by
    dsimp only [Z']
    rw [PowerSeries.subst_smul hY's, subst_rescale_eq_subst_smul Y' hY's, ← hTY',
      ← rescale_subst C.constantCoeff_formalParam, hTZ, PowerSeries.rescale_X,
      ← PowerSeries.smul_eq_C_mul, smul_smul, inv_mul_cancel₀ hϖ₀_ne, one_smul]
  have hY'_rec : PowerSeries.rescale (p : ℂ_[p]) Y' =
      (p : ℂ_[p]) • (Y' + PowerSeries.subst Y' (seriesToCp Nl_1)) := by
    have h1 : PowerSeries.rescale (p : ℂ_[p]) Y' =
        (p : ℂ_[p]) • PowerSeries.subst Y' (seriesToCp (PowerSeries.X + Nl_1)) := by
      calc PowerSeries.rescale (p : ℂ_[p]) Y'
          = ϖ₀⁻¹ • PowerSeries.rescale ϖ₀ (PowerSeries.rescale (p : ℂ_[p]) C.formalParam) := by
            rw [rescale_smul, PowerSeries.rescale_rescale, PowerSeries.rescale_rescale,
              mul_comm]
        _ = ϖ₀⁻¹ • PowerSeries.subst Y' (PowerSeries.rescale ϖ₀ (seriesToCp g_fp)) := by
            rw [subst_rescale_eq_subst_smul Y' hY's, ← hTY',
              ← rescale_subst C.constantCoeff_formalParam, ← hg_fp, map_natCast]
        _ = (p : ℂ_[p]) • PowerSeries.subst Y' (seriesToCp (PowerSeries.X + Nl_1)) := by
            rw [h_scaled, ← hNl_1_eq, PowerSeries.subst_smul hY's, mul_smul, inv_smul_smul₀ hϖ₀_ne]
    rw [h1, map_add, PowerSeries.subst_add hY's,
      show seriesToCp (PowerSeries.X : PowerSeries (valRingCp p)) = PowerSeries.X by
        simp [seriesToCp_eq_map],
      PowerSeries.subst_X hY's]
  have hY'_eqv (ζ : ℂ_[p]) (hζ : ζ ^ (p ^ 2 - 1) = 1) : PowerSeries.rescale ζ Y' = ζ • Y' := by
    have hT_eqv : PowerSeries.rescale ζ C.formalParam = ζ • C.formalParam := by
      ext n
      rw [PowerSeries.coeff_rescale, PowerSeries.coeff_smul, smul_eq_mul, CMLattice.formalParam,
        coeff_congruencePart, hq_eq]
      split_ifs with hmod
      · have hpos : 1 ≤ n := by
          by_contra h0
          have hn0 : n = 0 := by omega
          rw [hn0] at hmod
          have hp2_gt : 1 < p ^ 2 - 1 := by
            have := hp.out.two_le; nlinarith
          have := Nat.ModEq.eq_of_lt_of_lt hmod.symm hp2_gt (by omega)
          omega
        obtain ⟨k, hk⟩ := (Nat.modEq_iff_exists_eq_add hpos).1 hmod.symm
        rw [hk, pow_add, pow_one, pow_mul, hζ, one_pow, mul_one]
      · simp
    dsimp only [Y']
    rw [rescale_smul, PowerSeries.rescale_rescale, mul_comm ϖ₀ ζ,
      ← PowerSeries.rescale_rescale, hT_eqv, rescale_smul, smul_comm]
  have hZ'_eqv (ζ : ℂ_[p]) (hζ : ζ ^ (p ^ 2 - 1) = 1) : PowerSeries.rescale ζ Z' = ζ • Z' := by
    have h1 : PowerSeries.subst Y' (PowerSeries.rescale ζ Z') = PowerSeries.subst Y' (ζ • Z') := by
      rw [PowerSeries.subst_smul hY's, hZ'Y', subst_rescale_eq_subst_smul Y' hY's,
        ← hY'_eqv ζ hζ, ← rescale_subst hY'0, hZ'Y', PowerSeries.rescale_X,
        ← PowerSeries.smul_eq_C_mul]
    have h2 := congrArg (PowerSeries.subst Z') h1
    rw [PowerSeries.subst_comp_subst_apply hY's hZ's, hY'Z', PowerSeries.X_subst,
      PowerSeries.subst_comp_subst_apply hY's hZ's, hY'Z', PowerSeries.X_subst] at h2
    exact h2
  let Fc_1 : PowerSeries ℂ_[p] := PowerSeries.subst Z' (PowerSeries.rescale ϖ₀ (taylorVia ιₚ C.θ))
  have hFc_1_const : PowerSeries.constantCoeff Fc_1 = 1 := by
    rw [constantCoeff_subst_eq hZ'0, constantCoeff_rescale,
      C.constantCoeff_taylorVia_theta]
  have hFc_1_subst_Y' : PowerSeries.subst Y' Fc_1 = PowerSeries.rescale ϖ₀ (taylorVia ιₚ C.θ) := by
    dsimp only [Fc_1]
    rw [PowerSeries.subst_comp_subst_apply hZ's hY's, hZ'Y', PowerSeries.X_subst]
  have hex_H := C.exists_rescale_theta_eq_pow_mul_one_add_smul hp_ns
  let H_int : PowerSeries ℂ_[p] := Classical.choose hex_H
  have hH_mem : H_int ∈ C.integralSeriesRing := (Classical.choose_spec hex_H).1
  have hH_eq : PowerSeries.rescale (p : ℂ_[p]) (taylorVia ιₚ C.θ) =
      taylorVia ιₚ C.θ ^ p ^ 2 * (1 + (p : ℂ_[p]) • H_int) := by
    have hpi_cp : ιₚ (piPrime d p) = (p : ℂ_[p]) := by rw [hpi_eq, map_natCast]
    rw [← hpi_cp, ← hq_eq]
    exact (Classical.choose_spec hex_H).2
  have hex_HT := C.mem_integralSeriesRing_iff_exists_subst_formalParam.1 hH_mem
  let H_T : PowerSeries (valRingCp p) := Classical.choose hex_HT
  have hH_T : H_int = PowerSeries.subst C.formalParam (seriesToCp H_T) := Classical.choose_spec hex_HT
  let U_1_val : PowerSeries (valRingCp p) := 1 + (p : valRingCp p) • H_T
  have hFmul_1 : PowerSeries.subst (seriesToCp (PowerSeries.X + Nl_1))
      (PowerSeries.rescale (p : ℂ_[p]) Fc_1) =
      Fc_1 ^ p ^ 2 * PowerSeries.rescale ϖ₀ (seriesToCp U_1_val) := by
    have h_on_Y' : PowerSeries.subst Y' (PowerSeries.subst (seriesToCp (PowerSeries.X + Nl_1))
          (PowerSeries.rescale (p : ℂ_[p]) Fc_1)) =
        PowerSeries.subst Y' (Fc_1 ^ p ^ 2 * PowerSeries.rescale ϖ₀ (seriesToCp U_1_val)) := by
      have hXN_0 : PowerSeries.constantCoeff (seriesToCp (PowerSeries.X + Nl_1)) = 0 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_add, map_add]
        simp [hNl_1_0, constantCoeff_seriesToCp]
      have hXN_s : PowerSeries.HasSubst (seriesToCp (PowerSeries.X + Nl_1)) :=
        PowerSeries.HasSubst.of_constantCoeff_zero' hXN_0
      have hL : PowerSeries.subst Y' (PowerSeries.subst (seriesToCp (PowerSeries.X + Nl_1))
            (PowerSeries.rescale (p : ℂ_[p]) Fc_1)) =
          PowerSeries.rescale ϖ₀ (PowerSeries.rescale (p : ℂ_[p]) (taylorVia ιₚ C.θ)) := by
        rw [PowerSeries.subst_comp_subst_apply hXN_s hY's, map_add, PowerSeries.subst_add hY's,
          show seriesToCp (PowerSeries.X : PowerSeries (valRingCp p)) = PowerSeries.X by
            simp [seriesToCp_eq_map],
          PowerSeries.subst_X hY's, subst_rescale_eq_subst_smul _ (by
            refine PowerSeries.HasSubst.of_constantCoeff_zero' ?_
            rw [map_add, hY'0, zero_add, constantCoeff_subst_eq hY'0,
              ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hNl_1_0]),
          ← hY'_rec, ← rescale_subst hY'0, hFc_1_subst_Y',
          PowerSeries.rescale_rescale, mul_comm ϖ₀ (p : ℂ_[p]), ← PowerSeries.rescale_rescale]
      have hR : PowerSeries.subst Y' (Fc_1 ^ p ^ 2 * PowerSeries.rescale ϖ₀ (seriesToCp U_1_val)) =
          PowerSeries.rescale ϖ₀ (taylorVia ιₚ C.θ ^ p ^ 2 * (1 + (p : ℂ_[p]) • H_int)) := by
        rw [PowerSeries.subst_mul hY's, PowerSeries.subst_pow hY's, hFc_1_subst_Y',
          subst_rescale_eq_subst_smul Y' hY's, ← hTY',
          ← rescale_subst C.constantCoeff_formalParam, map_mul, map_pow]
        congr 2
        have hU_cp : seriesToCp U_1_val = 1 + (p : ℂ_[p]) • seriesToCp H_T := by
          ext n; simp [U_1_val, coeff_seriesToCp, PowerSeries.coeff_one]
        have hTs := PowerSeries.HasSubst.of_constantCoeff_zero' C.constantCoeff_formalParam
        rw [hU_cp, ← PowerSeries.coe_substAlgHom hTs, map_add, map_one, map_smul,
          PowerSeries.coe_substAlgHom hTs, ← hH_T]
      rw [hL, hR, hH_eq]
    have h_res := congrArg (PowerSeries.subst Z') h_on_Y'
    rw [PowerSeries.subst_comp_subst_apply hY's hZ's, hY'Z', PowerSeries.X_subst,
      PowerSeries.subst_comp_subst_apply hY's hZ's, hY'Z', PowerSeries.X_subst] at h_res
    exact h_res
  have hFsim_1 (ζ : ℂ_[p]) (hζ : ζ ^ (p ^ 2 - 1) = 1) :
      ∃ V_1 : PowerSeries (valRingCp p), PowerSeries.constantCoeff V_1 = 1 ∧
        PowerSeries.rescale ζ (PowerSeries.logOf Fc_1) =
          ζ ^ (p + 1) • PowerSeries.logOf Fc_1 + PowerSeries.logOf (seriesToCp V_1) := by
    have hζ_inv : (ζ⁻¹) ^ (primeNorm d p - 1) = 1 := by
      rw [hq_eq, inv_pow, hζ, inv_one]
    have hmem_inv : expSubst ((ζ⁻¹)⁻¹ ^ (p + 1) • PowerSeries.rescale ζ⁻¹ C.negLogTheta -
        C.negLogTheta) ∈ C.integralSeriesRing :=
      C.expSubst_rescale_sub_mem_of_pow_eq_one hζ_inv
    rw [inv_inv] at hmem_inv
    have hmem_resc : PowerSeries.rescale ζ
        (expSubst (ζ ^ (p + 1) • PowerSeries.rescale ζ⁻¹ C.negLogTheta - C.negLogTheta)) ∈
        C.integralSeriesRing :=
      C.isSeriesGenerator_translatedY.rescale_mem
        (C.rescale_translatedY_mem_of_pow_eq_one (by rwa [hq_eq])) hmem_inv
    have hζ_ne : ζ ≠ 0 := by
      intro h0; rw [h0, zero_pow hm_ne] at hζ; exact zero_ne_one hζ
    have hexp_eq : PowerSeries.rescale ζ
        (expSubst (ζ ^ (p + 1) • PowerSeries.rescale ζ⁻¹ C.negLogTheta - C.negLogTheta)) =
        expSubst (ζ ^ (p + 1) • C.negLogTheta - PowerSeries.rescale ζ C.negLogTheta) := by
      rw [expSubst, rescale_subst (by
        simp [constantCoeff_rescale, C.constantCoeff_negLogTheta]),
        map_sub, rescale_smul, PowerSeries.rescale_rescale, inv_mul_cancel₀ hζ_ne,
        PowerSeries.rescale_one, RingHom.id_apply]
    rw [hexp_eq] at hmem_resc
    obtain ⟨V_T, hV_T⟩ := C.mem_integralSeriesRing_iff_exists_subst_formalParam.1 hmem_resc
    have hV_T_const : PowerSeries.constantCoeff V_T = 1 := by
      have hc0 := congrArg PowerSeries.constantCoeff hV_T
      rw [constantCoeff_subst_eq C.constantCoeff_formalParam,
        constantCoeff_seriesToCp] at hc0
      have hexp0 : PowerSeries.constantCoeff
          (expSubst (ζ ^ (p + 1) • C.negLogTheta - PowerSeries.rescale ζ C.negLogTheta)) = 1 := by
        rw [expSubst, constantCoeff_subst_eq (by
          simp [constantCoeff_rescale, C.constantCoeff_negLogTheta]),
          PowerSeries.constantCoeff_exp]
      exact Subtype.ext (hc0.symm.trans hexp0)
    let V_1 : PowerSeries (valRingCp p) := PowerSeries.rescale ϖ V_T
    refine ⟨V_1, by simp [V_1, constantCoeff_rescale, hV_T_const], ?_⟩
    have hlog_Fc_1 : PowerSeries.logOf Fc_1 =
        PowerSeries.subst Z' (PowerSeries.rescale ϖ₀ (-C.negLogTheta)) := by
      have hsub_exp : expSubst (PowerSeries.subst Z' (PowerSeries.rescale ϖ₀ (-C.negLogTheta))) = Fc_1 := by
        dsimp only [Fc_1]
        rw [C.taylorVia_theta_eq_expSubst,
          rescale_subst (by simp [C.constantCoeff_negLogTheta]),
          expSubst, PowerSeries.subst_comp_subst_apply
            (PowerSeries.HasSubst.of_constantCoeff_zero' (by
              simp [constantCoeff_rescale, C.constantCoeff_negLogTheta])) hZ's]
      rw [← hsub_exp, logOf_expSubst (by
        rw [constantCoeff_subst_eq hZ'0, constantCoeff_rescale, map_neg,
          C.constantCoeff_negLogTheta, neg_zero])]
    have hsub_V : expSubst (PowerSeries.rescale ζ (PowerSeries.logOf Fc_1) - ζ ^ (p + 1) • PowerSeries.logOf Fc_1) =
        seriesToCp V_1 := by
      have h_resc_exp : PowerSeries.rescale ϖ₀
          (expSubst (ζ ^ (p + 1) • C.negLogTheta - PowerSeries.rescale ζ C.negLogTheta)) =
          PowerSeries.subst Y' (PowerSeries.rescale ϖ₀ (seriesToCp V_T)) := by
        rw [hV_T, rescale_subst C.constantCoeff_formalParam, hTY',
          subst_rescale_eq_subst_smul Y' hY's]
      have h_arg : PowerSeries.subst Z' (PowerSeries.rescale ϖ₀
          (ζ ^ (p + 1) • C.negLogTheta - PowerSeries.rescale ζ C.negLogTheta)) =
          PowerSeries.rescale ζ (PowerSeries.logOf Fc_1) - ζ ^ (p + 1) • PowerSeries.logOf Fc_1 := by
        rw [hlog_Fc_1, rescale_subst hZ'0, hZ'_eqv ζ hζ,
          ← subst_rescale_eq_subst_smul Z' hZ's,
          PowerSeries.rescale_rescale, mul_comm ϖ₀ ζ, ← PowerSeries.rescale_rescale,
          map_sub, rescale_smul, map_neg, map_neg, map_neg,
          ← PowerSeries.coe_substAlgHom hZ's, map_sub, map_smul, map_neg, map_neg,
          smul_neg]
        abel
      have h_apply := congrArg (PowerSeries.subst Z') h_resc_exp
      rw [PowerSeries.subst_comp_subst_apply hY's hZ's, hY'Z', PowerSeries.X_subst,
        expSubst, rescale_subst (by
          simp [constantCoeff_rescale, C.constantCoeff_negLogTheta]),
        PowerSeries.subst_comp_subst_apply
          (PowerSeries.HasSubst.of_constantCoeff_zero' (by
            simp [constantCoeff_rescale, C.constantCoeff_negLogTheta])) hZ's] at h_apply
      change expSubst (PowerSeries.subst Z' (PowerSeries.rescale ϖ₀
        (ζ ^ (p + 1) • C.negLogTheta - PowerSeries.rescale ζ C.negLogTheta))) = _ at h_apply
      rw [h_arg] at h_apply
      refine h_apply.trans ?_
      ext n
      simp [V_1, coeff_seriesToCp, PowerSeries.coeff_rescale, ϖ]
    have h_log := congrArg PowerSeries.logOf hsub_V
    rw [logOf_expSubst (by
      rw [map_sub, constantCoeff_rescale, PowerSeries.constantCoeff_smul,
        PowerSeries.logOf, constantCoeff_subst_eq (by simp [hFc_1_const]),
        PowerSeries.constantCoeff_log, smul_zero, sub_self])] at h_log
    exact eq_add_of_sub_eq' h_log
  exact ⟨ϖ, E_fp, Nl_1, H_T, Y', Fc_1, hϖ₀_norm, hE_lt2, rfl, hNl_1_0, hNl_1_1, hNl_1_eqv,
    hY'0, hY'1, hY'_rec, hFc_1_const, hFc_1_subst_Y', hFmul_1, hFsim_1⟩

/-- **Non-trivial geometric instantiation of `ERH.CMFieldPatternInputs` on a real CM elliptic curve
`C : CMLattice d` (`C.θ`):**
for ANY degree-2 CM field `E`, ANY prime `d ≡ 7 mod 8`, ANY `C : CMLattice d`, and ANY inert prime
`p` (`chiK d p = -1`, unramified and self-conjugate in `E`), constructs an honest term of
`ERH.CMFieldPatternInputs E p` directly from `C.formalParam`, `C.exists_rescale_piPrime_formalParam_eq`,
`C.exists_rescale_theta_eq_pow_mul_one_add_smul`, and `C.expSubst_rescale_sub_mem_of_pow_eq_one`. -/
private theorem nonempty_cmLatticePatternInputs {E : Type} [Field E] [CMType E]
    (hE2 : Module.finrank ℚ E = 2) {d p : ℕ} [PrimeSevenModEight d] [hp : Fact p.Prime]
    [PadicPlace p] (C : CMLattice d) (hp_inert : chiK d p = -1)
    (h_unram : ∀ w : FinPlace E, (p : 𝓞 E) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1)
    (h_inert_E : ∀ w : FinPlace E, (p : 𝓞 E) ∈ w.asIdeal → star w = w) :
    Nonempty (CMFieldPatternInputs E p h_unram
      (by
        have h2 := hp.out.two_le
        have hne2 := ne_two_of_chiK_ne_one (d := d) (by rw [hp_inert]; norm_num)
        omega)
      (cmLatticeFrame E hE2 C)) := by
  have hp_ns : chiK d p ≠ 1 := by rw [hp_inert]; norm_num
  have hp3 : 3 ≤ p := by
    have h2 := hp.out.two_le
    have hne2 := ne_two_of_chiK_ne_one (d := d) hp_ns
    omega
  have hpd : p ≠ d := by
    rintro rfl
    have := chiK_eq_zero_of_ramified (d := p) rfl
    rw [hp_inert] at this
    norm_num at this
  have hq_eq : primeNorm d p = p ^ 2 := by rw [primeNorm, ite_eq_left hp_inert]
  let hU_inf : Unique (InfinitePlace E) :=
    (Fintype.card_eq_one_iff_nonempty_unique.1 (by
      have h := New.finrank_eq_two_mul_card_infinitePlace E
      dsimp only [Core.numInfPlaces] at h
      rw [hE2] at h
      omega)).some
  have hSplit_empty : IsEmpty (CMSplitPair E p) := ⟨fun j ↦
    splitPairRep_star_ne j (h_inert_E (splitPairRep j) (splitPairRep_mem j))⟩
  let W := cmFieldTorusWord E p h_unram
  have hcard_pos : Fintype.card (TorusPos W.m W.h) = 2 := by
    rw [← Fintype.card_congr (cmFieldTorusEquiv E p h_unram), NumberField.Embeddings.card E ℂ, hE2]
  have hcard_sum : ∑ i : CMInertPlace E p, 2 * W.m i = 2 := by
    have h := hcard_pos
    simp only [TorusPos, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin,
      Fintype.card_prod, Fintype.card_bool, Fintype.sum_empty, add_zero] at h
    exact h
  have hI_card_eq_one : Fintype.card (CMInertPlace E p) = 1 := by
    have hge : 2 * Fintype.card (CMInertPlace E p) ≤ ∑ i : CMInertPlace E p, 2 * W.m i := by
      calc 2 * Fintype.card (CMInertPlace E p) = ∑ _i : CMInertPlace E p, 2 := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
        _ ≤ ∑ i : CMInertPlace E p, 2 * W.m i := Finset.sum_le_sum fun i _ ↦ by
            have := W.hm i; omega
    have hpos : 0 < Fintype.card (CMInertPlace E p) := by
      by_contra h0
      have h0' : Fintype.card (CMInertPlace E p) = 0 := by omega
      have hEmp : IsEmpty (CMInertPlace E p) := Fintype.card_eq_zero_iff.1 h0'
      have hsum0 : ∑ i : CMInertPlace E p, 2 * W.m i = 0 := Fintype.sum_empty _
      omega
    omega
  let hU_inert : Unique (CMInertPlace E p) :=
    (Fintype.card_eq_one_iff_nonempty_unique.1 hI_card_eq_one).some
  have hm_one : ∀ i : CMInertPlace E p, W.m i = 1 := fun i ↦ by
    have h1 := hcard_sum
    rw [Fintype.sum_unique] at h1
    rw [Unique.eq_default i]
    omega
  have hTorus_weight_spec (γ : cmSimilitudeTorus E p h_unram) (τ : InfinitePlace E) :
      (cmTorusWeight E p h_unram τ γ) ^ (p ^ 2 - 1) = 1 ∧
        cmTorusNorm E p h_unram γ = (cmTorusWeight E p h_unram τ γ) ^ (p + 1) := by
    let eMark := cmFieldTorus_markEquiv E p h_unram
    let r := eMark.symm τ
    rcases hr : r with ⟨⟨i, x⟩ | ⟨j, x, o⟩, hr_m⟩
    · have hi : i = default := Unique.eq_default i
      subst hi
      have hmi : W.m default = 1 := hm_one default
      let u_i : (CMResFieldInert E p default)ˣ := γ.1.1 default
      let ζ₀ : ℂ_[p]ˣ := teichmullerInert E p h_unram default u_i
      have hcardI : Fintype.card (CMResFieldInert E p default) = p ^ 2 := by
        have h1 := @card_resField_inert E _ _ p _ _ h_unram default (instFintypeCMResFieldInert default)
        change @Fintype.card (ResField (default : CMInertPlace E p).1)
          (instFintypeCMResFieldInert default) = p ^ 2
        simpa [W, hmi] using h1
      have hζ₀_pow : ζ₀ ^ (p ^ 2 - 1) = 1 := by
        have hu_pow : u_i ^ (p ^ 2 - 1) = 1 := by
          have hc : Fintype.card (CMResFieldInert E p default)ˣ = p ^ 2 - 1 := by
            rw [Fintype.card_units, hcardI]
          rw [← hc]
          exact pow_card_eq_one
        rw [← map_pow, hu_pow, map_one]
      have hζ₀_norm : ζ₀ ^ (p + 1) = cmTorusNorm E p h_unram γ := by
        have htor : u_i ^ (p ^ W.m default + 1) =
            Units.map (algebraMap (ZMod p) (CMResFieldInert E p default) : ZMod p →* _) γ.1.2.2 :=
          γ.2.1 default
        rw [hmi, pow_one] at htor
        change (teichmullerInert E p h_unram default u_i) ^ (p + 1) = teichmullerZMod p γ.1.2.2
        rw [← map_pow, htor, teichmullerInert_algebraMap_zmod]
      have hw_eq : cmTorusWeight E p h_unram τ γ = ζ₀ ^ p ^ x.1 := by
        unfold cmTorusWeight
        change (markData W.bZ' _ _ _ (W.markEquiv r) : cmSimilitudeTorus E p h_unram →* ℂ_[p]ˣ) γ = _
        rw [hr]
        rfl
      rw [hw_eq]
      refine ⟨by rw [← pow_mul, mul_comm, pow_mul, hζ₀_pow, one_pow], ?_⟩
      rw [← pow_mul, mul_comm (p ^ x.1), pow_mul, hζ₀_norm]
      have hnorm_p : cmTorusNorm E p h_unram γ ^ p = cmTorusNorm E p h_unram γ := by
        change teichmullerZMod p γ.1.2.2 ^ p = teichmullerZMod p γ.1.2.2
        have hzp : γ.1.2.2 ^ p = γ.1.2.2 := by
          calc γ.1.2.2 ^ p = γ.1.2.2 ^ (p - 1) * γ.1.2.2 := by
                rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]
            _ = γ.1.2.2 := by rw [ZMod.units_pow_card_sub_one_eq_one, one_mul]
        rw [← map_pow, hzp]
      have hiter (k : ℕ) : cmTorusNorm E p h_unram γ ^ p ^ k = cmTorusNorm E p h_unram γ := by
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ, pow_mul, ih, hnorm_p]
      exact (hiter x.1).symm
    · exact (hSplit_empty.false j).elim
  have hcm_g_eq_c (σ : E →+* ℂ) : (cmFieldWord E p).g σ = (cmFieldWord E p).c σ := by
    let e := cmFieldTorusEquiv E p h_unram
    obtain ⟨r, rfl⟩ := e.symm.surjective σ
    rw [← cmFieldTorusEquiv_symm_g E p h_unram, ← cmFieldTorusEquiv_symm_c E p h_unram]
    congr 1
    rcases r with ⟨i, x⟩ | ⟨j, x, o⟩
    · rw [TorusCMWord.g_inl, TorusCMWord.c_inl]
      refine congrArg Sum.inl (Sigma.ext rfl (heq_of_eq (Fin.ext ?_)))
      simp [show (cmFieldTorusWord E p h_unram).m i = 1 from hm_one i]
    · exact (hSplit_empty.false j).elim
  have hcm_g_iter (k : ℕ) (σ : E →+* ℂ) :
      (cmFieldWord E p).g^[k] σ = if Even k then σ else (cmFieldWord E p).c σ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, hcm_g_eq_c]
      by_cases hk : Even k
      · simp [hk, Nat.even_add_one]
      · simp [hk, Nat.even_add_one]
        exact (cmFieldWord E p).hc σ
  have hcm_radius (τ : InfinitePlace E) :
      (cmFieldWord E p).radius p ((cmFieldWord_markEquiv E p).symm τ) = varpiValuation d p := by
    have hp1 : (1 : ℝ) < p := mod_cast hp.out.one_lt
    have h_inv_sq_lt : ((p : ℝ) ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hp1 two_ne_zero)
    have h_val : varpiValuation d p = 1 / ((p : ℝ) ^ 2 - 1) := by
      rw [varpiValuation, piPrimeValuation, ite_eq_right hpd, hq_eq]
      push_cast
      rfl
    rw [h_val, NativeCMWord.radius]
    let f : ℕ → ℝ := fun j ↦
      if 0 < j ∧ (cmFieldWord E p).mark ((cmFieldWord E p).g^[j] ((cmFieldWord_markEquiv E p).symm τ).1)
      then (p : ℝ)⁻¹ ^ j else 0
    change ∑' j : ℕ, f j = 1 / ((p : ℝ) ^ 2 - 1)
    have hf_eq (j : ℕ) : f j = if 0 < j ∧ Even j then (p : ℝ)⁻¹ ^ j else 0 := by
      dsimp only [f]
      rw [hcm_g_iter]
      have hm1 : (cmFieldWord E p).mark ((cmFieldWord_markEquiv E p).symm τ).1 :=
        ((cmFieldWord_markEquiv E p).symm τ).2
      have hm0 : ¬ (cmFieldWord E p).mark ((cmFieldWord E p).c ((cmFieldWord_markEquiv E p).symm τ).1) :=
        mt ((cmFieldWord E p).cm _).1 (not_not.2 hm1)
      by_cases hj : 0 < j <;> by_cases he : Even j <;> simp [hj, he, hm1, hm0]
    simp_rw [hf_eq]
    have hinj : Function.Injective (fun k : ℕ ↦ 2 * (k + 1)) := fun a b h ↦ by dsimp only at h; omega
    have hsupp : Function.support (fun j : ℕ ↦ if 0 < j ∧ Even j then (p : ℝ)⁻¹ ^ j else 0) ⊆
        Set.range (fun k : ℕ ↦ 2 * (k + 1)) := by
      intro j hj
      have hcond : 0 < j ∧ Even j := by
        by_contra h; exact hj (by simp [h])
      obtain ⟨k, hk⟩ := hcond.2
      exact ⟨k - 1, by dsimp only; omega⟩
    rw [← hinj.tsum_eq hsupp]
    have hterm (k : ℕ) :
        (if 0 < 2 * (k + 1) ∧ Even (2 * (k + 1)) then (p : ℝ)⁻¹ ^ (2 * (k + 1)) else 0) =
          ((p : ℝ) ^ 2)⁻¹ * (((p : ℝ) ^ 2)⁻¹) ^ k := by
      rw [ite_eq_left ⟨by omega, even_two_mul _⟩, mul_add, mul_one, pow_add, pow_mul, inv_pow,
        inv_pow, mul_comm]
    simp_rw [hterm, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) h_inv_sq_lt]
    have hp2_ne : (p : ℝ) ^ 2 ≠ 0 := by positivity
    have hsub_ne : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
    field_simp [hp2_ne, hsub_ne]
  have hcm_predExp (τ : InfinitePlace E) :
      (cmFieldWord E p).predExp ((cmFieldWord_markEquiv E p).symm τ) = 2 := by
    let r := (cmFieldWord_markEquiv E p).symm τ
    have hgsymm (σ : E →+* ℂ) : (cmFieldWord E p).g.symm σ = (cmFieldWord E p).c σ := by
      apply (cmFieldWord E p).g.injective
      rw [Equiv.apply_symm_apply, hcm_g_eq_c, (cmFieldWord E p).hc]
    have h0 : ¬ (cmFieldWord E p).mark ((cmFieldWord E p).g.symm^[0] ((cmFieldWord E p).g.symm r.1)) := by
      rw [Function.iterate_zero, id_eq, hgsymm]
      exact mt ((cmFieldWord E p).cm r.1).1 (not_not.2 r.2)
    have h1 : (cmFieldWord E p).mark ((cmFieldWord E p).g.symm^[1] ((cmFieldWord E p).g.symm r.1)) := by
      rw [Function.iterate_one, hgsymm, hgsymm, (cmFieldWord E p).hc]
      exact r.2
    exact ((cmFieldWord E p).predExp_eq_iff r 1).2 ⟨h1, fun k hk ↦ by
      obtain rfl : k = 0 := by omega
      exact h0⟩
  obtain ⟨ϖ, E_fp, Nl_1, H_T, Y', Fc_1, hϖ₀_norm, hE_lt2, hNl_def, hNl_1_0, hNl_1_1, hNl_1_eqv,
    hY'0, hY'1, hY'_rec, hFc_1_const, hFc_1_subst_Y', hFmul_1, hFsim_1⟩ :=
    exists_cmLattice_univariate_cartier_data C hp_inert
  -- Lift all 1-variable constructions cleanly to `MvPowerSeries (InfinitePlace E)` via `uniEquivMv`
  refine ⟨
    { t := fun _ ↦ ϖ
      ht_norm := fun τ ↦ by rw [hcm_radius τ]; exact hϖ₀_norm
      Fc := uniEquivMv Fc_1
      hFc1 := by rw [uniEquivMv_constantCoeff, hFc_1_const]
      Nl := fun _ ↦ uniEquivMv Nl_1
      hNl := fun τ ↦ ⟨uniEquivMv E_fp,
        fun e he ↦ by
          have hdeg : e default = e.degree := by
            rw [Finsupp.degree_eq_sum, Fintype.sum_unique]
          rw [uniEquivMv_coeff]
          exact hE_lt2 (e default) (hdeg.trans_lt he),
        by
          rw [hcm_predExp τ, Unique.eq_default (cmFieldWord_markEquiv E p _),
            ← uniEquivMv_X, ← map_pow, ← map_neg, ← uniEquivMv_smul, ← map_add, ← hNl_def]⟩
      hNeq := fun γ τ ↦ by
        obtain ⟨hζ, _⟩ := hTorus_weight_spec γ default
        have hfn : (fun σ : InfinitePlace E ↦ (cmTorusWeight E p h_unram σ γ : ℂ_[p])) =
            fun _ ↦ (cmTorusWeight E p h_unram default γ : ℂ_[p]) :=
          funext fun σ ↦ by rw [Unique.eq_default σ]
        rw [hfn, Unique.eq_default τ, uniEquivMv_seriesToCp, uniEquivMv_rescale, ← uniEquivMv_smul]
        exact congrArg uniEquivMv (hNl_1_eqv _ (by
          rw [← Units.val_pow_eq_pow_val, hζ, Units.val_one]))
      hu_eq := fun Yc hYc0 hYc1 hYc_rec ↦ by
        let _ : Unique (InfinitePlace E × Unit) :=
          ⟨⟨(default, ())⟩, fun ⟨a, b⟩ ↦ Prod.ext (Unique.eq_default a) (Subsingleton.elim b ())⟩
        let y : PowerSeries ℂ_[p] := uniEquivMv.symm (Yc default)
        have hy_eq : Yc = fun _ ↦ uniEquivMv y := funext fun τ ↦ by
          rw [Unique.eq_default τ, RingEquiv.apply_symm_apply]
        have hy0 : PowerSeries.constantCoeff y = 0 := by
          have := hYc0 default; rwa [hy_eq, uniEquivMv_constantCoeff] at this
        have hy1 : PowerSeries.coeff 1 y = 1 := by
          have := hYc1 default (Finsupp.single default 1) (by simp)
          rw [hy_eq, uniEquivMv_coeff, Finsupp.single_eq_same, MvPowerSeries.coeff_X,
            ite_eq_left rfl] at this
          exact this
        have hy_rec : PowerSeries.rescale (p : ℂ_[p]) y =
            (p : ℂ_[p]) • (y + PowerSeries.subst y (seriesToCp Nl_1)) := by
          have hr := hYc_rec default
          rw [hy_eq, uniEquivMv_rescale, uniEquivMv_seriesToCp, uniEquivMv_subst _ _ hy0,
            ← map_add, ← uniEquivMv_smul] at hr
          exact uniEquivMv.injective hr
        have hy_eq_Y' : y = Y' :=
          coeff_subst_unique_of_X_sq_dvd hNl_1_0 hNl_1_1 hy0 hY'0 hy1 hY'1 hy_rec hY'_rec
        rw [hy_eq, hy_eq_Y', uniEquivMv_subst _ _ hY'0, hFc_1_subst_Y']
        change (uniEquivMv (α := InfinitePlace E × Unit) (taylorVia ιₚ C.θ)).rescale
            (fun _ : InfinitePlace E × Unit ↦ (ϖ : ℂ_[p])) =
          rename (Equiv.prodPUnit (InfinitePlace E)).symm
            (uniEquivMv (α := InfinitePlace E) (PowerSeries.rescale (ϖ : ℂ_[p]) (taylorVia ιₚ C.θ)))
        rw [uniEquivMv_rescale]
        ext d
        rw [coeff_rename_equiv, comapDomain_equiv_eq_embDomain_symm, Equiv.symm_symm]
        have hd_eq : (Finsupp.embDomain (Equiv.prodPUnit (InfinitePlace E)).toEmbedding d) default =
            d default := by
          induction d using Finsupp.induction_linear with
          | zero => simp
          | add a b ha hb => simp only [Finsupp.embDomain_add, Finsupp.add_apply, ha, hb]
          | single x k =>
            rw [Finsupp.embDomain_single, Finsupp.single_apply, Finsupp.single_apply,
              ite_eq_left (Unique.eq_default _), ite_eq_left (Unique.eq_default _)]
        rw [uniEquivMv_coeff, uniEquivMv_coeff, hd_eq]
      hFmul := ⟨1, uniEquivMv H_T, by
        have hXN0 : PowerSeries.constantCoeff (seriesToCp (PowerSeries.X + Nl_1)) = 0 := by
          rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_add, map_add]
          simp [hNl_1_0, constantCoeff_seriesToCp]
        have hfn : (fun τ : InfinitePlace E ↦ seriesToCp (X τ + uniEquivMv (α := InfinitePlace E) Nl_1)) =
            fun _ ↦ uniEquivMv (seriesToCp (PowerSeries.X + Nl_1)) := funext fun τ ↦ by
          rw [Unique.eq_default τ, ← uniEquivMv_X, ← map_add, uniEquivMv_seriesToCp]
        have hU_eq : (1 : MvPowerSeries (InfinitePlace E) (valRingCp p)) ^ p +
            (p : valRingCp p) • uniEquivMv (α := InfinitePlace E) H_T =
            uniEquivMv (α := InfinitePlace E) (1 + (p : valRingCp p) • H_T) := by
          rw [one_pow, ← map_one (uniEquivMv (α := InfinitePlace E)), ← uniEquivMv_smul, ← map_add]
        rw [uniEquivMv_rescale, hfn, uniEquivMv_subst _ _ hXN0, hFmul_1, map_mul, map_pow,
          hU_eq, ← uniEquivMv_rescale, ← uniEquivMv_seriesToCp]⟩
      hFsim := fun γ ↦ by
        obtain ⟨hζ, hnorm⟩ := hTorus_weight_spec γ default
        obtain ⟨V_1, hV_1, hV_eq⟩ := hFsim_1 (cmTorusWeight E p h_unram default γ : ℂ_[p])
          (by rw [← Units.val_pow_eq_pow_val, hζ, Units.val_one])
        refine ⟨uniEquivMv V_1, by rw [uniEquivMv_constantCoeff, hV_1], ?_⟩
        have hfn : (fun τ : InfinitePlace E ↦ (cmTorusWeight E p h_unram τ γ : ℂ_[p])) =
            fun _ ↦ (cmTorusWeight E p h_unram default γ : ℂ_[p]) :=
          funext fun τ ↦ by rw [Unique.eq_default τ]
        rw [hfn, uniEquivMv_mvLogOf Fc_1 hFc_1_const, uniEquivMv_rescale, hV_eq, map_add,
          uniEquivMv_smul, uniEquivMv_seriesToCp,
          ← uniEquivMv_mvLogOf Fc_1 hFc_1_const,
          ← uniEquivMv_mvLogOf (seriesToCp V_1) (by rw [constantCoeff_seriesToCp, hV_1]; rfl),
          hnorm, Units.val_pow_eq_pow_val] }⟩

/-- Canonical `CMType` structure on `QuadField d = ℚ(√-d)` (`d ≡ 7 mod 8`). -/
noncomputable local instance instCMTypeQuadField (d : ℕ) [PrimeSevenModEight d] :
    CMType (QuadField d) where

/-- Every inert prime `p` (`chiK d p = -1`) is unramified in `QuadField d = ℚ(√-d)`. -/
theorem quadField_ramificationIdx_eq_one_of_inert {d p : ℕ} [PrimeSevenModEight d]
    [hp : Fact p.Prime] (hp_inert : chiK d p = -1) :
    ∀ w : FinPlace (QuadField d),
      (p : 𝓞 (QuadField d)) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1 := by
  intro w hw
  have hq_ne : w.q ≠ p := (QuadField.q_eq_iff_chiK_ne_neg_one w hw).not.2 (not_not.2 hp_inert)
  obtain ⟨h_span, hq2⟩ | ⟨_, _, hqp, _⟩ := QuadField.span_eq_or_exists_span_eq_mul w hw
  · have hmult := New.ramificationIdx_eq_multiplicity_natCast hw
    rw [h_span] at hmult
    have hndvd : ¬ w.asIdeal ^ (1 + 1) ∣ w.asIdeal := by
      intro hd
      have hp_pos : 0 < p := hp.out.pos
      have hle : Ideal.absNorm (w.asIdeal ^ 2) ≤ Ideal.absNorm w.asIdeal :=
        Nat.le_of_dvd (by change 0 < w.q; rw [hq2]; positivity)
          (Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hd))
      rw [map_pow] at hle
      change w.q ^ 2 ≤ w.q at hle
      rw [hq2] at hle
      have hp2 : 4 ≤ p ^ 2 := by nlinarith [hp.out.two_le]
      nlinarith
    exact hmult.trans (multiplicity_eq_of_dvd_of_not_dvd (by rw [pow_one]) hndvd)
  · exact absurd hqp hq_ne

private theorem quadField_star_eq_self_of_inert {d p : ℕ} [PrimeSevenModEight d]
    [hp : Fact p.Prime] (hp_inert : chiK d p = -1) :
    ∀ w : FinPlace (QuadField d), (p : 𝓞 (QuadField d)) ∈ w.asIdeal → star w = w := by
  intro w hw
  have hq_ne : w.q ≠ p := (QuadField.q_eq_iff_chiK_ne_neg_one w hw).not.2 (not_not.2 hp_inert)
  obtain ⟨J, hall, ⟨rfl, _⟩ | ⟨hqp, _, _⟩⟩ := QuadField.prime_inert_or_eq_mul w hw
  · have hstar : (p : 𝓞 (QuadField d)) ∈ (star w).asIdeal :=
      mem_star_place.2 (by simpa using hw)
    exact ((hall (star w)).1 hstar).elim id id
  · exact absurd hqp hq_ne

/-- **Real CM elliptic-curve instantiation of `ERH.CMFieldPatternInputs` on `QuadField d`
(1 hypothesis: `hp_inert : chiK d p = -1`):** discharges `finrank = 2`, unramifiedness, and
self-conjugacy automatically on the canonical CM field `QuadField d = ℚ(√-d)` of `C : CMLattice d`. -/
noncomputable def cmLatticePatternInputs {d p : ℕ} [PrimeSevenModEight d] [hp : Fact p.Prime]
    [PadicPlace p] (C : CMLattice d) (hp_inert : chiK d p = -1) :
    CMFieldPatternInputs (QuadField d) p (quadField_ramificationIdx_eq_one_of_inert hp_inert)
      (by
        have h2 := hp.out.two_le
        have hne2 := ne_two_of_chiK_ne_one (d := d) (by rw [hp_inert]; norm_num)
        omega)
      (cmLatticeFrame (QuadField d) (QuadField.finrank_eq_two d) C) :=
  Classical.choice (nonempty_cmLatticePatternInputs (QuadField.finrank_eq_two d) C hp_inert
    (quadField_ramificationIdx_eq_one_of_inert hp_inert)
    (quadField_star_eq_self_of_inert hp_inert))

/-- **Non-trivial geometric discharge of `ERH.PatternCountContract` for a real CM elliptic curve
`C : CMLattice d` (`C.θ`) on its canonical CM field `QuadField d` (1 hypothesis: `hp_inert`):**
routes directly through `ERH.patternCountContract_of_cmFieldInputs` and `ERH.cmLatticePatternInputs`
(exercising the entire PR `#1258` Frobenius-orbit, canonical Teichmüller torus, `CarryWeight`, and
formal-parameter engine on a genuine CM theta function with ZERO extra hypotheses beyond
`chiK d p = -1`). -/
theorem patternCountContract_cmLattice {d p : ℕ} [PrimeSevenModEight d] [hp : Fact p.Prime]
    [PadicPlace p] (C : CMLattice d) (hp_inert : chiK d p = -1) :
    ERH.PatternCountContract (Φ := InfinitePlace (QuadField d)) (n := Unit) (n' := Unit)
      (fun τ : InfinitePlace (QuadField d) ↦
        (cmFieldWord (QuadField d) p).exitTimes ((cmFieldWord_markEquiv (QuadField d) p).symm τ))
      (fun e (τ : InfinitePlace (QuadField d)) ↦
        cmFieldWord_markEquiv (QuadField d) p
          ((cmFieldWord (QuadField d) p).partner e ((cmFieldWord_markEquiv (QuadField d) p).symm τ)))
      1
      {MvPowerSeries.rename
        ((Equiv.refl (InfinitePlace (QuadField d))).prodCongr (Equiv.prodPUnit Unit).symm)
        (cmLatticeFrame (QuadField d) (QuadField.finrank_eq_two d) C)} := by
  let G := cmLatticePatternInputs C hp_inert
  let eU : InfinitePlace (QuadField d) × Unit ≃ InfinitePlace (QuadField d) × Unit × Unit :=
    (Equiv.refl (InfinitePlace (QuadField d))).prodCongr (Equiv.prodPUnit Unit).symm
  have hFrame : TranslatedCommonFrame p (cmLatticeFrame (QuadField d) (QuadField.finrank_eq_two d) C)
      (fun τ : InfinitePlace (QuadField d) ↦ (G.t τ : ℂ_[p]))
      {MvPowerSeries.rename eU (cmLatticeFrame (QuadField d) (QuadField.finrank_eq_two d) C)} :=
    { s_scale := fun _ ↦ 1
      hs_unit := fun _ ↦ norm_one
      h_rep := by
        rintro _ rfl
        refine ⟨1, 1, ⟨1, by simp⟩, ?_⟩
        have hresc : rescale (fun _ : InfinitePlace (QuadField d) × Unit × Unit ↦ (1 : ℂ_[p]))
            (rename eU (cmLatticeFrame (QuadField d) (QuadField.finrank_eq_two d) C)) =
            rename eU (cmLatticeFrame (QuadField d) (QuadField.finrank_eq_two d) C) := by
          ext d; simp [MvPowerSeries.coeff_rescale]
        let _ : Unique (Unit × Unit) :=
          ⟨⟨((), ())⟩, fun ⟨a, b⟩ ↦ Prod.ext (Subsingleton.elim a ()) (Subsingleton.elim b ())⟩
        rw [hresc, pow_one, mul_one, Fintype.prod_unique]
        exact rename_eq_subst_X eU (cmLatticeFrame (QuadField d) (QuadField.finrank_eq_two d) C) }
  exact patternCountContract_of_cmFieldInputs (QuadField d) p
    (quadField_ramificationIdx_eq_one_of_inert hp_inert) G hFrame

end CMLatticeInstantiation

/-! ## 7. Direct `ERH.ThetaModel` → `ERH.WeightedSchurDivisibility` Consumer on `P.standardData` -/

section ThetaModelConsumer

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
  (P : Parameters kBase)

/-- Every prime `p` with `p ∤ P.q₁ s` is odd (`3 ≤ p`, since `2 ∣ P.q₀ ∣ P.q₁ s`). -/
theorem three_le_of_not_dvd_q₁ {s p : ℕ} [hp : Fact p.Prime] (hp_q1 : ¬p ∣ P.q₁ s) : 3 ≤ p := by
  have h2 : p ≠ 2 := fun h ↦ hp_q1 (h ▸ P.two_dvd_q₀.mul_right _)
  have := hp.out.two_le
  omega

/-- Every prime `p` with `p ∤ P.q₁ s` does not divide `NumberField.discr kBase`
(since `discrRad kBase ∣ P.q₀ ∣ P.q₁ s`). -/
theorem not_dvd_discr_of_not_dvd_q₁ {s p : ℕ} [hp : Fact p.Prime] (hp_q1 : ¬p ∣ P.q₁ s) :
    ¬(p : ℤ) ∣ NumberField.discr kBase :=
  fun hdvd ↦ hp_q1 (((prime_dvd_discrRad_iff kBase hp.out).2 hdvd).trans P.discrRad_dvd_q₀ |>.mul_right _)

/-- Every prime `p` with `p ∤ P.q₁ s`, `p ∤ discr kBase`, and `p ≠ P.d` is unramified in
`P.E s = P.F(ζ_{q₁})`: every finite place `w` of `P.E s` above `p` has `ramificationIdx ℤ = 1`. -/
theorem ramificationIdx_eq_one_E_of_not_dvd {s p : ℕ} [hp : Fact p.Prime]
    (hp_q1 : ¬p ∣ P.q₁ s) (hp_discr : ¬(p : ℤ) ∣ NumberField.discr kBase) (hp_d : p ≠ P.d)
    (w : FinPlace (P.E s)) (hw : (p : 𝓞 (P.E s)) ∈ w.asIdeal) :
    w.asIdeal.ramificationIdx ℤ = 1 := by
  have hF_discr : ¬(p : ℤ) ∣ NumberField.discr P.F := P.not_dvd_discr_F hp.out hp_discr hp_d
  let wF : Ideal (𝓞 P.F) := w.asIdeal.under (𝓞 P.F)
  have hwF_prime : wF.IsPrime := Ideal.IsPrime.under (𝓞 P.F) w.asIdeal
  have hwF_ne_bot : wF ≠ ⊥ := by
    intro hbot
    have hpF : (p : 𝓞 P.F) ∈ wF := by
      change algebraMap (𝓞 P.F) (𝓞 (P.E s)) (p : 𝓞 P.F) ∈ w.asIdeal
      simpa using hw
    rw [hbot, Ideal.mem_bot] at hpF
    exact hp.out.ne_zero (Nat.cast_injective hpF)
  have hwF_lies : w.asIdeal.LiesOver wF := ⟨rfl⟩
  have h_eF : wF.ramificationIdx ℤ = 1 := by
    let vF : FinPlace P.F := ⟨wF, hwF_prime, hwF_ne_bot⟩
    have hvF_mem : (p : 𝓞 P.F) ∈ vF.asIdeal := by
      change algebraMap (𝓞 P.F) (𝓞 (P.E s)) (p : 𝓞 P.F) ∈ w.asIdeal
      simpa using hw
    exact ramificationIdx_eq_one_of_not_dvd_discr hF_discr hvF_mem
  have h_eEF : w.asIdeal.ramificationIdx (𝓞 P.F) = 1 := by
    have hq_pos : 0 < P.q₁ s := NeZero.pos (P.q₁ s)
    have hζ_pow : (P.ζ s) ^ P.q₁ s = 1 := (P.isPrimitiveRoot_zeta (s := s)).pow_eq_one
    have hζ_int : IsIntegral ℤ (P.ζ s) := IsIntegral.of_pow hq_pos (hζ_pow ▸ isIntegral_one)
    let ζO : 𝓞 (P.E s) := ⟨P.ζ s, hζ_int⟩
    have hζO_pow : ζO ^ P.q₁ s = 1 := RingOfIntegers.ext hζ_pow
    have hgen : Algebra.adjoin P.F ({(ζO : P.E s)} : Set (P.E s)) = ⊤ :=
      IsCyclotomicExtension.adjoin_primitive_root_eq_top (P.isPrimitiveRoot_zeta (s := s))
    have hdiff : ((P.q₁ s : ℕ) : 𝓞 (P.E s)) ∈ differentIdeal (𝓞 P.F) (𝓞 (P.E s)) := by
      have h_mem := aeval_derivative_mem_differentIdeal (𝓞 P.F) P.F (P.E s) ζO hgen
      have hint : IsIntegral (𝓞 P.F) ζO := Algebra.IsIntegral.isIntegral ζO
      have h_root : Polynomial.aeval ζO (Polynomial.X ^ P.q₁ s - 1 : Polynomial (𝓞 P.F)) = 0 := by
        simp [hζO_pow]
      obtain ⟨h, hh⟩ := minpoly.isIntegrallyClosed_dvd hint h_root
      have hder := congrArg (fun f : Polynomial (𝓞 P.F) ↦ Polynomial.aeval ζO (Polynomial.derivative f)) hh
      simp only [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_one,
        sub_zero, Polynomial.derivative_mul, map_add, map_mul, minpoly.aeval, zero_mul, add_zero,
        map_natCast, map_pow, Polynomial.aeval_X] at hder
      have h_one : ζO ^ (P.q₁ s - 1) * ζO = 1 := by
        rw [← pow_succ, Nat.sub_add_cancel hq_pos, hζO_pow]
      have h_eq : ((P.q₁ s : ℕ) : 𝓞 (P.E s)) =
          Polynomial.aeval ζO (Polynomial.derivative (minpoly (𝓞 P.F) ζO)) *
            (Polynomial.aeval ζO h * ζO) := by
        calc ((P.q₁ s : ℕ) : 𝓞 (P.E s))
            = ((P.q₁ s : ℕ) : 𝓞 (P.E s)) * ζO ^ (P.q₁ s - 1) * ζO := by
              rw [mul_assoc, h_one, mul_one]
          _ = Polynomial.aeval ζO (Polynomial.derivative (minpoly (𝓞 P.F) ζO)) *
                Polynomial.aeval ζO h * ζO := by rw [hder]
          _ = _ := by ring
      rw [h_eq]
      exact Ideal.mul_mem_right _ _ h_mem
    have hq_notMem : ((P.q₁ s : ℕ) : 𝓞 (P.E s)) ∉ w.asIdeal := by
      intro hq_mem
      have hcop : IsCoprime (p : ℤ) (P.q₁ s : ℤ) :=
        Int.isCoprime_iff_gcd_eq_one.2 (by
          rw [Int.gcd_natCast_natCast]
          exact hp.out.coprime_iff_not_dvd.2 hp_q1)
      obtain ⟨a, b, hab⟩ := hcop
      have h1 : (1 : 𝓞 (P.E s)) ∈ w.asIdeal := by
        have hcast : (a : 𝓞 (P.E s)) * (p : 𝓞 (P.E s)) + (b : 𝓞 (P.E s)) * (P.q₁ s : 𝓞 (P.E s)) = 1 := by
          exact_mod_cast hab
        rw [← hcast]
        exact w.asIdeal.add_mem (w.asIdeal.mul_mem_left _ hw) (w.asIdeal.mul_mem_left _ hq_mem)
      exact w.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem w.asIdeal h1 isUnit_one)
    have h_unram : Algebra.IsUnramifiedAt (𝓞 P.F) w.asIdeal :=
      not_dvd_differentIdeal_iff.1 fun h ↦ hq_notMem (Ideal.dvd_iff_le.1 h hdiff)
    exact Ideal.ramificationIdx_eq_one w.asIdeal (𝓞 P.F)
  rw [Ideal.ramificationIdx_tower (R := ℤ) wF w.asIdeal, h_eF, h_eEF, one_mul]

/-- Every prime `p` with `p ∤ P.q₁ s` and `p ≠ P.d` is unramified in `P.E s = P.F(ζ_{q₁})`
(deriving `p ∤ discr kBase` automatically from `discrRad kBase ∣ P.q₀ ∣ P.q₁ s`). -/
theorem ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d {s p : ℕ} [hp : Fact p.Prime]
    (hp_q1 : ¬p ∣ P.q₁ s) (hp_d : p ≠ P.d)
    (w : FinPlace (P.E s)) (hw : (p : 𝓞 (P.E s)) ∈ w.asIdeal) :
    w.asIdeal.ramificationIdx ℤ = 1 :=
  ramificationIdx_eq_one_E_of_not_dvd P hp_q1 (not_dvd_discr_of_not_dvd_q₁ P hp_q1) hp_d w hw

private lemma quadChar_ne_zero_of_ne_d {s p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    (hp_d : p ≠ P.d) (τ : P.Φ s) :
    P.quadChar (primeBelow (P.placeRow s τ) (p := p)).asIdeal ≠ 0 := by
  intro h0
  have h_eq : (primeBelow (P.placeRow s τ) (p := p)).asIdeal = Ideal.span {P.δ} :=
    (P.quadChar_prime_eq_zero_iff _).1 h0
  have hq_mem : (p : 𝓞 kBase) ∈ Ideal.span {P.δ} :=
    h_eq ▸ natCast_mem_primeBelow (P.placeRow s τ)
  have h_le : Ideal.span {(p : 𝓞 kBase)} ≤ Ideal.span {P.δ} :=
    (Ideal.span_singleton_le_iff_mem _).2 hq_mem
  have h_norm := Ideal.absNorm_dvd_absNorm_of_le h_le
  change P.d ∣ Ideal.absNorm (Ideal.span {(p : 𝓞 kBase)}) at h_norm
  rw [Ideal.absNorm_span_singleton,
    show (p : 𝓞 kBase) = algebraMap ℤ (𝓞 kBase) (p : ℤ) by simp,
    Algebra.norm_algebraMap, Int.natAbs_pow, Int.natAbs_natCast] at h_norm
  have hdvd : P.d ∣ p := P.d_prime.dvd_of_dvd_pow h_norm
  exact hp_d ((Nat.prime_dvd_prime_iff_eq P.d_prime hp.out).1 hdvd).symm

/-- A unit reading of the radicand identifies the exits of this individual CM word, including
unramified marks at the distinguished prime. -/
theorem cmFieldWord_exitTimes_eq_frobExitSet_of_unit {s p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    (hp_q1 : ¬p ∣ P.q₁ s) (hp_discr : ¬(p : ℤ) ∣ NumberField.discr kBase)
    (τ : P.Φ s) (hnorm_rE : ‖ιₚ (Φ τ (P.rE s))‖ = 1) :
    (cmFieldWord (P.E s) p).exitTimes ((cmFieldWord_markEquiv (P.E s) p).symm τ) =
      P.frobExitSet s p τ := by
  ext e
  change (0 < e ∧ ¬ (cmFieldWord (P.E s) p).mark ((cmFieldWord (P.E s) p).g^[e] (Φ τ))) ↔
    P.IsConjugatePartner s p e τ
  let L := galoisClosureC (P.E s)
  let emb : P.E s →+* ℂ :=
    L.val.toRingHom.comp ((frobAtGal L ^ e).toRingHom.comp (toGaloisClosureC (P.E s) (Φ τ)).toRingHom)
  have hiter : (cmFieldWord (P.E s) p).g^[e] (Φ τ) = emb :=
    RingHom.ext fun x ↦ cmFrobPerm_iterate_apply (P.E s) p e (Φ τ) x
  rw [hiter]
  have him_ne : (emb (P.rE s)).im ≠ 0 := by
    have hsq : emb (P.rE s) ^ 2 = -emb (algebraMap kBase (P.E s) (P.δ : kBase)) := by
      rw [← map_pow, Parameters.rE, ← map_pow, P.rF_sq, map_neg, map_neg,
        ← IsScalarTower.algebraMap_apply kBase P.F (P.E s)]
    have hreal_pos : 0 < (emb (algebraMap kBase (P.E s) (P.δ : kBase))).re :=
      P.δ_totPos (emb.comp (algebraMap kBase (P.E s)))
    intro h0
    have hre_sq : (emb (P.rE s) ^ 2).re = (emb (P.rE s)).re ^ 2 := by
      rw [sq, Complex.mul_re, h0, mul_zero, sub_zero, sq]
    have hre_neg : (emb (P.rE s) ^ 2).re = -(emb (algebraMap kBase (P.E s) (P.δ : kBase))).re := by
      rw [hsq, Complex.neg_re]
    nlinarith [sq_nonneg (emb (P.rE s)).re, hreal_pos]
  have hmark_iff : (cmFieldWord (P.E s) p).mark emb ↔ 0 < (emb (P.rE s)).im := by
    constructor
    · intro hmark
      change emb = Φ (InfinitePlace.mk emb) at hmark
      rw [hmark]
      exact P.phi_rE_im_pos s (InfinitePlace.mk emb)
    · intro hpos
      exact P.embOfPlace_eq_of_mk_eq s rfl hpos
  rw [hmark_iff, Parameters.IsConjugatePartner]
  constructor
  · rintro ⟨-, hnot⟩
    refine ⟨hp_q1, hp_discr, .inr ⟨hnorm_rE, lt_of_le_of_ne (not_lt.1 hnot) him_ne⟩⟩
  · rintro ⟨-, -, ⟨-, hlt⟩ | ⟨-, him_neg⟩⟩
    · exact (ne_of_lt hlt hnorm_rE).elim
    · refine ⟨?_, not_lt.2 him_neg.le⟩
      rcases Nat.eq_zero_or_pos e with rfl | he_pos
      · have hpos0 : 0 < (L.val ((frobAtGal L ^ 0) (toGaloisClosureC (P.E s) (Φ τ) (P.rE s)))).im := by
          rw [pow_zero, AlgEquiv.one_apply]
          exact P.phi_rE_im_pos s τ
        linarith
      · exact he_pos

/-- Exact identification of the native CM-word exit set `(cmFieldWord (P.E s) p).exitTimes` with
`P.frobExitSet s p τ` at every unramified prime `p` (`p ∤ P.q₁ s`, `p ∤ discr kBase`, `p ≠ P.d`). -/
theorem cmFieldWord_exitTimes_eq_frobExitSet {s p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    (hp_q1 : ¬p ∣ P.q₁ s) (hp_discr : ¬(p : ℤ) ∣ NumberField.discr kBase) (hp_d : p ≠ P.d)
    (τ : P.Φ s) :
    (cmFieldWord (P.E s) p).exitTimes ((cmFieldWord_markEquiv (P.E s) p).symm τ) =
      P.frobExitSet s p τ := by
  exact cmFieldWord_exitTimes_eq_frobExitSet_of_unit P hp_q1 hp_discr τ
    ((P.norm_phi_rE_eq_one_iff_quadChar_ne_zero τ).2 (quadChar_ne_zero_of_ne_d P hp_d τ))

/-- The signed word partner at an exit agrees with the intrinsic partner at every mark
where the radicand is a unit. -/
theorem cmFieldWord_partner_eq_partner_of_unit {s p : ℕ} [hp : Fact p.Prime]
    [PadicPlace p] (τ : P.Φ s) (hunit : ‖ιₚ (Φ τ (P.rE s))‖ = 1) {e : ℕ} (he : e ∈ P.frobExitSet s p τ) :
    cmFieldWord_markEquiv (P.E s) p
        ((cmFieldWord (P.E s) p).partner e ((cmFieldWord_markEquiv (P.E s) p).symm τ)) =
      P.partner s p e τ := by
  have hcop : p.Coprime (P.q₁ s) := hp.out.coprime_iff_not_dvd.2 he.1
  have him_neg : ((galoisClosureC (P.E s)).val ((frobAtGal (galoisClosureC (P.E s)) ^ e)
      (toGaloisClosureC (P.E s) (Φ τ) (P.rE s)))).im < 0 := by
    rcases he.2.2 with ⟨-, hlt⟩ | ⟨-, him⟩
    · exact (ne_of_lt hlt hunit).elim
    · exact him
  let L := galoisClosureC (P.E s)
  let emb : P.E s →+* ℂ :=
    L.val.toRingHom.comp ((frobAtGal L ^ e).toRingHom.comp (toGaloisClosureC (P.E s) (Φ τ)).toRingHom)
  have him_neg' : (emb (P.rE s)).im < 0 := him_neg
  have hiter : (cmFieldWord (P.E s) p).g^[e] (Φ τ) = emb :=
    RingHom.ext fun x ↦ cmFrobPerm_iterate_apply (P.E s) p e (Φ τ) x
  have hconj_mk : InfinitePlace.mk ((starRingEnd ℂ).comp emb) = InfinitePlace.mk emb :=
    InfinitePlace.mk_eq_iff.2 (Or.inr (RingHom.ext fun _ ↦ by simp [ComplexEmbedding.conjugate]))
  have hconj_mark : (cmFieldWord (P.E s) p).mark ((cmFieldWord (P.E s) p).c emb) := by
    change (starRingEnd ℂ).comp emb = Φ (InfinitePlace.mk ((starRingEnd ℂ).comp emb))
    refine P.embOfPlace_eq_of_mk_eq s rfl ?_
    change ((starRingEnd ℂ) (emb (P.rE s))).im > 0
    rw [Complex.conj_im]
    linarith
  have h_lhs : cmFieldWord_markEquiv (P.E s) p
      ((cmFieldWord (P.E s) p).partner e ((cmFieldWord_markEquiv (P.E s) p).symm τ)) =
      InfinitePlace.mk emb := by
    have hconj_mark' : (cmFieldWord (P.E s) p).mark
        ((cmFieldWord (P.E s) p).c ((cmFieldWord (P.E s) p).g^[e] (Φ τ))) := by
      rwa [hiter]
    have hval : ((cmFieldWord (P.E s) p).partner e ((cmFieldWord_markEquiv (P.E s) p).symm τ)).1 =
        (cmFieldWord (P.E s) p).c emb := by
      unfold NativeCMWord.partner
      simp only [cmFieldWord_markEquiv, Equiv.coe_fn_symm_mk, hconj_mark', ↓reduceDIte]
      exact congrArg (cmFieldWord (P.E s) p).c hiter
    change InfinitePlace.mk ((cmFieldWord (P.E s) p).partner e
      ((cmFieldWord_markEquiv (P.E s) p).symm τ)).1 = InfinitePlace.mk emb
    rw [hval]
    exact hconj_mk
  have h_rhs : P.partner s p e τ = InfinitePlace.mk emb := by
    unfold Parameters.partner
    rw [dite_eq_left hcop]
    dsimp only
    exact ite_eq_right (not_lt.2 him_neg'.le)
  exact h_lhs.trans h_rhs.symm

/-- On every exit `e ∈ P.frobExitSet s p τ`, the native CM-word partner coincides identically with
`P.partner s p e τ`. -/
theorem cmFieldWord_partner_eq_partner_of_mem_frobExitSet {s p : ℕ} [hp : Fact p.Prime]
    [PadicPlace p] (hp_d : p ≠ P.d) (τ : P.Φ s) {e : ℕ} (he : e ∈ P.frobExitSet s p τ) :
    cmFieldWord_markEquiv (P.E s) p
        ((cmFieldWord (P.E s) p).partner e ((cmFieldWord_markEquiv (P.E s) p).symm τ)) =
      P.partner s p e τ := by
  exact cmFieldWord_partner_eq_partner_of_unit P τ
    ((P.norm_phi_rE_eq_one_iff_quadChar_ne_zero τ).2 (quadChar_ne_zero_of_ne_d P hp_d τ)) he

/-- At every prime `p ≠ P.d`, `P.frobPatternWeight s p τ e` is the exact `{0, 1}` indicator of
`e ∈ P.frobExitSet s p τ`, and `0 ∉ P.frobExitSet s p τ`. -/
theorem frobPatternWeight_eq_indicator_of_ne_d {s p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    (hp_d : p ≠ P.d) (τ : P.Φ s) (e : ℕ) :
    P.frobPatternWeight s p τ e = if e ∈ P.frobExitSet s p τ then 1 else 0 := by
  have h_not_lt : ¬ ‖ιₚ (Φ τ (P.rE s))‖ < 1 := by
    rw [P.norm_phi_rE_lt_one_iff_quadChar_eq_zero τ]
    exact quadChar_ne_zero_of_ne_d P hp_d τ
  unfold Parameters.frobPatternWeight Parameters.frobExitSet
  simp [h_not_lt]

/-- The generating set of Heisenberg translates `M.a ^ |n| • V.finHeisenbergOp x V.vacElem`
(`δ * x` integral above `p`) for `ERH.thetaModelStandardSpan`. -/
def thetaModelGenSet {s p : ℕ} [Fact p.Prime] {n : Type} [Fintype n]
    [DecidableEq n] {ε : n → ℤˣ} (V : Space (P.E s) n ε) (M : ERH.ThetaModel P s) (δ : 𝓞 P.F) :
    Set (𝒮 V) :=
  {f : 𝒮 V | ∃ x : n → 𝔸f (P.E s),
    (∀ (i : n) (w : FinPlace (P.E s)), (p : 𝓞 (P.E s)) ∈ w.asIdeal →
      Valued.v (evalAt w (algebraMap (P.E s) (𝔸f (P.E s))
        (algebraMap P.F (P.E s) (δ : P.F)) * x i)) ≤ 1) ∧
    f = M.a ^ Fintype.card n • V.finHeisenbergOp x V.vacElem}

/-- The exact primitive `ERH.ThetaModel` `embValRing`-span of Heisenberg translates
`M.a ^ |n| • V.finHeisenbergOp x V.vacElem` (`δ * x` integral above `p`) on any standard space `V`. -/
def thetaModelStandardSpan {s p : ℕ} [Fact p.Prime] [PadicPlace p] {n : Type} [Fintype n]
    [DecidableEq n] {ε : n → ℤˣ} (V : Space (P.E s) n ε) (M : ERH.ThetaModel P s) (δ : 𝓞 P.F) :
    Submodule (embValRing (p := p)) (𝒮 V) :=
  Submodule.span (embValRing (p := p)) (thetaModelGenSet (p := p) P V M δ)

/-- The model span uses the same local translations as standard data at the rank-one
scalar of the model, for every denominator from the host field (`erh-6` `#1699`). -/
lemma thetaModelStandardSpan_eq_standardDataAtScale {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} (V : Space (P.E s) n ε)
    (M : ERH.ThetaModel P s) (δ : 𝓞 P.F) :
    thetaModelStandardSpan (p := p) P V M δ =
      Parameters.standardDataAtScale V (algebraMap (𝓞 P.F) (𝓞 (P.E s)) δ) M.a := by
  unfold thetaModelStandardSpan Parameters.standardDataAtScale
  congr 1
  ext f
  constructor <;> rintro ⟨x, hx, rfl⟩ <;> exact ⟨x, hx, map_smul _ _ _⟩

private theorem TranslatedCommonFrame.of_thetaModel_hs_unit {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    (M : ERH.ThetaModel P s) (s_target : P.Φ s → ℂ)
    (hs_unit : ∀ τ : P.Φ s, ‖ιₚ (s_target τ / M.s_upper τ)‖ = 1) (τ : P.Φ s) :
    ‖ιₚ (M.s_upper τ / s_target τ)‖ = 1 := by
  rw [show M.s_upper τ / s_target τ = (s_target τ / M.s_upper τ)⁻¹ from (inv_div _ _).symm,
    map_inv₀, norm_inv, hs_unit τ, inv_one]

private theorem TranslatedCommonFrame.of_thetaModel_h_gen {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    {n' n : Type} [Fintype n'] [DecidableEq n'] [Fintype n] [DecidableEq n]
    {ε : n' × n → ℤˣ} (V : Space (P.E s) (n' × n) ε) [V.IsStd]
    (M : ERH.ThetaModel P s)
    (U' : MvPowerSeries (P.Φ s) ℂ_[p]) (c₀ : valRingCp p)
    (hU' : M.U.map (ιₚ.comp M.K.val.toRingHom) = C (c₀ : ℂ_[p]) * U')
    {δ : 𝓞 P.F} {M_norm : ℕ} (hM : M_norm ≠ 0) (hδ : δ * star δ = (M_norm : 𝓞 P.F))
    (hpM : ¬p ∣ M_norm) (hp_q1 : ¬p ∣ P.q₁ s) (hp_d : p ≠ P.d)
    (hp_discr : ¬(p : ℤ) ∣ NumberField.discr kBase)
    (s_target : P.Φ s → ℂ) (hs_unit : ∀ τ : P.Φ s, ‖ιₚ (s_target τ / M.s_upper τ)‖ = 1)
    (t : P.Φ s → valRingCp p)
    (hX_int : ∀ τ : P.Φ s,
      ((M.X τ).map (ιₚ.comp M.K.val.toRingHom)).rescale (fun τ' : P.Φ s ↦ (t τ' : ℂ_[p])) ∈
        seriesToCp.range) :
    ∀ f ∈ thetaModelGenSet (p := p) P V M δ,
      ∃ H_f : MvPowerSeries (P.Φ s × n' × n) ℂ_[p],
        H_f.rescale (fun z : P.Φ s × n' × n ↦ (t z.1 : ℂ_[p])) ∈ seriesToCp.range ∧
        ((V.jetSeriesPi
            (fun τ ↦ Φ τ (algebraMap P.F (P.E s) ((star δ : 𝓞 P.F) : P.F)) * s_target τ) f).map
            ιₚ).rescale (fun z : P.Φ s × n' × n ↦ ιₚ (M.s_upper z.1 / s_target z.1)) =
          (∏ i : n' × n,
            (rename (Equiv.prodPUnit (P.Φ s)).symm U').subst
              fun z : P.Φ s × Unit ↦ MvPowerSeries.X (z.1, i)) ^ M_norm * H_f := by
  let u_M : MvPowerSeries (P.Φ s × Unit) ℂ_[p] := rename (Equiv.prodPUnit (P.Φ s)).symm U'
  let X_cp : P.Φ s × n' × n → MvPowerSeries (P.Φ s × n' × n) ℂ_[p] :=
    fun y ↦ rename (fun τ' : P.Φ s ↦ (τ', y.2)) ((M.X y.1).map (ιₚ.comp M.K.val.toRingHom))
  have hs_target_ne (τ : P.Φ s) : s_target τ ≠ 0 := by
    intro h0
    have h1 := hs_unit τ
    rw [h0, zero_div, map_zero, norm_zero] at h1
    exact zero_ne_one h1
  let s_scale : P.Φ s → ℂ_[p] := fun τ ↦ ιₚ (M.s_upper τ / s_target τ)
  have hX_cp_int (y : P.Φ s × n' × n) :
      (X_cp y).rescale (fun z : P.Φ s × n' × n ↦ (t z.1 : ℂ_[p])) ∈ seriesToCp.range := by
    obtain ⟨Y₀, hY₀⟩ := hX_int y.1
    refine ⟨rename (fun τ' : P.Φ s ↦ (τ', y.2)) Y₀, ?_⟩
    have h1 : seriesToCp (rename (fun τ' : P.Φ s ↦ (τ', y.2)) Y₀) =
        rename (fun τ' : P.Φ s ↦ (τ', y.2)) (seriesToCp Y₀) := by
      rw [rename_eq_subst, rename_eq_subst]
      have hX_O : HasSubst (X ∘ fun τ' : P.Φ s ↦ (τ', y.2) :
          P.Φ s → MvPowerSeries (P.Φ s × n' × n) (valRingCp p)) :=
        hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_X _
      rw [map_subst hX_O]
      simp only [Function.comp_def, map_X]
    rw [h1, hY₀]
    have hresc : ∀ F : MvPowerSeries (P.Φ s) ℂ_[p],
        rename (fun τ' : P.Φ s ↦ (τ', y.2)) (F.rescale fun τ' : P.Φ s ↦ (t τ' : ℂ_[p])) =
          (rename (fun τ' : P.Φ s ↦ (τ', y.2)) F).rescale (fun z : P.Φ s × n' × n ↦ (t z.1 : ℂ_[p])) := by
      intro F
      have hX_inj : HasSubst (X ∘ fun τ' : P.Φ s ↦ (τ', y.2) :
          P.Φ s → MvPowerSeries (P.Φ s × n' × n) ℂ_[p]) :=
        hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_X _
      rw [rename_eq_subst, rename_eq_subst,
        rescale_eq_subst, rescale_eq_subst,
        subst_comp_subst_apply (HasSubst.smul_X _) hX_inj,
        subst_comp_subst_apply hX_inj (HasSubst.smul_X _)]
      congr 1
      funext τ'
      change ((t τ' : ℂ_[p]) • X τ').subst _ = (X (τ', y.2)).subst _
      rw [subst_smul hX_inj, subst_X hX_inj, subst_X (HasSubst.smul_X _)]
      rfl
    exact hresc _
  have hX_cp0 (y : P.Φ s × n' × n) : constantCoeff (X_cp y) = 0 := by
    change constantCoeff (rename (fun τ' : P.Φ s ↦ (τ', y.2))
      ((M.X y.1).map (ιₚ.comp M.K.val.toRingHom))) = 0
    rw [constantCoeff_rename, constantCoeff_map, M.hX₀, map_zero]
  have hu_subst (i : n' × n) :
      u_M.subst (fun z : P.Φ s × Unit ↦ (X (z.1, i) : MvPowerSeries (P.Φ s × n' × n) ℂ_[p])) =
        rename (fun τ : P.Φ s ↦ (τ, i)) U' := by
    have hX1 : HasSubst (fun z : P.Φ s × Unit ↦
        (X (z.1, i) : MvPowerSeries (P.Φ s × n' × n) ℂ_[p])) :=
      hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_X _
    have hX2 : HasSubst (fun τ : P.Φ s ↦
        (X ((Equiv.prodPUnit (P.Φ s)).symm τ) : MvPowerSeries (P.Φ s × Unit) ℂ_[p])) :=
      hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_X _
    change (rename (Equiv.prodPUnit (P.Φ s)).symm U').subst _ = _
    rw [rename_eq_subst_X (Equiv.prodPUnit (P.Φ s)).symm, subst_comp_subst_apply hX2 hX1,
      rename_eq_subst]
    congr 1
    funext τ
    rw [subst_X hX1]
    rfl
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨H₀, hH₀⟩ := M.upper V (p := p) hM hδ hpM hp_q1 hp_d hp_discr hx
  let c_pow : valRingCp p := c₀ ^ (M_norm * Fintype.card (n' × n))
  refine ⟨C (c_pow : ℂ_[p]) * (seriesToCp H₀).subst X_cp, ?_, ?_⟩
  · let Y_int : P.Φ s × n' × n → MvPowerSeries (P.Φ s × n' × n) (valRingCp p) :=
      fun y ↦ (hX_cp_int y).choose
    have hY_spec (y : P.Φ s × n' × n) : seriesToCp (Y_int y) =
        (X_cp y).rescale (fun z : P.Φ s × n' × n ↦ (t z.1 : ℂ_[p])) := (hX_cp_int y).choose_spec
    have hY0 (y : P.Φ s × n' × n) : constantCoeff (Y_int y) = 0 := by
      apply Subtype.ext
      have h1 := congrArg constantCoeff (hY_spec y)
      change ((constantCoeff (Y_int y) : valRingCp p) : ℂ_[p]) = _ at h1
      rw [h1, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale, coeff_zero_eq_constantCoeff_apply,
        hX_cp0 y]
      simp
    have hYs : HasSubst Y_int := hasSubst_of_constantCoeff_zero hY0
    refine ⟨C c_pow * H₀.subst Y_int, ?_⟩
    rw [map_mul, map_mul, map_subst hYs]
    have hX_s : HasSubst X_cp := hasSubst_of_constantCoeff_zero hX_cp0
    rw [rescale_subst_eq (fun z : P.Φ s × n' × n ↦ (t z.1 : ℂ_[p])) hX_s]
    have hC_map : seriesToCp (C c_pow : MvPowerSeries (P.Φ s × n' × n) (valRingCp p)) =
        C (c_pow : ℂ_[p]) := by
      ext d; simp [coeff_C]
    have hC_resc : (C (c_pow : ℂ_[p]) : MvPowerSeries (P.Φ s × n' × n) ℂ_[p]).rescale
        (fun z : P.Φ s × n' × n ↦ (t z.1 : ℂ_[p])) = C (c_pow : ℂ_[p]) := by
      ext d; rw [coeff_rescale]; by_cases hd : d = 0 <;> simp [coeff_C, hd]
    rw [hC_map, hC_resc]
    congr 2
    funext y
    exact hY_spec y
  · have h_resc_eq :
        ((V.jetSeriesPi
            (fun τ ↦ Φ τ (algebraMap P.F (P.E s) ((star δ : 𝓞 P.F) : P.F)) * s_target τ)
            (M.a ^ Fintype.card (n' × n) • V.finHeisenbergOp x V.vacElem)).map ιₚ).rescale
          (fun z : P.Φ s × n' × n ↦ s_scale z.1) =
        ((M.a ^ Fintype.card (n' × n) • V.jetSeriesPi
            (fun τ ↦ Φ τ (algebraMap P.F (P.E s) ((star δ : 𝓞 P.F) : P.F)) * M.s_upper τ)
            (V.finHeisenbergOp x V.vacElem)).map ιₚ) := by
      rw [map_smul, Space.jetSeriesPi_eq_rescale_jetSeries_one,
        Space.jetSeriesPi_eq_rescale_jetSeries_one]
      have hmap_smul (c : ℂ) (F : MvPowerSeries (P.Φ s × n' × n) ℂ) :
          (c • F).map ιₚ = ιₚ c • F.map ιₚ := by
        ext d; simp [coeff_map]
      rw [hmap_smul, hmap_smul, map_rescale, map_rescale]
      have hresc_smul (c : ℂ_[p]) (a : P.Φ s × n' × n → ℂ_[p])
          (F : MvPowerSeries (P.Φ s × n' × n) ℂ_[p]) :
          (c • F).rescale a = c • F.rescale a := by
        ext d; simp [coeff_rescale, mul_left_comm]
      rw [hresc_smul, rescale_rescale]
      congr 3
      funext z
      change ιₚ (Φ z.1 (algebraMap P.F (P.E s) ((star δ : 𝓞 P.F) : P.F)) * s_target z.1) *
        ιₚ (M.s_upper z.1 / s_target z.1) =
        ιₚ (Φ z.1 (algebraMap P.F (P.E s) ((star δ : 𝓞 P.F) : P.F)) * M.s_upper z.1)
      rw [← map_mul, mul_assoc, mul_div_cancel₀ _ (hs_target_ne z.1)]
    have hprod_eq :
        (∏ i : n' × n,
            (rename (fun τ : P.Φ s ↦ (τ, i)) (M.U.map (ιₚ.comp M.K.val.toRingHom))) ^ M_norm) =
          (∏ i : n' × n,
            (u_M.subst fun z : P.Φ s × Unit ↦ MvPowerSeries.X (z.1, i))) ^ M_norm *
            C (c_pow : ℂ_[p]) := by
      have hren_mul (i : n' × n) :
          rename (fun τ : P.Φ s ↦ (τ, i)) (M.U.map (ιₚ.comp M.K.val.toRingHom)) =
            C (c₀ : ℂ_[p]) * rename (fun τ : P.Φ s ↦ (τ, i)) U' := by
        rw [hU', map_mul, rename_C]
      simp_rw [hren_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        ← pow_mul, ← Finset.prod_pow, hu_subst]
      rw [mul_comm, ← map_pow C, SubmonoidClass.coe_pow]
    rw [h_resc_eq, hH₀, hprod_eq, mul_assoc]

/-- Constant-normalized formal Hermitian unit `C (constantCoeff M.U)⁻¹ * M.U` of `ERH.ThetaModel`
(equals `(constantCoeff M.U)⁻¹ • M.U` as in `ERH.ThetaModel.splitWildModel`, with `constantCoeff = 1`
unconditionally from `M.hU₀`). -/
noncomputable def thetaModelNormU {s : ℕ} (M : ERH.ThetaModel P s) :
    MvPowerSeries (P.Φ s) M.K :=
  C (constantCoeff M.U)⁻¹ * M.U

theorem thetaModelNormU_eq_smul {s : ℕ} (M : ERH.ThetaModel P s) :
    thetaModelNormU P M = (constantCoeff M.U)⁻¹ • M.U :=
  (MvPowerSeries.smul_eq_C_mul _ _).symm

theorem constantCoeff_thetaModelNormU {s : ℕ} (M : ERH.ThetaModel P s) :
    constantCoeff (thetaModelNormU P M) = 1 := by
  rw [thetaModelNormU, map_mul, constantCoeff_C, inv_mul_cancel₀ M.hU₀]

private theorem map_thetaModel_U_eq_C_mul_norm {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    (M : ERH.ThetaModel P s) (hU₀_le : ‖ιₚ (M.K.val (constantCoeff M.U))‖ ≤ 1) :
    M.U.map (ιₚ.comp M.K.val.toRingHom) =
      C ((⟨ιₚ (M.K.val (constantCoeff M.U)), hU₀_le⟩ : valRingCp p) : ℂ_[p]) *
        ((thetaModelNormU P M).map (ιₚ.comp M.K.val.toRingHom)) := by
  have h1 : M.U = C (constantCoeff M.U) * thetaModelNormU P M := by
    rw [thetaModelNormU, ← mul_assoc, ← map_mul, mul_inv_cancel₀ M.hU₀, map_one, one_mul]
  have h2 := congrArg (MvPowerSeries.map (ιₚ.comp M.K.val.toRingHom)) h1
  rw [map_mul, map_C] at h2
  exact h2

/-- **Constant-normalized `ERH.ThetaModel` → `ERH.TranslatedCommonFrame` bridge (matching
`ERH.ThetaModel.splitWildModel` `((constantCoeff M.U)⁻¹ • M.U)`):** eliminates the `M.U(0) = 1`
assumption cleanly whenever `‖ιₚ (M.K.val (constantCoeff M.U))‖ ≤ 1` (e.g. `= 1` at split primes
via `M.split_unit` or when `constantCoeff M.U = 1`), absorbing `(constantCoeff M.U)^(M_norm * |n'×n|)`
into the integral prefactor `H_f`. -/
noncomputable def TranslatedCommonFrame.of_thetaModel_norm {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    {n' n : Type} [Fintype n'] [DecidableEq n'] [Fintype n] [DecidableEq n]
    {ε : n' × n → ℤˣ} (V : Space (P.E s) (n' × n) ε) [V.IsStd]
    (M : ERH.ThetaModel P s)
    (hU₀_le : ‖ιₚ (M.K.val (constantCoeff M.U))‖ ≤ 1)
    {δ : 𝓞 P.F} {M_norm : ℕ} (hM : M_norm ≠ 0) (hδ : δ * star δ = (M_norm : 𝓞 P.F))
    (hpM : ¬p ∣ M_norm) (hp_q1 : ¬p ∣ P.q₁ s) (hp_d : p ≠ P.d)
    (s_target : P.Φ s → ℂ) (hs_unit : ∀ τ : P.Φ s, ‖ιₚ (s_target τ / M.s_upper τ)‖ = 1)
    (t : P.Φ s → valRingCp p)
    (hX_int : ∀ τ : P.Φ s,
      ((M.X τ).map (ιₚ.comp M.K.val.toRingHom)).rescale (fun τ' : P.Φ s ↦ (t τ' : ℂ_[p])) ∈
        seriesToCp.range) :
    let u_M : MvPowerSeries (P.Φ s × Unit) ℂ_[p] :=
      rename (Equiv.prodPUnit (P.Φ s)).symm ((thetaModelNormU P M).map (ιₚ.comp M.K.val.toRingHom))
    TranslatedCommonFrame p u_M (fun τ ↦ (t τ : ℂ_[p]))
      {F | ∃ f ∈ (thetaModelStandardSpan (p := p) P V M δ : Set (𝒮 V)),
        F = (V.jetSeriesPi
          (fun τ ↦ Φ τ (algebraMap P.F (P.E s) ((star δ : 𝓞 P.F) : P.F)) * s_target τ) f).map ιₚ} :=
  TranslatedCommonFrame.of_span_embValRing
    (J := V.jetSeriesPi fun τ ↦ Φ τ (algebraMap P.F (P.E s) ((star δ : 𝓞 P.F) : P.F)) * s_target τ)
    (u := rename (Equiv.prodPUnit (P.Φ s)).symm ((thetaModelNormU P M).map (ιₚ.comp M.K.val.toRingHom)))
    (t := fun τ ↦ (t τ : ℂ_[p]))
    (s_scale := fun τ ↦ ιₚ (M.s_upper τ / s_target τ))
    (hs_unit := TranslatedCommonFrame.of_thetaModel_hs_unit P M s_target hs_unit)
    (N₀ := M_norm)
    (S_gen := thetaModelGenSet (p := p) P V M δ)
    (TranslatedCommonFrame.of_thetaModel_h_gen P V M
      ((thetaModelNormU P M).map (ιₚ.comp M.K.val.toRingHom))
      ⟨ιₚ (M.K.val (constantCoeff M.U)), hU₀_le⟩
      (map_thetaModel_U_eq_C_mul_norm P M hU₀_le)
      hM hδ hpM hp_q1 hp_d (not_dvd_discr_of_not_dvd_q₁ P hp_q1) s_target hs_unit t hX_int)

/-- **Direct `ERH.ThetaModel` → `ERH.TranslatedCommonFrame` bridge (Fields 2 & 6):**
for ANY `M : ERH.ThetaModel P s`, ANY `δ : 𝓞 P.F` with `δ * star δ = (M_norm : 𝓞 P.F)`, ANY
good unramified prime `p` (`p ∤ M_norm`, `p ∤ P.q₁ s`, `p ≠ P.d`, `p ∤ discr kBase`), any per-place
scale `s_target` differing from `M.s_upper` by a `p`-adic unit, and Cartier-scale integrality of
`M.X`, builds `ERH.TranslatedCommonFrame` directly on `P.Φ s` for `ERH.thetaModelStandardSpan P V M δ`.
For general `M` where `constantCoeff M.U ≠ 1`, prefer `TranslatedCommonFrame.of_thetaModel_norm`. -/
noncomputable def TranslatedCommonFrame.of_thetaModel {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    {n' n : Type} [Fintype n'] [DecidableEq n'] [Fintype n] [DecidableEq n]
    {ε : n' × n → ℤˣ} (V : Space (P.E s) (n' × n) ε) [V.IsStd]
    (M : ERH.ThetaModel P s)
    {δ : 𝓞 P.F} {M_norm : ℕ} (hM : M_norm ≠ 0) (hδ : δ * star δ = (M_norm : 𝓞 P.F))
    (hpM : ¬p ∣ M_norm) (hp_q1 : ¬p ∣ P.q₁ s) (hp_d : p ≠ P.d)
    (hp_discr : ¬(p : ℤ) ∣ NumberField.discr kBase)
    (s_target : P.Φ s → ℂ) (hs_unit : ∀ τ : P.Φ s, ‖ιₚ (s_target τ / M.s_upper τ)‖ = 1)
    (t : P.Φ s → valRingCp p)
    (hX_int : ∀ τ : P.Φ s,
      ((M.X τ).map (ιₚ.comp M.K.val.toRingHom)).rescale (fun τ' : P.Φ s ↦ (t τ' : ℂ_[p])) ∈
        seriesToCp.range) :
    let u_M : MvPowerSeries (P.Φ s × Unit) ℂ_[p] :=
      rename (Equiv.prodPUnit (P.Φ s)).symm (M.U.map (ιₚ.comp M.K.val.toRingHom))
    TranslatedCommonFrame p u_M (fun τ ↦ (t τ : ℂ_[p]))
      {F | ∃ f ∈ (thetaModelStandardSpan (p := p) P V M δ : Set (𝒮 V)),
        F = (V.jetSeriesPi
          (fun τ ↦ Φ τ (algebraMap P.F (P.E s) ((star δ : 𝓞 P.F) : P.F)) * s_target τ) f).map ιₚ} :=
  TranslatedCommonFrame.of_span_embValRing
    (J := V.jetSeriesPi fun τ ↦ Φ τ (algebraMap P.F (P.E s) ((star δ : 𝓞 P.F) : P.F)) * s_target τ)
    (u := rename (Equiv.prodPUnit (P.Φ s)).symm (M.U.map (ιₚ.comp M.K.val.toRingHom)))
    (t := fun τ ↦ (t τ : ℂ_[p]))
    (s_scale := fun τ ↦ ιₚ (M.s_upper τ / s_target τ))
    (hs_unit := TranslatedCommonFrame.of_thetaModel_hs_unit P M s_target hs_unit)
    (N₀ := M_norm)
    (S_gen := thetaModelGenSet (p := p) P V M δ)
    (TranslatedCommonFrame.of_thetaModel_h_gen P V M
      (M.U.map (ιₚ.comp M.K.val.toRingHom)) 1 (by simp)
      hM hδ hpM hp_q1 hp_d hp_discr s_target hs_unit t hX_int)

/-- **Constant-normalized `ERH.ThetaModel` + `ERH.CMFieldPatternInputs` → `ERH.PatternCountContract`
discharge (matching `ERH.ThetaModel.splitWildModel` `((constantCoeff M.U)⁻¹ • M.U)`):**
removes the `constantCoeff M.U = 1` inhabitation gap for arbitrary `ERH.ThetaModel`, requiring only
`‖ιₚ (M.K.val (constantCoeff M.U))‖ ≤ 1`. -/
theorem patternCountContract_of_thetaModel_norm {s p : ℕ} [Fact p.Prime]
    [PadicPlace p] {n' n : Type} [Fintype n'] [DecidableEq n'] [Fintype n] [DecidableEq n]
    {ε : n' × n → ℤˣ} (V : Space (P.E s) (n' × n) ε) [V.IsStd]
    (M : ERH.ThetaModel P s)
    (hU₀_le : ‖ιₚ (M.K.val (constantCoeff M.U))‖ ≤ 1)
    {δ : 𝓞 P.F} {M_norm : ℕ} (hM : M_norm ≠ 0) (hδ : δ * star δ = (M_norm : 𝓞 P.F))
    (hpM : ¬p ∣ M_norm) (hp_q1 : ¬p ∣ P.q₁ s) (hp_d : p ≠ P.d)
    (s_target : P.Φ s → ℂ) (hs_unit : ∀ τ : P.Φ s, ‖ιₚ (s_target τ / M.s_upper τ)‖ = 1)
    (G : CMFieldPatternInputs (P.E s) p
      (ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P hp_q1 hp_d)
      (three_le_of_not_dvd_q₁ P hp_q1)
      (rename (Equiv.prodPUnit (P.Φ s)).symm
        ((thetaModelNormU P M).map (ιₚ.comp M.K.val.toRingHom))))
    (hX_int : ∀ τ : P.Φ s,
      ((M.X τ).map (ιₚ.comp M.K.val.toRingHom)).rescale (fun τ' : P.Φ s ↦ (G.t τ' : ℂ_[p])) ∈
        seriesToCp.range) :
    ERH.PatternCountContract (Φ := P.Φ s) (n := n) (n' := n')
      (P.frobExitSet s p) (P.partner s p) 1
      {F | ∃ f ∈ (thetaModelStandardSpan (p := p) P V M δ : Set (𝒮 V)),
        F = (V.jetSeriesPi
          (fun τ ↦ Φ τ (algebraMap P.F (P.E s) ((star δ : 𝓞 P.F) : P.F)) * s_target τ) f).map ιₚ} := by
  have hFrame := TranslatedCommonFrame.of_thetaModel_norm P V M hU₀_le hM hδ hpM hp_q1 hp_d
    s_target hs_unit G.t hX_int
  have hPC0 := patternCountContract_of_cmFieldInputs (P.E s) p
    (ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P hp_q1 hp_d) G hFrame
  have hS_eq : (fun τ : P.Φ s ↦ (cmFieldWord (P.E s) p).exitTimes
      ((cmFieldWord_markEquiv (P.E s) p).symm τ)) = P.frobExitSet s p :=
    funext fun τ ↦ cmFieldWord_exitTimes_eq_frobExitSet P hp_q1
      (not_dvd_discr_of_not_dvd_q₁ P hp_q1) hp_d τ
  rw [hS_eq] at hPC0
  exact hPC0.congr_partner (fun τ e he ↦
    cmFieldWord_partner_eq_partner_of_mem_frobExitSet P hp_d τ he)

/-- **Unified `ERH.ThetaModel` + `ERH.CMFieldPatternInputs` → `ERH.PatternCountContract` discharge
(ZERO `ERH.TranslatedCommonFrame`, ZERO `GeometricTorusInputs`):**
combines `TranslatedCommonFrame.of_thetaModel` (Fields 2 & 6) with
`patternCountContract_of_cmFieldInputs` directly on `P.Φ s` for any `[V.IsStd]` space and the
full `embValRing`-span of Heisenberg translates (`δ * x` integral above `p`). -/
theorem patternCountContract_of_thetaModel {s p : ℕ} [Fact p.Prime] {hp3 : 3 ≤ p} [PadicPlace p]
    {n' n : Type} [Fintype n'] [DecidableEq n'] [Fintype n] [DecidableEq n]
    {ε : n' × n → ℤˣ} (V : Space (P.E s) (n' × n) ε) [V.IsStd]
    (M : ERH.ThetaModel P s)
    {δ : 𝓞 P.F} {M_norm : ℕ} (hM : M_norm ≠ 0) (hδ : δ * star δ = (M_norm : 𝓞 P.F))
    (hpM : ¬p ∣ M_norm) (hp_q1 : ¬p ∣ P.q₁ s) (hp_d : p ≠ P.d)
    (hp_discr : ¬(p : ℤ) ∣ NumberField.discr kBase)
    (s_target : P.Φ s → ℂ) (hs_unit : ∀ τ : P.Φ s, ‖ιₚ (s_target τ / M.s_upper τ)‖ = 1)
    (G : CMFieldPatternInputs (P.E s) p
      (ramificationIdx_eq_one_E_of_not_dvd P hp_q1 hp_discr hp_d) hp3
      (rename (Equiv.prodPUnit (P.Φ s)).symm (M.U.map (ιₚ.comp M.K.val.toRingHom))))
    (hX_int : ∀ τ : P.Φ s,
      ((M.X τ).map (ιₚ.comp M.K.val.toRingHom)).rescale (fun τ' : P.Φ s ↦ (G.t τ' : ℂ_[p])) ∈
        seriesToCp.range) :
    ERH.PatternCountContract (Φ := P.Φ s) (n := n) (n' := n')
      (P.frobExitSet s p) (P.partner s p) 1
      {F | ∃ f ∈ (thetaModelStandardSpan (p := p) P V M δ : Set (𝒮 V)),
        F = (V.jetSeriesPi
          (fun τ ↦ Φ τ (algebraMap P.F (P.E s) ((star δ : 𝓞 P.F) : P.F)) * s_target τ) f).map ιₚ} := by
  have hFrame := TranslatedCommonFrame.of_thetaModel P V M hM hδ hpM hp_q1 hp_d hp_discr
    s_target hs_unit G.t hX_int
  have hPC0 := patternCountContract_of_cmFieldInputs (P.E s) p
    (ramificationIdx_eq_one_E_of_not_dvd P hp_q1 hp_discr hp_d) G hFrame
  have hS_eq : (fun τ : P.Φ s ↦ (cmFieldWord (P.E s) p).exitTimes
      ((cmFieldWord_markEquiv (P.E s) p).symm τ)) = P.frobExitSet s p :=
    funext fun τ ↦ cmFieldWord_exitTimes_eq_frobExitSet P hp_q1 hp_discr hp_d τ
  rw [hS_eq] at hPC0
  exact hPC0.congr_partner (fun τ e he ↦
    cmFieldWord_partner_eq_partner_of_mem_frobExitSet P hp_d τ he)

private theorem weightedSchurDivisibility_of_thetaModel_patternCount {s p : ℕ} [Fact p.Prime]
    [PadicPlace p] {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    (M : ERH.ThetaModel P s) {δ : 𝓞 P.F} (hp_d : p ≠ P.d)
    {s_eff : P.Φ s → ℂ} (hs_eff : ∀ τ : P.Φ s, ‖ιₚ (s_eff τ / M.s_upper τ)‖ ≤ 1)
    (hPC1 : ERH.PatternCountContract (Φ := P.Φ s) (n := n) (n' := n')
      (P.frobExitSet s p) (P.partner s p) 1
      {F | ∃ f ∈ (thetaModelStandardSpan (p := p) P
            ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')) M δ : Set _),
        F = (((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')).jetSeriesPi
          (fun τ ↦ Φ τ (algebraMap P.F (P.E s) ((star δ : 𝓞 P.F) : P.F)) * M.s_upper τ) f).map ιₚ}) :
    let V := (stdSpace (P.E s) n).hom (stdSpace (P.E s) n')
    ERH.WeightedSchurDivisibility (Φ := P.Φ s) (n := n) (n' := n')
      (P.frobExitSet s p) (P.partner s p) (P.frobPatternWeight s p)
      (fun τ ↦ P.frobPatternWeight s p τ 0)
      {F | ∃ f ∈ (thetaModelStandardSpan (p := p) P V M δ : Set (𝒮 V)),
        F = (V.jetSeriesPi
          (fun τ ↦ Φ τ (algebraMap P.F (P.E s) ((star δ : 𝓞 P.F) : P.F)) * s_eff τ) f).map ιₚ} := by
  intro V
  have hPC2 := hPC1.of_rescale_le_one (fun τ ↦ ιₚ (s_eff τ / M.s_upper τ)) hs_eff
  have h_pi_rescale (f : 𝒮 V) :
      ((V.jetSeriesPi
          (fun τ ↦ Φ τ (algebraMap P.F (P.E s) ((star δ : 𝓞 P.F) : P.F)) * M.s_upper τ) f).map ιₚ).rescale
          (fun z : P.Φ s × n' × n ↦ ιₚ (s_eff z.1 / M.s_upper z.1)) =
        (V.jetSeriesPi
          (fun τ ↦ Φ τ (algebraMap P.F (P.E s) ((star δ : 𝓞 P.F) : P.F)) * s_eff τ) f).map ιₚ := by
    rw [Space.jetSeriesPi_eq_rescale_jetSeries_one, Space.jetSeriesPi_eq_rescale_jetSeries_one,
      map_rescale, map_rescale, rescale_rescale]
    congr 2
    funext z
    change ιₚ (Φ z.1 (algebraMap P.F (P.E s) ((star δ : 𝓞 P.F) : P.F)) * M.s_upper z.1) *
        ιₚ (s_eff z.1 / M.s_upper z.1) =
      ιₚ (Φ z.1 (algebraMap P.F (P.E s) ((star δ : 𝓞 P.F) : P.F)) * s_eff z.1)
    rw [← map_mul, mul_assoc, mul_div_cancel₀ _ (M.hs_upper_ne z.1)]
  have hSet_eq :
      {G_s | ∃ F ∈ {F | ∃ f ∈ (thetaModelStandardSpan (p := p) P V M δ : Set (𝒮 V)),
            F = (V.jetSeriesPi
              (fun τ ↦ Φ τ (algebraMap P.F (P.E s) ((star δ : 𝓞 P.F) : P.F)) * M.s_upper τ) f).map ιₚ},
          G_s = F.rescale (fun z : P.Φ s × n' × n ↦ ιₚ (s_eff z.1 / M.s_upper z.1))} =
        {F | ∃ f ∈ (thetaModelStandardSpan (p := p) P V M δ : Set (𝒮 V)),
          F = (V.jetSeriesPi
            (fun τ ↦ Φ τ (algebraMap P.F (P.E s) ((star δ : 𝓞 P.F) : P.F)) * s_eff τ) f).map ιₚ} := by
    ext F
    constructor
    · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      exact ⟨f, hf, h_pi_rescale f⟩
    · rintro ⟨f, hf, rfl⟩
      refine ⟨(V.jetSeriesPi
          (fun τ ↦ Φ τ (algebraMap P.F (P.E s) ((star δ : 𝓞 P.F) : P.F)) * M.s_upper τ) f).map ιₚ,
        ⟨f, hf, rfl⟩, (h_pi_rescale f).symm⟩
  rw [hSet_eq] at hPC2
  have hW : ERH.WeightedSchurDivisibility (Φ := P.Φ s) (n := n) (n' := n')
      (P.frobExitSet s p) (P.partner s p)
      (fun τ e ↦ if e ∈ P.frobExitSet s p τ then (1 : ℝ) else 0)
      (fun τ ↦ if 0 ∈ P.frobExitSet s p τ then (1 : ℝ) else 0)
      {F | ∃ f ∈ (thetaModelStandardSpan (p := p) P V M δ : Set (𝒮 V)),
        F = (V.jetSeriesPi
          (fun τ ↦ Φ τ (algebraMap P.F (P.E s) ((star δ : 𝓞 P.F) : P.F)) * s_eff τ) f).map ιₚ} :=
    hPC2.toWeightedSchurDivisibility
  have hwt_eq : (fun (τ : P.Φ s) (e : ℕ) ↦ if e ∈ P.frobExitSet s p τ then (1 : ℝ) else 0) =
      P.frobPatternWeight s p :=
    funext fun τ ↦ funext fun e ↦ (frobPatternWeight_eq_indicator_of_ne_d P hp_d τ e).symm
  have hw0_eq : (fun τ : P.Φ s ↦ if 0 ∈ P.frobExitSet s p τ then (1 : ℝ) else 0) =
      fun τ ↦ P.frobPatternWeight s p τ 0 :=
    funext fun τ ↦ (frobPatternWeight_eq_indicator_of_ne_d P hp_d τ 0).symm
  rwa [hwt_eq, hw0_eq] at hW

/-- **Constant-normalized PR `#1258` + `ERH.ThetaModel` Discharge of `ERH.WeightedSchurDivisibility`
on the exact primitive `ERH.ThetaModel` span (ZERO `P.vacuumScale`, ZERO `P.jetScale`, ZERO
`constantCoeff M.U = 1` assumption):** uses `((constantCoeff M.U)⁻¹ • M.U)` (matching
`ERH.ThetaModel.splitWildModel`) with only `‖ιₚ (M.K.val (constantCoeff M.U))‖ ≤ 1`. -/
theorem weightedSchurDivisibility_of_thetaModel_norm {s p : ℕ} [Fact p.Prime]
    [PadicPlace p] {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    (M : ERH.ThetaModel P s)
    (hU₀_le : ‖ιₚ (M.K.val (constantCoeff M.U))‖ ≤ 1)
    {δ : 𝓞 P.F} {M_norm : ℕ} (hM : M_norm ≠ 0) (hδ : δ * star δ = (M_norm : 𝓞 P.F))
    (hpM : ¬p ∣ M_norm) (hp_q1 : ¬p ∣ P.q₁ s) (hp_d : p ≠ P.d)
    (G : CMFieldPatternInputs (P.E s) p
      (ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P hp_q1 hp_d)
      (three_le_of_not_dvd_q₁ P hp_q1)
      (rename (Equiv.prodPUnit (P.Φ s)).symm
        ((thetaModelNormU P M).map (ιₚ.comp M.K.val.toRingHom))))
    (hX_int : ∀ τ : P.Φ s,
      ((M.X τ).map (ιₚ.comp M.K.val.toRingHom)).rescale (fun τ' : P.Φ s ↦ (G.t τ' : ℂ_[p])) ∈
        seriesToCp.range)
    {s_eff : P.Φ s → ℂ} (hs_eff : ∀ τ : P.Φ s, ‖ιₚ (s_eff τ / M.s_upper τ)‖ ≤ 1) :
    let V := (stdSpace (P.E s) n).hom (stdSpace (P.E s) n')
    ERH.WeightedSchurDivisibility (Φ := P.Φ s) (n := n) (n' := n')
      (P.frobExitSet s p) (P.partner s p) (P.frobPatternWeight s p)
      (fun τ ↦ P.frobPatternWeight s p τ 0)
      {F | ∃ f ∈ (thetaModelStandardSpan (p := p) P V M δ : Set (𝒮 V)),
        F = (V.jetSeriesPi
          (fun τ ↦ Φ τ (algebraMap P.F (P.E s) ((star δ : 𝓞 P.F) : P.F)) * s_eff τ) f).map ιₚ} :=
  weightedSchurDivisibility_of_thetaModel_patternCount P M hp_d hs_eff
    (patternCountContract_of_thetaModel_norm P ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')) M
      hU₀_le hM hδ hpM hp_q1 hp_d M.s_upper
      (fun τ ↦ by rw [div_self (M.hs_upper_ne τ), map_one, norm_one]) G hX_int)

/-- **Unified PR `#1258` + `ERH.ThetaModel` Discharge of `ERH.WeightedSchurDivisibility` on the
exact primitive `ERH.ThetaModel` span (ZERO `P.vacuumScale`, ZERO `P.jetScale`):**
for ANY totally real `kBase`, ANY `P : Parameters kBase`, ANY `M : ERH.ThetaModel P s`, ANY base
norm-similitude `δ : 𝓞 P.F` (`δ * star δ = M_norm ≠ 0`), ANY good unramified odd prime `p ≥ 3`
(`p ∤ M_norm`, `p ∤ P.q₁ s`, `p ≠ P.d`, `p ∤ discr kBase`), ANY `ERH.CMFieldPatternInputs (P.E s) p`
on `M.U` with Cartier-radius integrality of `M.X`, and ANY per-place scale `s_eff : P.Φ s → ℂ`
with `∀ τ, ‖ιₚ (s_eff τ / M.s_upper τ)‖ ≤ 1` (covering `M.s_upper` and `u τ * s₀ τ` uniformly),
discharges `ERH.WeightedSchurDivisibility` directly for
`(P.frobExitSet s p, P.partner s p, P.frobPatternWeight s p, fun τ ↦ P.frobPatternWeight s p τ 0)`
on `ERH.thetaModelStandardSpan P V M δ`
(feeding `New.omega_mem_raises_of_weightedSchurDivisibility_jetSeriesPi` directly).
For general `M` where `constantCoeff M.U ≠ 1`, prefer `weightedSchurDivisibility_of_thetaModel_norm`. -/
theorem weightedSchurDivisibility_of_thetaModel {s p : ℕ} [Fact p.Prime] {hp3 : 3 ≤ p}
    [PadicPlace p] {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    (M : ERH.ThetaModel P s)
    {δ : 𝓞 P.F} {M_norm : ℕ} (hM : M_norm ≠ 0) (hδ : δ * star δ = (M_norm : 𝓞 P.F))
    (hpM : ¬p ∣ M_norm) (hp_q1 : ¬p ∣ P.q₁ s) (hp_d : p ≠ P.d)
    (hp_discr : ¬(p : ℤ) ∣ NumberField.discr kBase)
    (G : CMFieldPatternInputs (P.E s) p
      (ramificationIdx_eq_one_E_of_not_dvd P hp_q1 hp_discr hp_d) hp3
      (rename (Equiv.prodPUnit (P.Φ s)).symm (M.U.map (ιₚ.comp M.K.val.toRingHom))))
    (hX_int : ∀ τ : P.Φ s,
      ((M.X τ).map (ιₚ.comp M.K.val.toRingHom)).rescale (fun τ' : P.Φ s ↦ (G.t τ' : ℂ_[p])) ∈
        seriesToCp.range)
    {s_eff : P.Φ s → ℂ} (hs_eff : ∀ τ : P.Φ s, ‖ιₚ (s_eff τ / M.s_upper τ)‖ ≤ 1) :
    let V := (stdSpace (P.E s) n).hom (stdSpace (P.E s) n')
    ERH.WeightedSchurDivisibility (Φ := P.Φ s) (n := n) (n' := n')
      (P.frobExitSet s p) (P.partner s p) (P.frobPatternWeight s p)
      (fun τ ↦ P.frobPatternWeight s p τ 0)
      {F | ∃ f ∈ (thetaModelStandardSpan (p := p) P V M δ : Set (𝒮 V)),
        F = (V.jetSeriesPi
          (fun τ ↦ Φ τ (algebraMap P.F (P.E s) ((star δ : 𝓞 P.F) : P.F)) * s_eff τ) f).map ιₚ} :=
  weightedSchurDivisibility_of_thetaModel_patternCount P M hp_d hs_eff
    (patternCountContract_of_thetaModel P ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')) M
      hM hδ hpM hp_q1 hp_d hp_discr M.s_upper
      (fun τ ↦ by rw [div_self (M.hs_upper_ne τ), map_one, norm_one]) G hX_int)

/-- **Exact `p`-adic unit ratio between `P.vacuumScale s` and `M.a` from `P.HasIntegralVacuum` +
`ERH.ThetaModel` Field 5 (`M.torsion_readings`) + unit-reading primitivity `h_prim`:**
eliminates `h_vac_int : ‖ιₚ (P.vacuumScale s / M.a)‖ ≤ 1` in favor of the shared
`(h_vac, h_prim)` already present in `ERH.main_of_thetaModel`. -/
theorem norm_vacuumScale_div_thetaModel_a_eq_one {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    (M : ERH.ThetaModel P s) (h_vac : P.HasIntegralVacuum)
    (h_prim : ∃ γ : Unit → P.E s, ‖ιₚ (ratShift γ M.F_vac 0)‖ = 1) :
    ‖ιₚ (P.vacuumScale s / M.a)‖ = 1 := by
  let V₁ : Space (P.E s) Unit 1 := stdSpace (P.E s) Unit
  have hmem : M.a • V₁.vacElem ∈ V₁.finitePart :=
    V₁.finitePart.smul_mem M.a V₁.vacElem_mem_finitePart
  have h_ent : Space.entireTheta (M.a • V₁.vacElem) = M.F_vac := by
    rw [← Space.entireThetaHom_apply, map_smul, Space.entireThetaHom_apply]
    rfl
  have hrange := V₁.range_apply_finVec_eq_range_ratShift_entireTheta hmem
  have ha_vac := P.isVacuumScale_vacuumScale h_vac s
  obtain ⟨γ₀, hγ₀⟩ := h_prim
  obtain ⟨x₀, hx₀_raw⟩ := hrange.symm.subset ⟨γ₀, rfl⟩
  have hx₀ : M.a * V₁.vacElem (finVec x₀) = ratShift γ₀ M.F_vac 0 := by
    simpa [h_ent, Space.smul_apply] using hx₀_raw
  have h_le : ‖ιₚ (P.vacuumScale s / M.a)‖ ≤ 1 := by
    have hmul : (P.vacuumScale s / M.a) * (M.a * V₁.vacElem (finVec x₀)) =
        P.vacuumScale s * V₁.vacElem (finVec x₀) := by
      rw [← mul_assoc, div_mul_cancel₀ _ M.ha_ne]
    calc ‖ιₚ (P.vacuumScale s / M.a)‖
        = ‖ιₚ (P.vacuumScale s / M.a)‖ * 1 := (mul_one _).symm
      _ = ‖ιₚ (P.vacuumScale s / M.a)‖ * ‖ιₚ (M.a * V₁.vacElem (finVec x₀))‖ := by rw [hx₀, hγ₀]
      _ = ‖ιₚ ((P.vacuumScale s / M.a) * (M.a * V₁.vacElem (finVec x₀)))‖ := by
          rw [← norm_mul, ← map_mul]
      _ = ‖ιₚ (P.vacuumScale s * V₁.vacElem (finVec x₀))‖ := by rw [hmul]
      _ ≤ 1 := ha_vac.norm_le_one p x₀
  obtain ⟨x₁, hx₁⟩ := ha_vac.exists_norm_eq_one p
  obtain ⟨γ₁, hγ₁_raw⟩ := hrange.subset ⟨x₁, rfl⟩
  have hγ₁ : ratShift γ₁ M.F_vac 0 = M.a * V₁.vacElem (finVec x₁) := by
    simpa [h_ent, Space.smul_apply] using hγ₁_raw
  have h_inv_le : ‖ιₚ (M.a / P.vacuumScale s)‖ ≤ 1 := by
    have hmul : (M.a / P.vacuumScale s) * (P.vacuumScale s * V₁.vacElem (finVec x₁)) =
        M.a * V₁.vacElem (finVec x₁) := by
      rw [← mul_assoc, div_mul_cancel₀ _ ha_vac.ne_zero]
    calc ‖ιₚ (M.a / P.vacuumScale s)‖
        = ‖ιₚ (M.a / P.vacuumScale s)‖ * 1 := (mul_one _).symm
      _ = ‖ιₚ (M.a / P.vacuumScale s)‖ * ‖ιₚ (P.vacuumScale s * V₁.vacElem (finVec x₁))‖ := by
          rw [hx₁]
      _ = ‖ιₚ ((M.a / P.vacuumScale s) * (P.vacuumScale s * V₁.vacElem (finVec x₁)))‖ := by
          rw [← norm_mul, ← map_mul]
      _ = ‖ιₚ (M.a * V₁.vacElem (finVec x₁))‖ := by rw [hmul]
      _ = ‖ιₚ (ratShift γ₁ M.F_vac 0)‖ := by rw [hγ₁]
      _ ≤ 1 := M.torsion_readings p γ₁
  have h_inv_eq : ιₚ (M.a / P.vacuumScale s) = (ιₚ (P.vacuumScale s / M.a))⁻¹ := by
    rw [← map_inv₀, inv_div]
  rw [h_inv_eq, norm_inv] at h_inv_le
  have hpos : 0 < ‖ιₚ (P.vacuumScale s / M.a)‖ :=
    norm_pos_iff.2 ((map_ne_zero ιₚ).2 (div_ne_zero ha_vac.ne_zero M.ha_ne))
  exact le_antisymm h_le (by rwa [inv_le_one₀ hpos] at h_inv_le)

/-- **Literal equality `P.standardData V 1 = ERH.thetaModelStandardSpan P V M 1`** under primitive
`P.HasIntegralVacuum` + `ERH.ThetaModel` Field 5 + unit-reading primitivity `h_prim`, via
`erh-6`'s `Parameters.standardDataAtScale_le_of_norm_div_le_one`. -/
theorem standardData_eq_thetaModelStandardSpan {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} (V : Space (P.E s) n ε)
    (M : ERH.ThetaModel P s) (h_vac : P.HasIntegralVacuum)
    (h_prim : ∃ γ : Unit → P.E s, ‖ιₚ (ratShift γ M.F_vac 0)‖ = 1) :
    P.standardData (p := p) V 1 = thetaModelStandardSpan (p := p) P V M (1 : 𝓞 P.F) := by
  have h_unit := norm_vacuumScale_div_thetaModel_a_eq_one P M h_vac h_prim
  have h_inv_unit : ‖ιₚ (M.a / P.vacuumScale s)‖ = 1 := by
    rw [show M.a / P.vacuumScale s = (P.vacuumScale s / M.a)⁻¹ from (inv_div _ _).symm,
      map_inv₀, norm_inv, h_unit, inv_one]
  rw [thetaModelStandardSpan_eq_standardDataAtScale, map_one]
  exact le_antisymm
    (Parameters.standardDataAtScale_le_of_norm_div_le_one V 1 _ M.a M.ha_ne h_unit.le)
    (Parameters.standardDataAtScale_le_of_norm_div_le_one V 1 M.a _ (P.vacuumScale_ne_zero s)
      h_inv_unit.le)

/-- **Reduced-hypothesis PR `#1258` + `ERH.ThetaModel` Discharge of `ERH.WeightedSchurDivisibility`
on `P.standardData V 1` (for `carbon-6`'s `ERH.hasStandardDataDivisibility_of_thetaModel` →
`carbon-7`'s `ERH.main_of_thetaModel`):**
derives `3 ≤ p`, `¬(p : ℤ) ∣ discr kBase`, and `‖ιₚ (P.vacuumScale s / M.a)‖ = 1` automatically
from `hp_q1`, `h_vac`, `M.torsion_readings` (Field 5), and `h_prim`, and normalizes `M.U` via
`ERH.thetaModelNormU P M` (eliminating the `constantCoeff M.U = 1` inhabitation gap whenever
`‖ιₚ (M.K.val (constantCoeff M.U))‖ ≤ 1`), for ANY per-place scale `s_eff : P.Φ s → ℂ` with
`∀ τ, ‖ιₚ (s_eff τ / M.s_upper τ)‖ ≤ 1` (covering both `u τ * P.jetScale s` and native
`u τ * M.s_upper τ`). -/
theorem weightedSchurDivisibility_of_thetaModel_cmFieldInputs {s p : ℕ} [hp : Fact p.Prime]
    [PadicPlace p] {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    (M : ERH.ThetaModel P s)
    (h_vac : P.HasIntegralVacuum)
    (h_prim : ∃ γ : Unit → P.E s, ‖ιₚ (ratShift γ M.F_vac 0)‖ = 1)
    (hp_q1 : ¬p ∣ P.q₁ s) (hp_d : p ≠ P.d)
    (hU₀_le : ‖ιₚ (M.K.val (constantCoeff M.U))‖ ≤ 1)
    (G : CMFieldPatternInputs (P.E s) p
      (ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P hp_q1 hp_d)
      (three_le_of_not_dvd_q₁ P hp_q1)
      (rename (Equiv.prodPUnit (P.Φ s)).symm
        ((thetaModelNormU P M).map (ιₚ.comp M.K.val.toRingHom))))
    (hX_int : ∀ τ : P.Φ s,
      ((M.X τ).map (ιₚ.comp M.K.val.toRingHom)).rescale (fun τ' : P.Φ s ↦ (G.t τ' : ℂ_[p])) ∈
        seriesToCp.range)
    {s_eff : P.Φ s → ℂ} (hs_eff : ∀ τ : P.Φ s, ‖ιₚ (s_eff τ / M.s_upper τ)‖ ≤ 1) :
    ERH.WeightedSchurDivisibility (Φ := P.Φ s) (n := n) (n' := n')
      (P.frobExitSet s p) (P.partner s p) (P.frobPatternWeight s p)
      (fun τ ↦ P.frobPatternWeight s p τ 0)
      {F | ∃ f ∈ P.standardData ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')) 1,
        F = (((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')).jetSeriesPi s_eff f).map ιₚ} := by
  let V := (stdSpace (P.E s) n).hom (stdSpace (P.E s) n')
  have hW : ERH.WeightedSchurDivisibility (Φ := P.Φ s) (n := n) (n' := n')
      (P.frobExitSet s p) (P.partner s p) (P.frobPatternWeight s p)
      (fun τ ↦ P.frobPatternWeight s p τ 0)
      {F | ∃ f ∈ (thetaModelStandardSpan (p := p) P V M (1 : 𝓞 P.F) : Set (𝒮 V)),
        F = (V.jetSeriesPi
          (fun τ ↦ Φ τ (algebraMap P.F (P.E s) ((star (1 : 𝓞 P.F) : 𝓞 P.F) : P.F)) * s_eff τ)
          f).map ιₚ} :=
    weightedSchurDivisibility_of_thetaModel_norm (n := n) (n' := n')
      P M hU₀_le (δ := (1 : 𝓞 P.F)) (M_norm := 1) one_ne_zero (by simp) hp.out.not_dvd_one
      hp_q1 hp_d G hX_int hs_eff
  have hsc_one : (fun τ : P.Φ s ↦
      Φ τ (algebraMap P.F (P.E s) ((star (1 : 𝓞 P.F) : 𝓞 P.F) : P.F)) * s_eff τ) = s_eff :=
    funext fun τ ↦ by simp
  rw [hsc_one, ← standardData_eq_thetaModelStandardSpan P V M h_vac h_prim] at hW
  rintro F ⟨f, hf, rfl⟩
  exact hW ⟨f, hf, rfl⟩

end ThetaModelConsumer

end ERH
