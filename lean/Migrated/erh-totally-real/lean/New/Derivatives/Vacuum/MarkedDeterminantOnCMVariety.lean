import New.Derivatives.Vacuum.CMVarietyHeight
import New.Derivatives.Vacuum.ComplexStableProduct
import New.Derivatives.Vacuum.YuanZhangMarkedBridge

/-!
# The marked determinant identity on the physical CM variety

The endpoint's clause `hμ_det` says: the sum over the marked directions `τ` of the mean over the
complex embeddings of the scale table equals twice the geometric height of the stage plus the
discriminant correction `stageDiscrCorrection P s`. Here it is stated for the height of the
shared object — `ERH.cmVarietyHeight P s`, the Faltings height of any integral model of
`P.cmVariety s` — and derived from the contract (M1)–(M3) on ONE integral model:

* `ERH.MarkedCotangent.detHeight_of_cmVarietyHeight`: for an abelian scheme `A_s` over `𝓞 L` with
  an additive isomorphism `P.cmVariety s ≅ (A_s)_ℂ`, a chart `w` indexed by `P.Φ s` whose
  coordinate vectors are integral tangent vectors, diagonal period data `(diag t, 1)` at every
  embedding with `μ_emb = log |t|²`, and the index identity,
  `∑ τ, avg μ_emb(·, τ) = 2 · cmVarietyHeight P s + stageDiscrCorrection P s`.
  No bottom family, no Serre-tensor height and no comparison of two models enter.
* `ERH.MarkedCotangent.detHeight_of_faltingsHeight_marked_of_stableProduct_complexFibre`:
  carbon-4's `detHeight_of_faltingsHeight_marked_of_stableProductIso` with the isomorphism of the
  integral iterated products replaced by one complex group scheme that is the complex fibre of
  both (`faltingsHeight_eq_finrank_mul_of_stableProduct_complexFibre`).
* `ERH.cmVarietyHeight_eq_finrank_mul_of_complex_stableProductIso`: the Serre-tensor relation on
  the shared objects — `cmVarietyHeight P s = [P.E s : P.F] · M.height Φ_vac` — from an additive
  isomorphism of complex varieties `(P.cmVariety s)^m ≅ ((M.A Φ_vac)_ℂ)^{[P.E s : P.F] m}` and
  the existence of one integral model of `P.cmVariety s`.
* `ERH.MarkedCotangent.detHeight_of_cmVariety_and_complex_stableProductIso`: the two together,
  in the form of the endpoint's `hμ_det` on `M.height Φ_vac`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry CommRingCat NumberField

namespace ERH

open New New.Arakelov

/-- **The Serre-tensor relation for the height of the physical CM variety.** If `P.cmVariety s`
has an integral abelian-scheme model (nothing more is asked of it: `hasHeight_of_iso_cmVariety`),
and for some `m > 0` there is an additive
isomorphism of complex group schemes between the `m`-fold product of `P.cmVariety s` and the
`[P.E s : P.F] m`-fold product of the complex fibre of the bottom model `M.A Φ_vac` (at its
embedding `M.embK Φ_vac`), then `cmVarietyHeight P s = [P.E s : P.F] · M.height Φ_vac`. -/
theorem cmVarietyHeight_eq_finrank_mul_of_complex_stableProductIso
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : New.Parameters k) (s : ℕ) (M : ERH.BottomCMModelFamily P)
    {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
    {A_s : Over (Spec (of (𝓞 K)))} [IsAbelianScheme A_s] {d : ℕ}
    (hsm : SmoothOfRelativeDimension d A_s.hom)
    (e_s : P.cmVariety s ≅ (Over.pullback (complexBase σ)).obj A_s) [IsAdditive e_s.hom]
    {m : ℕ} (hm : 0 < m)
    (ε : iterProd (P.cmVariety s) (m - 1) ≅
      iterProd ((Over.pullback (complexBase (M.embK P.vacuumBottomCMType))).obj
        (M.A P.vacuumBottomCMType)) (Module.finrank P.F (P.E s) * m - 1))
    [IsAdditive ε.hom] :
    cmVarietyHeight P s = (Module.finrank P.F (P.E s) : ℝ) * M.height P.vacuumBottomCMType := by
  have hAs : HasHeight A_s := hasHeight_of_iso_cmVariety P s σ e_s hsm
  rw [← cmVarietyHeight_eq P s σ hAs e_s]
  exact M.faltingsHeight_eq_finrank_mul_of_complex_stableProductIso s σ
    (M.embK P.vacuumBottomCMType) hAs
    ((IsGroupBaseChange.toInt
      (Variety.isGroupBaseChange_counit (O := ℤ) (A := A_s) (complexBase σ))).precomp_iso e_s)
    (IsGroupBaseChange.toInt (Variety.isGroupBaseChange_counit (O := ℤ)
      (A := M.A P.vacuumBottomCMType) (complexBase (M.embK P.vacuumBottomCMType))))
    hm ε

/-- **The Serre-tensor relation on any integral model of the physical CM variety, for any
complex bottom.** Let `A_s` be an integral abelian-scheme model of `P.cmVariety s` and `X_0` a
complex group scheme of which the bottom model `M.A Φ_vac` is a model (at `σ_bot`). An additive
isomorphism `(P.cmVariety s)^m ≅ X_0^{[P.E s : P.F] m}` of iterated products over `ℂ` gives
`faltingsHeight A_s = [P.E s : P.F] · M.height Φ_vac` — the hypothesis `stage` of the geometric
conjugation contract, with nothing asked of `A_s` beyond smoothness. -/
theorem faltingsHeight_stage_eq_finrank_mul_of_complex_stableProductIso
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : New.Parameters k) (s : ℕ) (M : ERH.BottomCMModelFamily P)
    {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
    (σ_bot : M.K P.vacuumBottomCMType →+* ℂ)
    {A_s : Over (Spec (of (𝓞 K)))} [IsAbelianScheme A_s] {d : ℕ}
    (hsm : SmoothOfRelativeDimension d A_s.hom)
    (e_s : P.cmVariety s ≅ (Over.pullback (complexBase σ)).obj A_s) [IsAdditive e_s.hom]
    {X_0 : Over (Spec (of ℂ))} [AddObj X_0]
    {p_0 : (Over.map (complexBase σ_bot)).obj X_0 ⟶ M.A P.vacuumBottomCMType}
    (hp_0 : IsGroupBaseChange (R := ℤ) (complexBase σ_bot) p_0)
    {m : ℕ} (hm : 0 < m)
    (ε : iterProd (P.cmVariety s) (m - 1) ≅ iterProd X_0 (Module.finrank P.F (P.E s) * m - 1))
    [IsAdditive ε.hom] :
    faltingsHeight A_s = (Module.finrank P.F (P.E s) : ℝ) * M.height P.vacuumBottomCMType :=
  M.faltingsHeight_eq_finrank_mul_of_complex_stableProductIso s σ σ_bot
    (hasHeight_of_iso_cmVariety P s σ e_s hsm)
    ((IsGroupBaseChange.toInt
      (Variety.isGroupBaseChange_counit (O := ℤ) (A := A_s) (complexBase σ))).precomp_iso e_s)
    hp_0 hm ε

end ERH

namespace ERH.MarkedCotangent

open New New.Arakelov

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- A smooth group scheme with diagonal period data, at every embedding, in a chart indexed by
a finite type has a height. No projective embedding of the integral model is used. -/
theorem hasHeight_of_isPeriodDatum_diagonal {L : Type} [Field L] [NumberField L]
    {A : Over (Spec (of (𝓞 L)))} [New.AddObj A] {ι : Type} [Fintype ι] [DecidableEq ι]
    {d : ℕ} (hsm : SmoothOfRelativeDimension d A.hom)
    {V : A.left.Opens} {w : ι → Γ(A.left, V)} {m : ℤ → Matrix ι ι (of L)}
    (hw : New.IsLieChart A (genericBase L) V w m) {t : (L →+* ℂ) → ι → ℂ}
    (ht : ∀ σ τ, t σ τ ≠ 0)
    (h_per : ∀ σ : L →+* ℂ, IsPeriodDatum A w σ (Matrix.diagonal (t σ)) 1) :
    HasHeight A :=
  hasHeight_of_isPeriodDatum hsm hw (P := fun σ ↦ Matrix.diagonal (t σ))
    (fun σ ↦ by
      rw [Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun τ _ ↦ ht σ τ)
    (κ := fun _ ↦ 1) (fun _ ↦ one_pos) h_per

/-- **The marked determinant identity for the height of the physical CM variety.** Let `A_s` be
an abelian scheme over `𝓞 L` with an additive isomorphism from
`P.cmVariety s` to its complex fibre at the inclusion `L ⊆ ℂ`. If in a chart `w` indexed by
`P.Φ s` the coordinate vectors are integral tangent vectors, `(diag t, 1)` are period data at
every embedding with `μ_emb = log |t|²`, and the index of the coordinate lattice in the Lie
lattice is `stageDiscrCorrection P s`, then the sum of the means of the scale table is
`2 · cmVarietyHeight P s + stageDiscrCorrection P s`. -/
theorem detHeight_of_cmVarietyHeight (P : New.Parameters k) (s : ℕ)
    {L : IntermediateField ℚ ℂ} [NumberField L] (μ_emb : (L →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    {A_s : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A_s]
    (e : P.cmVariety s ≅ (Over.pullback (complexBase L.val.toRingHom)).obj A_s)
    [IsAdditive e.hom]
    {d : ℕ} (hsm : SmoothOfRelativeDimension d A_s.hom)
    {V : A_s.left.Opens} {w : P.Φ s → Γ(A_s.left, V)} {m : ℤ → Matrix (P.Φ s) (P.Φ s) (of L)}
    (hw : New.IsLieChart A_s (genericBase L) V w m)
    {t : (L →ₐ[ℚ] ℂ) → P.Φ s → ℂ} (ht : ∀ emb τ, t emb τ ≠ 0)
    (hμ : ∀ emb τ, μ_emb emb τ = Real.log (‖t emb τ‖ ^ 2))
    (h_per : ∀ σ : L →+* ℂ,
      IsPeriodDatum A_s w σ (Matrix.diagonal (t (RingHom.equivRatAlgHom L ℂ σ))) 1)
    (h_int : ∀ τ : P.Φ s, (Pi.single τ 1 : P.Φ s → L) ∈ lieLattice A_s w)
    (h_idx :
      2 * Real.log ((Submodule.span (𝓞 L) (Set.range fun τ : P.Φ s ↦
        (Pi.single τ 1 : P.Φ s → L))).toAddSubgroup.relIndex
          (lieLattice A_s w).toAddSubgroup : ℝ) / Module.finrank ℚ L =
        stageDiscrCorrection P s) :
    ∑ τ : P.Φ s, New.avgOverComplexEmbs L (fun emb ↦ μ_emb emb τ) =
      2 * cmVarietyHeight P s + stageDiscrCorrection P s := by
  have hAs : HasHeight A_s :=
    hasHeight_of_isPeriodDatum_diagonal hsm hw
      (t := fun σ ↦ t (RingHom.equivRatAlgHom L ℂ σ)) (fun σ τ ↦ ht _ τ) h_per
  have hsum : ∑ τ : P.Φ s, New.avgOverComplexEmbs L (fun emb ↦ μ_emb emb τ) =
      ∑ τ : P.Φ s, New.avgOverComplexEmbs L (fun emb ↦ Real.log (‖t emb τ‖ ^ 2)) :=
    Finset.sum_congr rfl fun τ _ ↦ by
      congr 1; ext emb; exact hμ emb τ
  rw [hsum, sum_avgOverComplexEmbs_log_sq_norm_eq hsm hw ht h_per h_int, h_idx,
    cmVarietyHeight_eq P s L.val.toRingHom hAs e]

/-- **`hμ_det` on `M.height Φ_vac` from (M1)–(M3) and a complex stable-product isomorphism.**
carbon-4's `detHeight_of_faltingsHeight_marked_of_stableProductIso` with the integral
isomorphism of the iterated products replaced by one complex group scheme `Y` that is the
complex fibre of both iterated products. -/
theorem detHeight_of_faltingsHeight_marked_of_stableProduct_complexFibre
    (P : New.Parameters k) (s : ℕ) (M : ERH.BottomCMModelFamily P)
    {L : IntermediateField ℚ ℂ} [NumberField L] (μ_emb : (L →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    {A_s : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A_s]
    {d : ℕ} (hsm : SmoothOfRelativeDimension d A_s.hom)
    {V : A_s.left.Opens} {w : P.Φ s → Γ(A_s.left, V)} {m : ℤ → Matrix (P.Φ s) (P.Φ s) (of L)}
    (hw : New.IsLieChart A_s (genericBase L) V w m)
    {t : (L →ₐ[ℚ] ℂ) → P.Φ s → ℂ} (ht : ∀ emb τ, t emb τ ≠ 0)
    (hμ : ∀ emb τ, μ_emb emb τ = Real.log (‖t emb τ‖ ^ 2))
    (h_per : ∀ σ : L →+* ℂ,
      IsPeriodDatum A_s w σ (Matrix.diagonal (t (RingHom.equivRatAlgHom L ℂ σ))) 1)
    (h_int : ∀ τ : P.Φ s, (Pi.single τ 1 : P.Φ s → L) ∈ lieLattice A_s w)
    (h_idx :
      2 * Real.log ((Submodule.span (𝓞 L) (Set.range fun τ : P.Φ s ↦
        (Pi.single τ 1 : P.Φ s → L))).toAddSubgroup.relIndex
          (lieLattice A_s w).toAddSubgroup : ℝ) / Module.finrank ℚ L =
        stageDiscrCorrection P s)
    (σ_s : L →+* ℂ) (σ_bot : M.K P.vacuumBottomCMType →+* ℂ)
    {m_pow : ℕ} (hm_pow : 0 < m_pow) {Y : Over (Spec (of ℂ))} [New.AddObj Y]
    {p : (Over.map (complexBase σ_s)).obj Y ⟶ iterProd A_s (m_pow - 1)}
    {q : (Over.map (complexBase σ_bot)).obj Y ⟶
      iterProd (M.A P.vacuumBottomCMType) (Module.finrank P.F (P.E s) * m_pow - 1)}
    (hp : IsGroupBaseChange (R := ℤ) (complexBase σ_s) p)
    (hq : IsGroupBaseChange (R := ℤ) (complexBase σ_bot) q) :
    ∑ τ : P.Φ s, New.avgOverComplexEmbs L (fun emb ↦ μ_emb emb τ) =
      2 * (Module.finrank P.F (P.E s) : ℝ) * M.height P.vacuumBottomCMType +
        stageDiscrCorrection P s := by
  have hAs : HasHeight A_s :=
    hasHeight_of_isPeriodDatum_diagonal hsm hw
      (t := fun σ ↦ t (RingHom.equivRatAlgHom L ℂ σ)) (fun σ τ ↦ ht _ τ) h_per
  have h_serre : faltingsHeight A_s =
      (Module.finrank P.F (P.E s) : ℝ) * M.height P.vacuumBottomCMType :=
    M.faltingsHeight_eq_finrank_mul_of_stableProduct_complexFibre s σ_s σ_bot hAs hm_pow hp hq
  have hsum : ∑ τ : P.Φ s, New.avgOverComplexEmbs L (fun emb ↦ μ_emb emb τ) =
      ∑ τ : P.Φ s, New.avgOverComplexEmbs L (fun emb ↦ Real.log (‖t emb τ‖ ^ 2)) :=
    Finset.sum_congr rfl fun τ _ ↦ by
      congr 1; ext emb; exact hμ emb τ
  rw [hsum, sum_avgOverComplexEmbs_log_sq_norm_eq hsm hw ht h_per h_int, h_idx, h_serre]
  ring

/-- **The endpoint's `hμ_det` on `M.height Φ_vac`, from the shared objects.** For one integral
model `A_s` of `P.cmVariety s` with the contract (M1)–(M3), and an additive isomorphism of
complex varieties `(P.cmVariety s)^m ≅ ((M.A Φ_vac)_ℂ)^{[P.E s : P.F] m}`:
`∑ τ, avg μ_emb(·, τ) = 2 [P.E s : P.F] · M.height Φ_vac + stageDiscrCorrection P s`. -/
theorem detHeight_of_cmVariety_and_complex_stableProductIso (P : New.Parameters k) (s : ℕ)
    (M : ERH.BottomCMModelFamily P)
    {L : IntermediateField ℚ ℂ} [NumberField L] (μ_emb : (L →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    {A_s : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A_s]
    (e : P.cmVariety s ≅ (Over.pullback (complexBase L.val.toRingHom)).obj A_s)
    [IsAdditive e.hom]
    {d : ℕ} (hsm : SmoothOfRelativeDimension d A_s.hom)
    {V : A_s.left.Opens} {w : P.Φ s → Γ(A_s.left, V)} {m : ℤ → Matrix (P.Φ s) (P.Φ s) (of L)}
    (hw : New.IsLieChart A_s (genericBase L) V w m)
    {t : (L →ₐ[ℚ] ℂ) → P.Φ s → ℂ} (ht : ∀ emb τ, t emb τ ≠ 0)
    (hμ : ∀ emb τ, μ_emb emb τ = Real.log (‖t emb τ‖ ^ 2))
    (h_per : ∀ σ : L →+* ℂ,
      IsPeriodDatum A_s w σ (Matrix.diagonal (t (RingHom.equivRatAlgHom L ℂ σ))) 1)
    (h_int : ∀ τ : P.Φ s, (Pi.single τ 1 : P.Φ s → L) ∈ lieLattice A_s w)
    (h_idx :
      2 * Real.log ((Submodule.span (𝓞 L) (Set.range fun τ : P.Φ s ↦
        (Pi.single τ 1 : P.Φ s → L))).toAddSubgroup.relIndex
          (lieLattice A_s w).toAddSubgroup : ℝ) / Module.finrank ℚ L =
        stageDiscrCorrection P s)
    {m_pow : ℕ} (hm_pow : 0 < m_pow)
    (ε : iterProd (P.cmVariety s) (m_pow - 1) ≅
      iterProd ((Over.pullback (complexBase (M.embK P.vacuumBottomCMType))).obj
        (M.A P.vacuumBottomCMType)) (Module.finrank P.F (P.E s) * m_pow - 1))
    [IsAdditive ε.hom] :
    ∑ τ : P.Φ s, New.avgOverComplexEmbs L (fun emb ↦ μ_emb emb τ) =
      2 * (Module.finrank P.F (P.E s) : ℝ) * M.height P.vacuumBottomCMType +
        stageDiscrCorrection P s := by
  rw [detHeight_of_cmVarietyHeight P s μ_emb e hsm hw ht hμ h_per h_int h_idx,
    cmVarietyHeight_eq_finrank_mul_of_complex_stableProductIso P s M L.val.toRingHom hsm e
      hm_pow ε]
  ring

end ERH.MarkedCotangent
