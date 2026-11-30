import Lib.CM.Colmez.FaltingsHeightMarked
import Lib.CM.Colmez.IsogenyFormula
import Lib.CM.Colmez.PeriodAction
import New.Derivatives.Vacuum.PeriodDatumOfRealLattice
import New.Derivatives.Vacuum.MarkedCotangentOfFaltingsHeight
import New.Derivatives.Vacuum.HeightWithoutEmbedding
import New.Derivatives.Vacuum.MarkedCotangentHeight

/-!
# Bridge from Geometric Faltings Height (`FaltingsHeightMarked`, `IsogenyFormula`, `ProductHeight`, `PeriodDatumOfRealLattice`, `PeriodAction`) to `avgOverComplexEmbs`, `hμ_const`, `hμ_det`, & `hμ_avg`

Bridges Team E T4's ONE geometric Faltings-height library (`Lib.CM.Colmez.{FaltingsHeightMarked,
IsogenyFormula, ProductHeight, PeriodAction}`, `New.Derivatives.Vacuum.{RealLatticeCovolume,
PeriodDatumOfRealLattice, MarkedCotangentOfFaltingsHeight}`, authors `erh-14`, `erh-15`) directly
into Team CONJUGATE DATUM's `New.avgOverComplexEmbs` and flagship
`EndpointInputs.main_of_thetaModel_cubicalSections` (`hμ_const`, `hμ_det`, `hμ_avg`):

1. **`New.Arakelov.sum_avgOverComplexEmbs_log_sq_norm_eq`:**
   Delegates directly to `erh-14`'s `ERH.MarkedCotangent.sum_avgOverComplexEmbs_eq_of_isPeriodDatum`
   for `L : IntermediateField ℚ ℂ`, `[NumberField L]`:
   `∑ τ : ι, New.avgOverComplexEmbs L (fun emb ↦ Real.log (‖t emb τ‖ ^ 2)) = 2 * faltingsHeight A + 2 * Real.log [L : 𝓞_L^ι] / Module.finrank ℚ L`.
2. **`New.Arakelov.faltingsHeight_sub_eq_of_hom`:**
   Function-level isogeny formula directly on `faltingsHeight B - faltingsHeight A` for smooth
   projectively embedded abelian schemes `A, B / Spec (𝓞 K)` with an additive morphism `f : A ⟶ B`
   having bijective generic tangent map `tangentMapₗ`.
3. **`New.Arakelov.isPeriodDatum_diagonal_one_of_realLattice` & `pairwise_distinct_cmEmb_ringOfIntegers`:**
   Combines `erh-14`'s `RealLatticeCovolume` (`N1`: `covolume_realLattice = π^g`),
   `PeriodDatumOfRealLattice` (`M2a`: `κ = 1`), and `PeriodAction` (`eq_zero_of_equivariant_diagonal`):
   for ANY `O`-eigen-chart `z` indexed by `InfinitePlace E × Unit` and ANY `O`-equivariant
   `Uniformisation` of `(A)_σ` with `u.lattice = realLattice E Unit`, the canonical derivative-inverse
   table `t i := (fderiv ℂ (fun v ↦ ofSection (z i) (of ℂ) (e v).left) 0 (Pi.single i 1))⁻¹` is
   automatically nonzero and gives `IsPeriodDatum A z σ (Matrix.diagonal t) 1` (ZERO assumed `t`,
   ZERO assumed `κ = 1`, ZERO assumed `Matrix.diagonal`, ZERO assumed `IsPeriodDatum`!).
4. **`ERH.MarkedCotangent.detHeight_of_faltingsHeight_marked`,
   `detHeight_of_faltingsHeight_marked_of_stableProductIso`, &
   `detHeight_of_eigenChart_realLattice_uniformisation`:**
   Discharges `hμ_det` directly on `M.height P.vacuumBottomCMType = New.Arakelov.faltingsHeight (M.A P.vacuumBottomCMType)`
   (ZERO `SerreTensorHeight`, ZERO `h_serre`, ZERO `κ = 1`, ZERO `IsPeriodDatum`, ZERO `Matrix.diagonal`,
   ZERO free `t`!).
5. **`ERH.MarkedCotangent.avgOverComplexEmbs_const_of_stagePlace_{normOne,unit}_equivariant`:**
   Discharges `hμ_const` whenever the marked tangent scales `t` transform up to any norm-1
   algebraic element `u : L` (in particular any global unit `u : (𝓞 L)ˣ`) under
   `ERH.ConjugateDatum.exists_aut_and_gal_map_stagePlace`.
6. **`ERH.MarkedCotangent.avgOverComplexEmbs_eq_neg_log_bigOmega_of_faltingsHeight_detHeight`,
   `avgOverComplexEmbs_eq_neg_log_bigOmega_of_marked_and_stableProductIso`, &
   `avgOverComplexEmbs_eq_neg_log_bigOmega_of_eigenChart_realLattice_uniformisation`:**
   `SerreTensorHeight`-free, `YuanZhangMarked`-free end-to-end height bridge on `erh-14`'s ONE
   geometric height into `carbon-5`'s `eventually_hasOneSidedConjugateDatum_of_rawShimura_and_stage_bound`.

**Next consumer:** `ConjugateDatum.lean` (`carbon-5`), `EndpointInputs.main_of_thetaModel_cubicalSections`
(`carbon-7`), `MarkedCotangentHeight.lean` (`carbon-21`), Team E T4 (`#1859`, `erh-14`/`erh-15`/`erh-1`),
and Team CONJUGATE DATUM's aggregator (`ConjugateAll.lean`).
-/

noncomputable section

open CategoryTheory AlgebraicGeometry CommRingCat NumberField Module MeasureTheory
open scoped Classical

namespace New.Arakelov

/-- **`avgOverComplexEmbs` form of `erh-14`'s `sum_mean_log_normSq_eq` (`ORDER-0012`, `#1859`):**
delegates directly to `ERH.MarkedCotangent.sum_avgOverComplexEmbs_eq_of_isPeriodDatum`. -/
theorem sum_avgOverComplexEmbs_log_sq_norm_eq
    {L : IntermediateField ℚ ℂ} [NumberField L]
    {A : Over (Spec (of (𝓞 L)))} [AddObj A]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {V : A.left.Opens} {z : ι → Γ(A.left, V)} {m : ℤ → Matrix ι ι (of L)}
    {d : ℕ} (hsm : SmoothOfRelativeDimension d A.hom)
    (hz : IsLieChart A (genericBase L) V z m)
    {t : (L →ₐ[ℚ] ℂ) → ι → ℂ} (ht : ∀ emb τ, t emb τ ≠ 0)
    (h_per : ∀ σ : L →+* ℂ,
      IsPeriodDatum A z σ (Matrix.diagonal (t (RingHom.equivRatAlgHom L ℂ σ))) 1)
    (h : ∀ i, (Pi.single i 1 : ι → L) ∈ lieLattice A z) :
    ∑ τ : ι, New.avgOverComplexEmbs L (fun emb ↦ Real.log (‖t emb τ‖ ^ 2)) =
      2 * faltingsHeight A +
        2 * Real.log ((Submodule.span (𝓞 L) (Set.range fun i : ι ↦
          (Pi.single i 1 : ι → L))).toAddSubgroup.relIndex
            (lieLattice A z).toAddSubgroup : ℝ) / Module.finrank ℚ L := by
  exact ERH.MarkedCotangent.sum_avgOverComplexEmbs_eq_of_isPeriodDatum hsm hz
    (t := fun σ τ ↦ t (RingHom.equivRatAlgHom L ℂ σ) τ) (fun σ τ ↦ ht _ τ) h_per h
    (fun emb τ ↦ by rw [Complex.normSq_eq_norm_sq]; rfl)

/-- **Function-level isogeny formula directly on `New.Arakelov.faltingsHeight`:**
for smooth projectively embedded abelian schemes `A, B / Spec (𝓞 K)` and an additive morphism
`f : A ⟶ B` with bijective generic tangent map `tangentMapₗ`:
`faltingsHeight B - faltingsHeight A = (½ ∑_σ log #ker f_σ - log [L_B : M_f L_A]) / [K : ℚ]`. -/
theorem faltingsHeight_sub_eq_of_hom
    {K : Type} [Field K] [NumberField K]
    {A B : Over (Spec (of (𝓞 K)))} [IsAbelianScheme A] [IsAbelianScheme B]
    {κA κB : Type} [Finite κA] [Finite κB]
    {NA : LineBundle A.left κA} {NB : LineBundle B.left κB}
    (hNA : NA.IsProjEmbedding A.hom) (hNB : NB.IsProjEmbedding B.hom)
    {d d' : ℕ} (hsmA : SmoothOfRelativeDimension d A.hom)
    (hsmB : SmoothOfRelativeDimension d' B.hom)
    {n : ℕ} {V : A.left.Opens} {z : Fin n → Γ(A.left, V)} {m : ℤ → Matrix (Fin n) (Fin n) (of K)}
    {V' : B.left.Opens} {z' : Fin n → Γ(B.left, V')} {m' : ℤ → Matrix (Fin n) (Fin n) (of K)}
    (hz : IsLieChart A (genericBase K) V z m)
    (hz' : IsLieChart B (genericBase K) V' z' m')
    (f : A ⟶ B) [IsAdditive f]
    (hT : Function.Bijective (tangentMapₗ f z' hz hz' (genDualBase_eq K))) :
    faltingsHeight B - faltingsHeight A =
      ((1 / 2) * ∑ σ : K →+* ℂ,
          Real.log (Nat.card (compHom f (T := Over.mk (complexBase σ))).ker) -
        Real.log (((lieLattice A z).map
          ((tangentMapₗ f z' hz hz' (genDualBase_eq K)).restrictScalars (𝓞 K))).toAddSubgroup.relIndex
            (lieLattice B z').toAddSubgroup)) / Module.finrank ℚ K := by
  have hA : IsFaltingsHeight A z (faltingsHeight A) :=
    isFaltingsHeight_faltingsHeight_of_isProjEmbedding hNA hsmA hz
  have hB : IsFaltingsHeight B z' (faltingsHeight B) :=
    isFaltingsHeight_faltingsHeight_of_isProjEmbedding hNB hsmB hz'
  exact IsFaltingsHeight.sub_eq_of_hom f hsmA hsmB hz hz' hT hA hB

/-- **`O`-equivariance of `fibrePointEquiv`:** when `p` is an `O`-linear group base change along
`complexBase σ`, `fibrePointEquiv hp` commutes with scalar multiplication by `a : O`. -/
lemma fibrePointEquiv_smul {K : Type} [Field K] [NumberField K]
    {A : Over (Spec (of (𝓞 K)))} [AddObj A] {O : Type} [Ring O] [ModuleObj O A]
    {σ : K →+* ℂ} {A' : Over (Spec (of ℂ))} [AddObj A'] [ModuleObj O A']
    {p : (Over.map (complexBase σ)).obj A' ⟶ A}
    (hp : IsGroupBaseChange (complexBase σ) (R := O) p) (a : O) (x : ComplexPoint A') :
    fibrePointEquiv hp (a • x) = a • fibrePointEquiv hp x := by
  simp [fibrePointEquiv, ModuleObj.comp_smul]

/-- **Canonical diagonal period datum with `κ = 1` from an `O`-eigen-chart and an `O`-equivariant
`realLattice` uniformisation (`erh-14` `RealLatticeCovolume` + `PeriodDatumOfRealLattice` +
`PeriodAction`):**
without assuming `κ = 1`, `IsPeriodDatum`, `Matrix.diagonal`, or any free scale vector `t`,
proves that the canonical inverse-derivative vector
`t i := (fderiv ℂ (fun v ↦ PointFn.ofSection (z i) (of ℂ) (fibrePointEquiv hp (u.expMap v)).left) 0 (Pi.single i 1))⁻¹`
has `∀ i, t i ≠ 0` and satisfies `IsPeriodDatum A z σ (Matrix.diagonal t) 1`! -/
theorem isPeriodDatum_diagonal_one_of_realLattice_with_derivative
    {K : Type} [Field K] [NumberField K] {A : Over (Spec (of (𝓞 K)))} [AddObj A]
    {O : Type} [Ring O] [ModuleObj O A] {σ : K →+* ℂ}
    {A' : Over (Spec (of ℂ))} [AddObj A'] [ModuleObj O A']
    {p : (Over.map (complexBase σ)).obj A' ⟶ A}
    {E : Type} [Field E] [CMType E] [WeilData E]
    {V : A.left.Opens} {z : InfinitePlace E × Unit → Γ(A.left, V)}
    {m : O → Matrix (InfinitePlace E × Unit) (InfinitePlace E × Unit) (of K)}
    (hz : IsLieChart A (genericBase K) V z m)
    (hp : IsGroupBaseChange (complexBase σ) (R := O) p)
    (u : Uniformisation A' (InfinitePlace E × Unit → ℂ))
    (hlat : u.lattice = realLattice E Unit)
    (χ : O → InfinitePlace E × Unit → ℂ)
    (hm : ∀ a, (m a).map σ = Matrix.diagonal (χ a))
    (hR : ∀ a v, u.expMap ((Matrix.diagonal (χ a)).mulVec v) = a • u.expMap v)
    (hχ : ∀ i j : InfinitePlace E × Unit, i ≠ j → ∃ a : O, χ a i ≠ χ a j) :
    let e : (InfinitePlace E × Unit → ℂ) →+ (Over.mk (complexBase σ) ⟶ A) :=
      (fibrePointEquiv hp).toAddMonoidHom.comp u.expMap
    let t : InfinitePlace E × Unit → ℂ := fun i ↦
      (fderiv ℂ (fun v ↦ PointFn.ofSection (z i) (of ℂ) (e v).left) 0 (Pi.single i 1))⁻¹
    (∀ i, t i ≠ 0) ∧ IsPeriodDatum A z σ (Matrix.diagonal t) 1 ∧
      ∀ w i, fderiv ℂ (fun v ↦ PointFn.ofSection (z i) (of ℂ) (e v).left) 0
        ((Matrix.diagonal t).mulVec w) = w i := by
  intro e t
  have h_left (v : InfinitePlace E × Unit → ℂ) :
      (e v).left = atGeneric u.expMap v ≫ p.left := by
    change (fibrePointEquiv hp (u.expMap v)).left = _
    rw [fibrePointEquiv_left]
    rfl
  have h_fun : (fun v ↦ (e v).left) = fun v ↦ atGeneric u.expMap v ≫ p.left := funext h_left
  have h_ker (w : InfinitePlace E × Unit → ℂ) : e w = 0 ↔ w ∈ u.lattice := by
    change fibrePointEquiv hp (u.expMap w) = 0 ↔ _
    rw [map_eq_zero_iff _ (fibrePointEquiv hp).injective, u.eq_zero_iff]
  have h_hol (w : InfinitePlace E × Unit → ℂ) : HolomorphicAt (fun v ↦ (e v).left) w := by
    rw [h_fun]
    exact (u.holomorphicAt w).comp_hom p.left
  have h_imm : IsHolomorphicImmersionAt (fun v ↦ (e v).left) 0 := by
    rw [h_fun]
    exact u.isHolomorphicImmersionAt_of_isPullback hp.isPullback 0
  have h_univ {W : Type} [FinComplexSpace W] (γ : W →+ (Over.mk (complexBase σ) ⟶ A))
      (hγ : HolomorphicAt (fun v ↦ (γ v).left) 0) :
      ∃ F : W →L[ℂ] (InfinitePlace E × Unit → ℂ), ∀ v, e (F v) = γ v := by
    let γ' : W →+ ComplexPoint A' := (fibrePointEquiv hp).symm.toAddMonoidHom.comp γ
    have hγ'_left (v : W) : (γ' v).left ≫ p.left = (γ v).left := by
      rw [← fibrePointEquiv_left hp]
      exact congrArg CommaMorphism.left ((fibrePointEquiv hp).apply_symm_apply (γ v))
    have hγ'_hol : HolomorphicAt (atGeneric γ') 0 := by
      refine HasGermAt.of_complexFibre hp.isPullback (φ := fun v ↦ (γ' v).left)
        (fun v ↦ ?_) ?_
      · simp
      · rw [show (fun v ↦ (γ' v).left ≫ p.left) = fun v ↦ (γ v).left from funext hγ'_left]
        exact hγ
    obtain ⟨F, hF⟩ := u.universal γ' hγ'_hol
    refine ⟨F, fun v ↦ ?_⟩
    change fibrePointEquiv hp (u.expMap (F v)) = γ v
    rw [hF v]
    exact (fibrePointEquiv hp).apply_symm_apply (γ v)
  obtain ⟨D, hD, -⟩ := exists_fundamentalDomain u.lattice
  have hD_vol : volume D = ENNReal.ofReal (Real.pi ^ Fintype.card (InfinitePlace E)) := by
    have hD' : IsAddFundamentalDomain (realLattice E Unit).toAddSubgroup D volume := by
      rw [← hlat]
      exact hD
    exact covolume_realLattice hD'
  have h_card : Fintype.card (InfinitePlace E × Unit) = Fintype.card (InfinitePlace E) := by
    rw [Fintype.card_prod, Fintype.card_unit, mul_one]
  have hκ : (1 : ℝ) ^ Fintype.card (InfinitePlace E × Unit) =
      Real.pi ^ Fintype.card (InfinitePlace E × Unit) / (volume D).toReal := by
    rw [hD_vol, ENNReal.toReal_ofReal (pow_pos Real.pi_pos _).le, h_card, one_pow,
      div_self (pow_pos Real.pi_pos _).ne']
  let J := LinearEquiv.ofInjectiveEndo (chartDeriv z σ e)
    (chartDeriv_injective (O := O) hz σ e h_imm)
  have hJ (w : InfinitePlace E × Unit → ℂ) : chartDeriv z σ e (J.symm w) = w :=
    J.apply_symm_apply w
  let Pm : Matrix (InfinitePlace E × Unit) (InfinitePlace E × Unit) ℂ :=
    LinearMap.toMatrix' (J.symm : (InfinitePlace E × Unit → ℂ) →ₗ[ℂ]
      (InfinitePlace E × Unit → ℂ))
  have hP_det : Pm.det ≠ 0 := by
    have h_mul : Pm * LinearMap.toMatrix' (J : (InfinitePlace E × Unit → ℂ) →ₗ[ℂ]
        (InfinitePlace E × Unit → ℂ)) = 1 := by
      rw [← LinearMap.toMatrix'_comp, LinearEquiv.symm_comp, LinearMap.toMatrix'_id]
    exact Matrix.det_ne_zero_of_right_inverse h_mul
  have h_der (w : InfinitePlace E × Unit → ℂ) (i : InfinitePlace E × Unit) :
      fderiv ℂ (fun v ↦ PointFn.ofSection (z i) (of ℂ) (e v).left) 0 (Pm.mulVec w) = w i := by
    rw [LinearMap.toMatrix'_mulVec, ← chartDeriv_apply]
    exact congrFun (hJ w) i
  have hR_e (a : O) (v : InfinitePlace E × Unit → ℂ) :
      e ((Matrix.diagonal (χ a)).mulVec v) = a • e v := by
    change fibrePointEquiv hp (u.expMap ((Matrix.diagonal (χ a)).mulVec v)) =
      a • fibrePointEquiv hp (u.expMap v)
    rw [hR a v, fibrePointEquiv_smul hp]
  have h_off (i j : InfinitePlace E × Unit) (hij : i ≠ j) : Pm i j = 0 :=
    eq_zero_of_equivariant_diagonal hz σ e (h_hol 0) hP_det h_der χ hm hR_e (hχ i j hij)
  have hPm_diag : Pm = Matrix.diagonal (fun i ↦ Pm i i) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, h_off i j hij]
  have hPm_ne (i : InfinitePlace E × Unit) : Pm i i ≠ 0 := by
    rw [hPm_diag, Matrix.det_diagonal] at hP_det
    exact Finset.prod_ne_zero_iff.1 hP_det i (Finset.mem_univ i)
  have hPm_eq_t (i : InfinitePlace E × Unit) : Pm i i = t i := by
    have hmul : Pm.mulVec (Pi.single i 1) = Pm i i • Pi.single i 1 := by
      ext j
      rw [hPm_diag, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
      by_cases hji : j = i
      · subst hji; simp
      · simp [Pi.single_eq_of_ne hji]
    have h1 := h_der (Pi.single i 1) i
    rw [hmul, ContinuousLinearMap.map_smul, Pi.single_eq_same, smul_eq_mul] at h1
    have hderiv_ne : fderiv ℂ (fun v ↦ PointFn.ofSection (z i) (of ℂ) (e v).left) 0
        (Pi.single i 1) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at h1
      exact zero_ne_one h1
    exact eq_inv_of_mul_eq_one_left h1
  have hPm_eq : Pm = Matrix.diagonal t := by
    rw [hPm_diag]
    congr 1
    funext i
    exact hPm_eq_t i
  have read (w) (i) := h_der w i
  rw [hPm_eq] at read
  refine ⟨fun i ↦ by rw [← hPm_eq_t i]; exact hPm_ne i, ⟨
    e, u.lattice, D, h_ker, (fibrePointEquiv hp).surjective.comp u.surjective, h_hol, hD, hκ,
    read, inferInstance, h_univ⟩, read⟩

/-- The canonical marked scales give the period datum of covolume one. -/
theorem isPeriodDatum_diagonal_one_of_realLattice
    {K : Type} [Field K] [NumberField K] {A : Over (Spec (of (𝓞 K)))} [AddObj A]
    {O : Type} [Ring O] [ModuleObj O A] {σ : K →+* ℂ}
    {A' : Over (Spec (of ℂ))} [AddObj A'] [ModuleObj O A']
    {p : (Over.map (complexBase σ)).obj A' ⟶ A}
    {E : Type} [Field E] [CMType E] [WeilData E]
    {V : A.left.Opens} {z : InfinitePlace E × Unit → Γ(A.left, V)}
    {m : O → Matrix (InfinitePlace E × Unit) (InfinitePlace E × Unit) (of K)}
    (hz : IsLieChart A (genericBase K) V z m)
    (hp : IsGroupBaseChange (complexBase σ) (R := O) p)
    (u : Uniformisation A' (InfinitePlace E × Unit → ℂ))
    (hlat : u.lattice = realLattice E Unit)
    (χ : O → InfinitePlace E × Unit → ℂ)
    (hm : ∀ a, (m a).map σ = Matrix.diagonal (χ a))
    (hR : ∀ a v, u.expMap ((Matrix.diagonal (χ a)).mulVec v) = a • u.expMap v)
    (hχ : ∀ i j : InfinitePlace E × Unit, i ≠ j → ∃ a : O, χ a i ≠ χ a j) :
    let e : (InfinitePlace E × Unit → ℂ) →+ (Over.mk (complexBase σ) ⟶ A) :=
      (fibrePointEquiv hp).toAddMonoidHom.comp u.expMap
    let t : InfinitePlace E × Unit → ℂ := fun i ↦
      (fderiv ℂ (fun v ↦ PointFn.ofSection (z i) (of ℂ) (e v).left) 0 (Pi.single i 1))⁻¹
    (∀ i, t i ≠ 0) ∧ IsPeriodDatum A z σ (Matrix.diagonal t) 1 := by
  obtain ⟨nonzero, period, _⟩ := isPeriodDatum_diagonal_one_of_realLattice_with_derivative
    hz hp u hlat χ hm hR hχ
  exact ⟨nonzero, period⟩

/-- **Automatic distinctness of CM embeddings on `𝓞 E`:** for any CM field `E` and any bijection
`π : InfinitePlace E ≃ InfinitePlace E`, the characters `a : 𝓞 E ↦ Φ (π i.1) (a : E)` are
pairwise distinct on `InfinitePlace E × Unit`. -/
lemma pairwise_distinct_cmEmb_ringOfIntegers {E : Type} [Field E] [CMType E]
    (π : InfinitePlace E ≃ InfinitePlace E) (i j : InfinitePlace E × Unit) (hij : i ≠ j) :
    ∃ a : 𝓞 E, Φ (π i.1) (a : E) ≠ Φ (π j.1) (a : E) := by
  by_contra h_all
  push Not at h_all
  have hring : Φ (π i.1) = Φ (π j.1) := by
    refine RingHom.ext fun x ↦ ?_
    obtain ⟨⟨a, d⟩, hxd⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 E)) x
    have hda : (algebraMap (𝓞 E) E a : E) = x * algebraMap (𝓞 E) E d.1 := hxd.symm
    have h1 : Φ (π i.1) (a : E) = Φ (π i.1) x * Φ (π i.1) (d.1 : E) := by
      simpa only [map_mul] using congrArg (Φ (π i.1)) hda
    have h2 : Φ (π j.1) (a : E) = Φ (π j.1) x * Φ (π j.1) (d.1 : E) := by
      simpa only [map_mul] using congrArg (Φ (π j.1)) hda
    have hd_ne : (d.1 : E) ≠ 0 := by
      intro hd0
      exact nonZeroDivisors.ne_zero d.2 (Subtype.ext hd0)
    have hΦd_ne : Φ (π j.1) (d.1 : E) ≠ 0 := (map_ne_zero (Φ (π j.1))).2 hd_ne
    have hmul_eq : Φ (π i.1) x * Φ (π j.1) (d.1 : E) = Φ (π j.1) x * Φ (π j.1) (d.1 : E) := by
      rw [← h_all d.1, ← h1, h_all a, h2, h_all d.1]
    exact mul_right_cancel₀ hΦd_ne hmul_eq
  have hplace : π i.1 = π j.1 := by
    simpa only [mk_Φ] using congrArg InfinitePlace.mk hring
  exact hij (Prod.ext (π.injective hplace) (Subsingleton.elim _ _))

end New.Arakelov

namespace ERH.MarkedCotangent

open New New.Arakelov

/-- **Direct discharge of `hμ_det` directly on `M.height P.vacuumBottomCMType` (ZERO `SerreTensorHeight`
and ZERO `h_serre`!) from `(M1)–(M3)` + the integral stable-product isomorphism (Node (S)):**
combines `sum_avgOverComplexEmbs_log_sq_norm_eq` (`erh-14` B4) with
`BottomCMModelFamily.faltingsHeight_eq_finrank_mul_of_stableProductIso` (`erh-14` B5 + Node (S)). -/
theorem detHeight_of_faltingsHeight_marked_of_stableProductIso
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : New.Parameters k) (s : ℕ) (M : ERH.BottomCMModelFamily P)
    {L : IntermediateField ℚ ℂ} [NumberField L]
    (μ_emb : (L →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    {A_s : Over (Spec (of (𝓞 L)))} [New.AddObj A_s]
    {d : ℕ} (hsm : SmoothOfRelativeDimension d A_s.hom)
    (hemb : Variety.HasProjEmbedding A_s.hom)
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
    {L' : Type} [Field L'] [NumberField L']
    (φ_s : L →+* L') (φ_bot : M.K P.vacuumBottomCMType →+* L')
    {A_s' A_bot' : Over (Spec (of (𝓞 L')))} [New.AddObj A_s'] [New.AddObj A_bot']
    {p_s : (Over.map (New.Arakelov.intBaseOfRingHom φ_s)).obj A_s' ⟶ A_s}
    (h_bc_s : New.IsGroupBaseChange (New.Arakelov.intBaseOfRingHom φ_s) (R := ℤ) p_s)
    {p_bot : (Over.map (New.Arakelov.intBaseOfRingHom φ_bot)).obj A_bot' ⟶ M.A P.vacuumBottomCMType}
    (h_bc_bot : New.IsGroupBaseChange (New.Arakelov.intBaseOfRingHom φ_bot) (R := ℤ) p_bot)
    {m_pow : ℕ} (hm_pow : 0 < m_pow)
    {p_iso : (Over.map (𝟙 (Spec (of (𝓞 L'))))).obj (New.Arakelov.iterProd A_s' (m_pow - 1)) ⟶
      New.Arakelov.iterProd A_bot' (Module.finrank P.F (P.E s) * m_pow - 1)}
    (h_iso : New.IsGroupBaseChange (𝟙 (Spec (of (𝓞 L')))) (R := ℤ) p_iso) :
    ∑ τ : P.Φ s, New.avgOverComplexEmbs L (fun emb ↦ μ_emb emb τ) =
      2 * (Module.finrank P.F (P.E s) : ℝ) * M.height P.vacuumBottomCMType +
        stageDiscrCorrection P s := by
  have h_det (σ : L →+* ℂ) :
      (Matrix.diagonal (t (RingHom.equivRatAlgHom L ℂ σ))).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun τ _ ↦ ht _ τ
  have hAs_fh : HasFaltingsHeight A_s := by
    let e := (Fintype.equivFin (P.Φ s)).symm
    have h_iso_fh : IsFaltingsHeight A_s w
        (faltingsHeightInChart A_s w (fun σ ↦ Matrix.diagonal (t (RingHom.equivRatAlgHom L ℂ σ)))
          h_det (fun _ ↦ 1) (fun _ ↦ one_pos)) :=
      ⟨_, h_det, fun _ ↦ 1, fun _ ↦ one_pos, h_per, rfl⟩
    exact ⟨⟨d, hsm⟩, hemb, Fintype.card (P.Φ s), V, w ∘ e, _, _, hw.reindex e,
      h_iso_fh.reindex (lieLattice_fg hsm hw) e⟩
  have h_serre : faltingsHeight A_s =
      (Module.finrank P.F (P.E s) : ℝ) * M.height P.vacuumBottomCMType :=
    M.faltingsHeight_eq_finrank_mul_of_stableProductIso s φ_s φ_bot hAs_fh.hasHeight h_bc_s h_bc_bot
      hm_pow h_iso
  have hsum : ∑ τ : P.Φ s, New.avgOverComplexEmbs L (fun emb ↦ μ_emb emb τ) =
      ∑ τ : P.Φ s, New.avgOverComplexEmbs L (fun emb ↦ Real.log (‖t emb τ‖ ^ 2)) :=
    Finset.sum_congr rfl fun τ _ ↦ by
      congr 1; ext emb; exact hμ emb τ
  rw [hsum, sum_avgOverComplexEmbs_log_sq_norm_eq hsm hw ht h_per h_int, h_idx, h_serre]
  ring

/-- **Place-constancy (`hμ_const`) from norm-1 algebraic equivariance of the marked scale table:**
if under every CM-type-preserving `σ : ℂ ≃+* ℂ` and `g : P.E s ≃ₐ[P.F] P.E s` transporting
`τ₁ ↦ τ₂` (`exists_aut_and_gal_map_stagePlace`), the marked tangent scales satisfy
`‖t (σ ∘ emb) τ₂‖ = ‖emb u‖ * ‖t emb τ₁‖` for some nonzero `u : L` with `|Nm_{L/ℚ}(u)| = 1`
(e.g., any global unit `u : (𝓞 L)ˣ` or root of unity), then
`avgOverComplexEmbs L (log ‖t · τ₁‖²) = avgOverComplexEmbs L (log ‖t · τ₂‖²)`! -/
theorem avgOverComplexEmbs_const_of_stagePlace_normOne_equivariant
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : New.Parameters k) (s : ℕ) {L : IntermediateField ℚ ℂ} [NumberField L]
    (t : (L →ₐ[ℚ] ℂ) → P.Φ s → ℂ) (ht : ∀ emb τ, t emb τ ≠ 0)
    (h_eqv : ∀ (σ : ℂ ≃+* ℂ) (_ : P.PreservesCMType s σ) (g : P.E s ≃ₐ[P.F] P.E s)
      (τ₁ τ₂ : P.Φ s), (∀ x : P.E s, σ (Φ τ₁ x) = Φ τ₂ (g x)) →
      ∃ u : L, u ≠ 0 ∧ |(Algebra.norm ℚ u : ℝ)| = 1 ∧
        ∀ emb : L →ₐ[ℚ] ℂ,
          ‖t ((σ.toRingHom.comp emb.toRingHom).toRatAlgHom) τ₂‖ = ‖emb u‖ * ‖t emb τ₁‖)
    (τ₁ τ₂ : P.Φ s) :
    New.avgOverComplexEmbs L (fun emb ↦ Real.log (‖t emb τ₁‖ ^ 2)) =
      New.avgOverComplexEmbs L (fun emb ↦ Real.log (‖t emb τ₂‖ ^ 2)) := by
  obtain ⟨σ, hσ, g, hmap⟩ := ERH.ConjugateDatum.exists_aut_and_gal_map_stagePlace P s τ₁ τ₂
  obtain ⟨u, hu_ne, hu_norm, hscale⟩ := h_eqv σ hσ g τ₁ τ₂ hmap
  have hstep (emb : L →ₐ[ℚ] ℂ) :
      Real.log (‖t ((σ.toRingHom.comp emb.toRingHom).toRatAlgHom) τ₂‖ ^ 2) =
        Real.log (‖emb u‖ ^ 2) + Real.log (‖t emb τ₁‖ ^ 2) := by
    rw [hscale emb, mul_pow,
      Real.log_mul (pow_ne_zero 2 (norm_ne_zero_iff.2 ((map_ne_zero emb).2 hu_ne)))
        (pow_ne_zero 2 (norm_ne_zero_iff.2 (ht emb τ₁)))]
  have havg_u : New.avgOverComplexEmbs L (fun emb ↦ Real.log (‖emb u‖ ^ 2)) = 0 := by
    rw [avgOverComplexEmbs_log_sq_norm_eq hu_ne, hu_norm, Real.log_one, mul_zero]
  have h2 := ERH.ConjugateDatum.avgOverComplexEmbs_comp_ringEquiv_eq σ
    (fun emb : L →ₐ[ℚ] ℂ ↦ Real.log (‖t emb τ₂‖ ^ 2))
  rw [← h2]
  have hfun : (fun emb : L →ₐ[ℚ] ℂ ↦
        Real.log (‖t ((σ.toRingHom.comp emb.toRingHom).toRatAlgHom) τ₂‖ ^ 2)) =
      (fun emb ↦ Real.log (‖emb u‖ ^ 2)) + (fun emb ↦ Real.log (‖t emb τ₁‖ ^ 2)) := by
    ext emb; exact hstep emb
  rw [hfun, New.avgOverComplexEmbs_add, havg_u, zero_add]

/-- **Unit-equivariance specialization of `hμ_const`:** if `‖t (σ ∘ emb) τ₂‖ = ‖emb (u : L)‖ * ‖t emb τ₁‖`
for an integral unit `u : (𝓞 L)ˣ`, then `hμ_const` holds automatically since `|Nm_{L/ℚ}(u)| = 1`. -/
theorem avgOverComplexEmbs_const_of_stagePlace_unit_equivariant
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : New.Parameters k) (s : ℕ) {L : IntermediateField ℚ ℂ} [NumberField L]
    (t : (L →ₐ[ℚ] ℂ) → P.Φ s → ℂ) (ht : ∀ emb τ, t emb τ ≠ 0)
    (h_eqv : ∀ (σ : ℂ ≃+* ℂ) (_ : P.PreservesCMType s σ) (g : P.E s ≃ₐ[P.F] P.E s)
      (τ₁ τ₂ : P.Φ s), (∀ x : P.E s, σ (Φ τ₁ x) = Φ τ₂ (g x)) →
      ∃ u : (𝓞 L)ˣ, ∀ emb : L →ₐ[ℚ] ℂ,
        ‖t ((σ.toRingHom.comp emb.toRingHom).toRatAlgHom) τ₂‖ =
          ‖emb ((u : 𝓞 L) : L)‖ * ‖t emb τ₁‖)
    (τ₁ τ₂ : P.Φ s) :
    New.avgOverComplexEmbs L (fun emb ↦ Real.log (‖t emb τ₁‖ ^ 2)) =
      New.avgOverComplexEmbs L (fun emb ↦ Real.log (‖t emb τ₂‖ ^ 2)) := by
  refine avgOverComplexEmbs_const_of_stagePlace_normOne_equivariant P s t ht ?_ τ₁ τ₂
  intro σ hσ g τ₁' τ₂' hmap
  obtain ⟨u, hu⟩ := h_eqv σ hσ g τ₁' τ₂' hmap
  have hu_ne : ((u : 𝓞 L) : L) ≠ 0 := by
    intro h0
    exact u.ne_zero (RingOfIntegers.ext h0)
  have hu_norm : |(Algebra.norm ℚ ((u : 𝓞 L) : L) : ℝ)| = 1 := by
    have hZ : Algebra.norm ℚ ((u : 𝓞 L) : L) = ((Algebra.norm ℤ (u : 𝓞 L) : ℤ) : ℚ) := by
      exact_mod_cast (Algebra.coe_norm_int (u : 𝓞 L)).symm
    have hisUnit : IsUnit (Algebra.norm ℤ (u : 𝓞 L)) :=
      u.isUnit.map (Algebra.norm ℤ)
    rcases Int.isUnit_iff.1 hisUnit with h1 | hneg1
    · rw [hZ, h1]; simp
    · rw [hZ, hneg1]; simp
  exact ⟨((u : 𝓞 L) : L), hu_ne, hu_norm, hu⟩

/-- **Direct `SerreTensorHeight`-FREE discharge of `hμ_avg` (`avgOverComplexEmbs = -log (P.bigOmega s)`)
on `erh-14`'s ONE geometric Faltings height `M.height Φ = New.Arakelov.faltingsHeight (M.A Φ)`:**
eliminates `(J, hJ, H : SerreTensorHeight P.F)` completely! Consumes ONLY `M : ERH.BottomCMModelFamily P`,
`hAvg : ERH.YuanZhangAveraged P M.height`, `hμ_const`, and `hμ_det`. -/
theorem avgOverComplexEmbs_eq_neg_log_bigOmega_of_faltingsHeight_detHeight
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : New.Parameters k) (s : ℕ) (M : ERH.BottomCMModelFamily P)
    (hAvg : ERH.YuanZhangAveraged P M.height)
    {L : IntermediateField ℚ ℂ} [NumberField L]
    (μ_emb : (L →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    (hμ_const : ∀ τ₁ τ₂ : P.Φ s,
      New.avgOverComplexEmbs L (fun emb ↦ μ_emb emb τ₁) =
        New.avgOverComplexEmbs L (fun emb ↦ μ_emb emb τ₂))
    (hμ_det :
      ∑ τ : P.Φ s, New.avgOverComplexEmbs L (fun emb ↦ μ_emb emb τ) =
        2 * (Module.finrank P.F (P.E s) : ℝ) * M.height P.vacuumBottomCMType +
          stageDiscrCorrection P s)
    (τ : P.Φ s) :
    New.avgOverComplexEmbs L (fun emb ↦ μ_emb emb τ) = -Real.log (P.bigOmega s) := by
  have hsum : ∑ τ' : P.Φ s, New.avgOverComplexEmbs L (fun emb ↦ μ_emb emb τ') =
      (Core.numInfPlaces (P.E s) : ℝ) * New.avgOverComplexEmbs L (fun emb ↦ μ_emb emb τ) := by
    rw [Finset.sum_congr rfl fun τ' _ ↦ hμ_const τ' τ, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
  have h_id := ERH.ConjugateDatum.two_mul_stageHeight_add_discrRatio_eq_card_mul_neg_log_bigOmega
    P s hAvg
  have hcard_ne : (Core.numInfPlaces (P.E s) : ℝ) ≠ 0 := by
    have hpos : 0 < Core.numInfPlaces (P.E s) := by
      have : 2 * Core.numInfPlaces (P.E s) = Module.finrank ℚ (P.E s) :=
        (New.finrank_eq_two_mul_card_infinitePlace (P.E s)).symm
      have hfin : 0 < Module.finrank ℚ (P.E s) := Module.finrank_pos
      omega
    exact Nat.cast_ne_zero.2 hpos.ne'
  apply mul_left_cancel₀ hcard_ne
  rw [← hsum, hμ_det]
  dsimp only [stageDiscrCorrection]
  linarith [h_id]

/-- **End-to-end geometric height bridge (`EF-PLAN-001` LANE HEIGHTS `carbon-4 → carbon-5`):**
combines `erh-14`'s ONE geometric Faltings height (`M : ERH.BottomCMModelFamily P`),
`erh-1`'s averaged Colmez formula (`hAvg : ERH.YuanZhangAveraged P M.height`),
`erh-14`'s `(M1)–(M3)` marked-determinant contract, Node (S) integral stable-product isomorphism
(`𝒜_s^{⊗ m} ≅ (M.A Φ_vac)^{⊗ ([E_s:F] · m)}`), and norm-1 equivariance of the marked tangent scales
`t` to prove the exact averaged scale identity
`∀ τ : P.Φ s, avgOverComplexEmbs L (fun emb ↦ μ_emb emb τ) = -Real.log (P.bigOmega s)`
consumed by `carbon-5`'s `eventually_hasOneSidedConjugateDatum_of_rawShimura_and_stage_bound`
(ZERO `SerreTensorHeight`, ZERO `YuanZhangMarked`, ZERO free height variables!). -/
theorem avgOverComplexEmbs_eq_neg_log_bigOmega_of_marked_and_stableProductIso
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : New.Parameters k) (s : ℕ) (M : ERH.BottomCMModelFamily P)
    (hAvg : ERH.YuanZhangAveraged P M.height)
    {L : IntermediateField ℚ ℂ} [NumberField L]
    (μ_emb : (L →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    {A_s : Over (Spec (of (𝓞 L)))} [New.AddObj A_s]
    {d : ℕ} (hsm : SmoothOfRelativeDimension d A_s.hom)
    (hemb : Variety.HasProjEmbedding A_s.hom)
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
    {L' : Type} [Field L'] [NumberField L']
    (φ_s : L →+* L') (φ_bot : M.K P.vacuumBottomCMType →+* L')
    {A_s' A_bot' : Over (Spec (of (𝓞 L')))} [New.AddObj A_s'] [New.AddObj A_bot']
    {p_s : (Over.map (New.Arakelov.intBaseOfRingHom φ_s)).obj A_s' ⟶ A_s}
    (h_bc_s : New.IsGroupBaseChange (New.Arakelov.intBaseOfRingHom φ_s) (R := ℤ) p_s)
    {p_bot : (Over.map (New.Arakelov.intBaseOfRingHom φ_bot)).obj A_bot' ⟶ M.A P.vacuumBottomCMType}
    (h_bc_bot : New.IsGroupBaseChange (New.Arakelov.intBaseOfRingHom φ_bot) (R := ℤ) p_bot)
    {m_pow : ℕ} (hm_pow : 0 < m_pow)
    {p_iso : (Over.map (𝟙 (Spec (of (𝓞 L'))))).obj (New.Arakelov.iterProd A_s' (m_pow - 1)) ⟶
      New.Arakelov.iterProd A_bot' (Module.finrank P.F (P.E s) * m_pow - 1)}
    (h_iso : New.IsGroupBaseChange (𝟙 (Spec (of (𝓞 L')))) (R := ℤ) p_iso)
    (h_eqv : ∀ (σ : ℂ ≃+* ℂ) (_ : P.PreservesCMType s σ) (g : P.E s ≃ₐ[P.F] P.E s)
      (τ₁ τ₂ : P.Φ s), (∀ x : P.E s, σ (Φ τ₁ x) = Φ τ₂ (g x)) →
      ∃ u : L, u ≠ 0 ∧ |(Algebra.norm ℚ u : ℝ)| = 1 ∧
        ∀ emb : L →ₐ[ℚ] ℂ,
          ‖t ((σ.toRingHom.comp emb.toRingHom).toRatAlgHom) τ₂‖ = ‖emb u‖ * ‖t emb τ₁‖)
    (τ : P.Φ s) :
    New.avgOverComplexEmbs L (fun emb ↦ μ_emb emb τ) = -Real.log (P.bigOmega s) := by
  have hμ_const : ∀ τ₁ τ₂ : P.Φ s,
      New.avgOverComplexEmbs L (fun emb ↦ μ_emb emb τ₁) =
        New.avgOverComplexEmbs L (fun emb ↦ μ_emb emb τ₂) := fun τ₁ τ₂ ↦ by
    have h1 : (fun emb ↦ μ_emb emb τ₁) = fun emb ↦ Real.log (‖t emb τ₁‖ ^ 2) :=
      funext fun emb ↦ hμ emb τ₁
    have h2 : (fun emb ↦ μ_emb emb τ₂) = fun emb ↦ Real.log (‖t emb τ₂‖ ^ 2) :=
      funext fun emb ↦ hμ emb τ₂
    rw [h1, h2]
    exact avgOverComplexEmbs_const_of_stagePlace_normOne_equivariant P s t ht h_eqv τ₁ τ₂
  have hμ_det := detHeight_of_faltingsHeight_marked_of_stableProductIso P s M μ_emb hsm hemb hw
    ht hμ h_per h_int h_idx φ_s φ_bot h_bc_s h_bc_bot hm_pow h_iso
  exact avgOverComplexEmbs_eq_neg_log_bigOmega_of_faltingsHeight_detHeight P s M hAvg μ_emb
    hμ_const hμ_det τ

private lemma matrix_diagonal_submatrix_equiv {ι ι' R : Type*} [Zero R] [DecidableEq ι]
    [DecidableEq ι'] (t : ι → R) (e : ι' ≃ ι) :
    (Matrix.diagonal t).submatrix e e = Matrix.diagonal (t ∘ e) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, e.injective.ne hij]

private lemma relIndex_span_single_reindex {L : Type} [Field L] [NumberField L]
    {ι ι' : Type} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']
    (E : Submodule (𝓞 L) (ι → L)) (e : ι' ≃ ι) :
    (Submodule.span (𝓞 L) (Set.range fun i' : ι' ↦ (Pi.single i' 1 : ι' → L))).toAddSubgroup.relIndex
        (E.map ((LinearEquiv.funCongrLeft L L e : (ι → L) →ₗ[L] (ι' → L)).restrictScalars
          (𝓞 L))).toAddSubgroup =
      (Submodule.span (𝓞 L) (Set.range fun i : ι ↦ (Pi.single i 1 : ι → L))).toAddSubgroup.relIndex
        E.toAddSubgroup := by
  let φ : (ι → L) ≃ₗ[𝓞 L] (ι' → L) :=
    (LinearEquiv.funCongrLeft L L e).restrictScalars (𝓞 L)
  have hspan : Submodule.span (𝓞 L) (Set.range fun i' : ι' ↦ (Pi.single i' 1 : ι' → L)) =
      (Submodule.span (𝓞 L) (Set.range fun i : ι ↦ (Pi.single i 1 : ι → L))).map φ.toLinearMap := by
    rw [Submodule.map_span]
    congr 1
    ext v
    constructor
    · rintro ⟨i', rfl⟩
      refine ⟨Pi.single (e i') 1, ⟨e i', rfl⟩, ?_⟩
      funext j'
      change Pi.single (M := fun _ ↦ L) (e i') (1 : L) (e j') =
        Pi.single (M := fun _ ↦ L) i' (1 : L) j'
      by_cases h : j' = i'
      · subst h; simp
      · simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (e.injective.ne h)]
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      refine ⟨e.symm i, ?_⟩
      funext j'
      change Pi.single (M := fun _ ↦ L) (e.symm i) (1 : L) j' =
        Pi.single (M := fun _ ↦ L) i (1 : L) (e j')
      by_cases h : j' = e.symm i
      · subst h; simp
      · have hne : e j' ≠ i := fun he ↦ h (by rw [← he, Equiv.symm_apply_apply])
        simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne hne]
  have hmapS :
      ((Submodule.span (𝓞 L) (Set.range fun i : ι ↦ (Pi.single i 1 : ι → L))).map
        φ.toLinearMap).toAddSubgroup =
        (Submodule.span (𝓞 L) (Set.range fun i : ι ↦ (Pi.single i 1 : ι → L))).toAddSubgroup.map
          φ.toAddEquiv.toAddMonoidHom := rfl
  have hmapE :
      (E.map ((LinearEquiv.funCongrLeft L L e : (ι → L) →ₗ[L] (ι' → L)).restrictScalars
        (𝓞 L))).toAddSubgroup =
        E.toAddSubgroup.map φ.toAddEquiv.toAddMonoidHom := rfl
  rw [hspan, hmapS, hmapE]
  exact AddSubgroup.relIndex_map_map_of_injective _ _ φ.injective

/-- **End-to-end `hμ_det` directly from an `𝓞 (P.E s)`-eigen-chart + equivariant `realLattice`
uniformisations + Node (S) stable-product isomorphism (ZERO `κ = 1`, ZERO `IsPeriodDatum`, ZERO
`Matrix.diagonal`, ZERO `SerreTensorHeight`, ZERO free `t`!):**
combines `RealLatticeCovolume` (`N1`), `PeriodDatumOfRealLattice` (`M2a`), `PeriodAction`
(`eq_zero_of_equivariant_diagonal`), `FaltingsHeightReindex`, `FaltingsHeightMarked` (`B4`),
`ProductHeight` (`B5`), and `BottomCMModelFamily.faltingsHeight_eq_finrank_mul_of_stableProductIso`
(Node (S)) to derive `hμ_det` directly for the canonical tangent-derivative scale table
`μ_emb emb τ = log ‖(fderiv ℂ (fun v ↦ ofSection (z (τ, ())) (of ℂ) (e_emb v).left) 0 (Pi.single (τ, ()) 1))⁻¹‖²`! -/
theorem detHeight_of_eigenChart_realLattice_uniformisation
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : New.Parameters k) (s : ℕ) (M : ERH.BottomCMModelFamily P)
    {L : IntermediateField ℚ ℂ} [NumberField L]
    {A_s : Over (Spec (of (𝓞 L)))} [New.AddObj A_s]
    {d : ℕ} (hsm : SmoothOfRelativeDimension d A_s.hom)
    (hemb : Variety.HasProjEmbedding A_s.hom)
    {L' : Type} [Field L'] [NumberField L']
    (φ_s : L →+* L') (φ_bot : M.K P.vacuumBottomCMType →+* L')
    {A_s' A_bot' : Over (Spec (of (𝓞 L')))} [New.AddObj A_s'] [New.AddObj A_bot']
    {p_s : (Over.map (New.Arakelov.intBaseOfRingHom φ_s)).obj A_s' ⟶ A_s}
    (h_bc_s : New.IsGroupBaseChange (New.Arakelov.intBaseOfRingHom φ_s) (R := ℤ) p_s)
    {p_bot : (Over.map (New.Arakelov.intBaseOfRingHom φ_bot)).obj A_bot' ⟶ M.A P.vacuumBottomCMType}
    (h_bc_bot : New.IsGroupBaseChange (New.Arakelov.intBaseOfRingHom φ_bot) (R := ℤ) p_bot)
    {m_pow : ℕ} (hm_pow : 0 < m_pow)
    {p_iso : (Over.map (𝟙 (Spec (of (𝓞 L'))))).obj (New.Arakelov.iterProd A_s' (m_pow - 1)) ⟶
      New.Arakelov.iterProd A_bot' (Module.finrank P.F (P.E s) * m_pow - 1)}
    (h_iso : New.IsGroupBaseChange (𝟙 (Spec (of (𝓞 L')))) (R := ℤ) p_iso)
    (hMod : New.ModuleObj (𝓞 (P.E s)) A_s)
    {V : A_s.left.Opens} {z : InfinitePlace (P.E s) × Unit → Γ(A_s.left, V)}
    {m : 𝓞 (P.E s) → Matrix (InfinitePlace (P.E s) × Unit) (InfinitePlace (P.E s) × Unit) (of L)}
    (hz : letI := hMod; New.IsLieChart A_s (genericBase L) V z m)
    (A' : (L →+* ℂ) → Over (Spec (of ℂ)))
    [∀ σ, New.AddObj (A' σ)] (hMod' : ∀ σ, New.ModuleObj (𝓞 (P.E s)) (A' σ))
    (p : ∀ σ : L →+* ℂ, (Over.map (complexBase σ)).obj (A' σ) ⟶ A_s)
    (hp : ∀ σ : L →+* ℂ, letI := hMod; letI := hMod' σ
      New.IsGroupBaseChange (complexBase σ) (R := 𝓞 (P.E s)) (p σ))
    (u : ∀ σ : L →+* ℂ, Uniformisation (A' σ) (InfinitePlace (P.E s) × Unit → ℂ))
    (hlat : ∀ σ : L →+* ℂ, (u σ).lattice = realLattice (P.E s) Unit)
    (χ : (L →+* ℂ) → 𝓞 (P.E s) → InfinitePlace (P.E s) × Unit → ℂ)
    (hm : ∀ (σ : L →+* ℂ) a, (m a).map σ = Matrix.diagonal (χ σ a))
    (hR : ∀ (σ : L →+* ℂ) a v, letI := hMod' σ
      (u σ).expMap ((Matrix.diagonal (χ σ a)).mulVec v) = a • (u σ).expMap v)
    (hχ : ∀ (σ : L →+* ℂ) (i j : InfinitePlace (P.E s) × Unit), i ≠ j →
      ∃ a : 𝓞 (P.E s), χ σ a i ≠ χ σ a j)
    (μ_emb : (L →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    (hμ : ∀ (emb : L →ₐ[ℚ] ℂ) (τ : P.Φ s), letI := hMod; letI := hMod' emb.toRingHom
      μ_emb emb τ = Real.log (‖(fderiv ℂ
        (fun v ↦ PointFn.ofSection (z (τ, ())) (of ℂ)
          ((fibrePointEquiv (hp emb.toRingHom) ((u emb.toRingHom).expMap v)).left))
        0 (Pi.single (τ, ()) 1))⁻¹‖ ^ 2))
    (h_int : ∀ i : InfinitePlace (P.E s) × Unit,
      (Pi.single i 1 : InfinitePlace (P.E s) × Unit → L) ∈ lieLattice A_s z)
    (h_idx :
      2 * Real.log ((Submodule.span (𝓞 L) (Set.range fun i : InfinitePlace (P.E s) × Unit ↦
        (Pi.single i 1 : InfinitePlace (P.E s) × Unit → L))).toAddSubgroup.relIndex
          (lieLattice A_s z).toAddSubgroup : ℝ) / Module.finrank ℚ L =
        stageDiscrCorrection P s) :
    ∑ τ : P.Φ s, New.avgOverComplexEmbs L (fun emb ↦ μ_emb emb τ) =
      2 * (Module.finrank P.F (P.E s) : ℝ) * M.height P.vacuumBottomCMType +
        stageDiscrCorrection P s := by
  let eProd : P.Φ s ≃ (InfinitePlace (P.E s) × Unit) :=
    (Equiv.prodUnique (InfinitePlace (P.E s)) Unit).symm
  have hdiag (σ : L →+* ℂ) := by
    letI := hMod
    letI := hMod' σ
    exact isPeriodDatum_diagonal_one_of_realLattice hz (hp σ) (u σ) (hlat σ)
      (χ σ) (hm σ) (hR σ) (hχ σ)
  let t : (L →ₐ[ℚ] ℂ) → P.Φ s → ℂ := fun emb τ ↦
    letI := hMod; letI := hMod' emb.toRingHom
    (fderiv ℂ (fun v ↦ PointFn.ofSection (z (τ, ())) (of ℂ)
      ((fibrePointEquiv (hp emb.toRingHom) ((u emb.toRingHom).expMap v)).left))
      0 (Pi.single (τ, ()) 1))⁻¹
  have ht : ∀ emb τ, t emb τ ≠ 0 := fun emb τ ↦ (hdiag emb.toRingHom).1 (τ, ())
  have h_per : ∀ σ : L →+* ℂ,
      IsPeriodDatum A_s (z ∘ eProd) σ (Matrix.diagonal (t (RingHom.equivRatAlgHom L ℂ σ))) 1 := by
    intro σ
    have hre := (hdiag σ).2.reindex eProd
    rw [matrix_diagonal_submatrix_equiv] at hre
    exact hre
  let : New.ModuleObj ℤ A_s := New.instModuleObjInt
  have hw : New.IsLieChart A_s (genericBase L) V (z ∘ eProd)
      (fun n : ℤ ↦ (m (n : 𝓞 (P.E s))).submatrix eProd eProd) :=
    (hz.restrictInt hMod).reindex eProd
  have h_int' : ∀ τ : P.Φ s, (Pi.single τ 1 : P.Φ s → L) ∈ lieLattice A_s (z ∘ eProd) := by
    intro τ
    rw [lieLattice_reindex]
    refine ⟨Pi.single (τ, ()) 1, h_int (τ, ()), ?_⟩
    funext τ'
    change Pi.single (M := fun _ ↦ L) (τ, ()) (1 : L) (τ', ()) =
      Pi.single (M := fun _ ↦ L) τ (1 : L) τ'
    by_cases h : τ' = τ
    · subst h; simp
    · have hne : (τ', ()) ≠ (τ, ()) := fun h' ↦ h (congrArg Prod.fst h')
      simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne hne]
  have h_idx' :
      2 * Real.log ((Submodule.span (𝓞 L) (Set.range fun τ : P.Φ s ↦
        (Pi.single τ 1 : P.Φ s → L))).toAddSubgroup.relIndex
          (lieLattice A_s (z ∘ eProd)).toAddSubgroup : ℝ) / Module.finrank ℚ L =
        stageDiscrCorrection P s := by
    rw [lieLattice_reindex, relIndex_span_single_reindex]
    exact h_idx
  exact detHeight_of_faltingsHeight_marked_of_stableProductIso P s M μ_emb hsm hemb hw ht hμ h_per
    h_int' h_idx' φ_s φ_bot h_bc_s h_bc_bot hm_pow h_iso

/-- **End-to-end `hμ_avg` (`∀ τ, avgOverComplexEmbs L (μ_emb · τ) = -Real.log (P.bigOmega s)`)
directly from an `𝓞 (P.E s)`-eigen-chart + equivariant `realLattice` uniformisations + Node (S)
stable-product isomorphism + `hμ_const` + `hAvg` on `erh-14`'s ONE geometric Faltings height!** -/
theorem avgOverComplexEmbs_eq_neg_log_bigOmega_of_eigenChart_realLattice_uniformisation
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : New.Parameters k) (s : ℕ) (M : ERH.BottomCMModelFamily P)
    (hAvg : ERH.YuanZhangAveraged P M.height)
    {L : IntermediateField ℚ ℂ} [NumberField L]
    {A_s : Over (Spec (of (𝓞 L)))} [New.AddObj A_s]
    {d : ℕ} (hsm : SmoothOfRelativeDimension d A_s.hom)
    (hemb : Variety.HasProjEmbedding A_s.hom)
    {L' : Type} [Field L'] [NumberField L']
    (φ_s : L →+* L') (φ_bot : M.K P.vacuumBottomCMType →+* L')
    {A_s' A_bot' : Over (Spec (of (𝓞 L')))} [New.AddObj A_s'] [New.AddObj A_bot']
    {p_s : (Over.map (New.Arakelov.intBaseOfRingHom φ_s)).obj A_s' ⟶ A_s}
    (h_bc_s : New.IsGroupBaseChange (New.Arakelov.intBaseOfRingHom φ_s) (R := ℤ) p_s)
    {p_bot : (Over.map (New.Arakelov.intBaseOfRingHom φ_bot)).obj A_bot' ⟶ M.A P.vacuumBottomCMType}
    (h_bc_bot : New.IsGroupBaseChange (New.Arakelov.intBaseOfRingHom φ_bot) (R := ℤ) p_bot)
    {m_pow : ℕ} (hm_pow : 0 < m_pow)
    {p_iso : (Over.map (𝟙 (Spec (of (𝓞 L'))))).obj (New.Arakelov.iterProd A_s' (m_pow - 1)) ⟶
      New.Arakelov.iterProd A_bot' (Module.finrank P.F (P.E s) * m_pow - 1)}
    (h_iso : New.IsGroupBaseChange (𝟙 (Spec (of (𝓞 L')))) (R := ℤ) p_iso)
    (hMod : New.ModuleObj (𝓞 (P.E s)) A_s)
    {V : A_s.left.Opens} {z : InfinitePlace (P.E s) × Unit → Γ(A_s.left, V)}
    {m : 𝓞 (P.E s) → Matrix (InfinitePlace (P.E s) × Unit) (InfinitePlace (P.E s) × Unit) (of L)}
    (hz : letI := hMod; New.IsLieChart A_s (genericBase L) V z m)
    (A' : (L →+* ℂ) → Over (Spec (of ℂ)))
    [∀ σ, New.AddObj (A' σ)] (hMod' : ∀ σ, New.ModuleObj (𝓞 (P.E s)) (A' σ))
    (p : ∀ σ : L →+* ℂ, (Over.map (complexBase σ)).obj (A' σ) ⟶ A_s)
    (hp : ∀ σ : L →+* ℂ, letI := hMod; letI := hMod' σ
      New.IsGroupBaseChange (complexBase σ) (R := 𝓞 (P.E s)) (p σ))
    (u : ∀ σ : L →+* ℂ, Uniformisation (A' σ) (InfinitePlace (P.E s) × Unit → ℂ))
    (hlat : ∀ σ : L →+* ℂ, (u σ).lattice = realLattice (P.E s) Unit)
    (χ : (L →+* ℂ) → 𝓞 (P.E s) → InfinitePlace (P.E s) × Unit → ℂ)
    (hm : ∀ (σ : L →+* ℂ) a, (m a).map σ = Matrix.diagonal (χ σ a))
    (hR : ∀ (σ : L →+* ℂ) a v, letI := hMod' σ
      (u σ).expMap ((Matrix.diagonal (χ σ a)).mulVec v) = a • (u σ).expMap v)
    (hχ : ∀ (σ : L →+* ℂ) (i j : InfinitePlace (P.E s) × Unit), i ≠ j →
      ∃ a : 𝓞 (P.E s), χ σ a i ≠ χ σ a j)
    (μ_emb : (L →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    (hμ : ∀ (emb : L →ₐ[ℚ] ℂ) (τ : P.Φ s), letI := hMod; letI := hMod' emb.toRingHom
      μ_emb emb τ = Real.log (‖(fderiv ℂ
        (fun v ↦ PointFn.ofSection (z (τ, ())) (of ℂ)
          ((fibrePointEquiv (hp emb.toRingHom) ((u emb.toRingHom).expMap v)).left))
        0 (Pi.single (τ, ()) 1))⁻¹‖ ^ 2))
    (h_int : ∀ i : InfinitePlace (P.E s) × Unit,
      (Pi.single i 1 : InfinitePlace (P.E s) × Unit → L) ∈ lieLattice A_s z)
    (h_idx :
      2 * Real.log ((Submodule.span (𝓞 L) (Set.range fun i : InfinitePlace (P.E s) × Unit ↦
        (Pi.single i 1 : InfinitePlace (P.E s) × Unit → L))).toAddSubgroup.relIndex
          (lieLattice A_s z).toAddSubgroup : ℝ) / Module.finrank ℚ L =
        stageDiscrCorrection P s)
    (hμ_const : ∀ τ₁ τ₂ : P.Φ s,
      New.avgOverComplexEmbs L (fun emb ↦ μ_emb emb τ₁) =
        New.avgOverComplexEmbs L (fun emb ↦ μ_emb emb τ₂))
    (τ : P.Φ s) :
    New.avgOverComplexEmbs L (fun emb ↦ μ_emb emb τ) = -Real.log (P.bigOmega s) :=
  avgOverComplexEmbs_eq_neg_log_bigOmega_of_faltingsHeight_detHeight P s M hAvg μ_emb hμ_const
    (detHeight_of_eigenChart_realLattice_uniformisation P s M hsm hemb φ_s φ_bot h_bc_s h_bc_bot
      hm_pow h_iso hMod hz A' hMod' p hp u hlat χ hm hR hχ μ_emb hμ h_int h_idx) τ

/-- **Upgraded `hμ_det` from `(M1)–(M3)` + GENERIC-FIBRE stable-product isomorphism (`erh-14`
Node (U) + Node (B4) + Node (B5)):** no integral product isomorphism needed! -/
theorem detHeight_of_faltingsHeight_marked_of_genericFibre_stableProductIso
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : New.Parameters k) (s : ℕ) (M : ERH.BottomCMModelFamily P)
    {L : IntermediateField ℚ ℂ} [NumberField L]
    (μ_emb : (L →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    {A_s : Over (Spec (of (𝓞 L)))} [New.AddObj A_s] [UniversallyClosed A_s.hom]
    {d : ℕ} (hsm : SmoothOfRelativeDimension d A_s.hom)
    (hemb : Variety.HasProjEmbedding A_s.hom)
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
    {L' : Type} [Field L'] [NumberField L']
    (φ_s : L →+* L') (φ_bot : M.K P.vacuumBottomCMType →+* L')
    {A_s' A_bot' : Over (Spec (of (𝓞 L')))} [New.AddObj A_s'] [New.AddObj A_bot']
    {p_s : (Over.map (New.Arakelov.intBaseOfRingHom φ_s)).obj A_s' ⟶ A_s}
    (h_bc_s : New.IsGroupBaseChange (New.Arakelov.intBaseOfRingHom φ_s) (R := ℤ) p_s)
    {p_bot : (Over.map (New.Arakelov.intBaseOfRingHom φ_bot)).obj A_bot' ⟶ M.A P.vacuumBottomCMType}
    (h_bc_bot : New.IsGroupBaseChange (New.Arakelov.intBaseOfRingHom φ_bot) (R := ℤ) p_bot)
    {m_pow : ℕ} (hm_pow : 0 < m_pow)
    {X : Over (Spec (of L'))} [New.AddObj X]
    {g_s : (Over.map (New.Arakelov.genericBase L')).obj X ⟶ New.Arakelov.iterProd A_s' (m_pow - 1)}
    {g_bot : (Over.map (New.Arakelov.genericBase L')).obj X ⟶
      New.Arakelov.iterProd A_bot' (Module.finrank P.F (P.E s) * m_pow - 1)}
    (hg_s : New.IsGroupBaseChange (New.Arakelov.genericBase L') (R := ℤ) g_s)
    (hg_bot : New.IsGroupBaseChange (New.Arakelov.genericBase L') (R := ℤ) g_bot) :
    ∑ τ : P.Φ s, New.avgOverComplexEmbs L (fun emb ↦ μ_emb emb τ) =
      2 * (Module.finrank P.F (P.E s) : ℝ) * M.height P.vacuumBottomCMType +
        stageDiscrCorrection P s := by
  have h_det (σ : L →+* ℂ) :
      (Matrix.diagonal (t (RingHom.equivRatAlgHom L ℂ σ))).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun τ _ ↦ ht _ τ
  have hAs_fh : HasFaltingsHeight A_s := by
    let e := (Fintype.equivFin (P.Φ s)).symm
    have h_iso_fh : IsFaltingsHeight A_s w
        (faltingsHeightInChart A_s w (fun σ ↦ Matrix.diagonal (t (RingHom.equivRatAlgHom L ℂ σ)))
          h_det (fun _ ↦ 1) (fun _ ↦ one_pos)) :=
      ⟨_, h_det, fun _ ↦ 1, fun _ ↦ one_pos, h_per, rfl⟩
    exact ⟨⟨d, hsm⟩, hemb, Fintype.card (P.Φ s), V, w ∘ e, _, _, hw.reindex e,
      h_iso_fh.reindex (lieLattice_fg hsm hw) e⟩
  have h_serre : faltingsHeight A_s =
      (Module.finrank P.F (P.E s) : ℝ) * M.height P.vacuumBottomCMType :=
    M.faltingsHeight_eq_finrank_mul_of_genericFibre_stableProductIso s φ_s φ_bot hAs_fh.hasHeight
      h_bc_s h_bc_bot hm_pow hg_s hg_bot
  have hsum : ∑ τ : P.Φ s, New.avgOverComplexEmbs L (fun emb ↦ μ_emb emb τ) =
      ∑ τ : P.Φ s, New.avgOverComplexEmbs L (fun emb ↦ Real.log (‖t emb τ‖ ^ 2)) :=
    Finset.sum_congr rfl fun τ _ ↦ by
      congr 1; ext emb; exact hμ emb τ
  rw [hsum, sum_avgOverComplexEmbs_log_sq_norm_eq hsm hw ht h_per h_int, h_idx, h_serre]
  ring

/-- **Ultimate end-to-end `hμ_det` directly from an `𝓞 (P.E s)`-eigen-chart + equivariant
`realLattice` uniformisations + GENERIC-FIBRE stable-product isomorphism over `Spec L'` (`erh-14`
`N1` + `M2a` + `B4` + `B5` + `U`):**
ZERO `κ = 1`, ZERO `IsPeriodDatum`, ZERO `Matrix.diagonal`, ZERO `SerreTensorHeight`, ZERO free `t`,
and ZERO integral product isomorphism! -/
theorem detHeight_of_eigenChart_realLattice_genericFibre_stableProductIso
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : New.Parameters k) (s : ℕ) (M : ERH.BottomCMModelFamily P)
    {L : IntermediateField ℚ ℂ} [NumberField L]
    {A_s : Over (Spec (of (𝓞 L)))} [New.AddObj A_s] [UniversallyClosed A_s.hom]
    {d : ℕ} (hsm : SmoothOfRelativeDimension d A_s.hom)
    (hemb : Variety.HasProjEmbedding A_s.hom)
    {L' : Type} [Field L'] [NumberField L']
    (φ_s : L →+* L') (φ_bot : M.K P.vacuumBottomCMType →+* L')
    {A_s' A_bot' : Over (Spec (of (𝓞 L')))} [New.AddObj A_s'] [New.AddObj A_bot']
    {p_s : (Over.map (New.Arakelov.intBaseOfRingHom φ_s)).obj A_s' ⟶ A_s}
    (h_bc_s : New.IsGroupBaseChange (New.Arakelov.intBaseOfRingHom φ_s) (R := ℤ) p_s)
    {p_bot : (Over.map (New.Arakelov.intBaseOfRingHom φ_bot)).obj A_bot' ⟶ M.A P.vacuumBottomCMType}
    (h_bc_bot : New.IsGroupBaseChange (New.Arakelov.intBaseOfRingHom φ_bot) (R := ℤ) p_bot)
    {m_pow : ℕ} (hm_pow : 0 < m_pow)
    {X : Over (Spec (of L'))} [New.AddObj X]
    {g_s : (Over.map (New.Arakelov.genericBase L')).obj X ⟶ New.Arakelov.iterProd A_s' (m_pow - 1)}
    {g_bot : (Over.map (New.Arakelov.genericBase L')).obj X ⟶
      New.Arakelov.iterProd A_bot' (Module.finrank P.F (P.E s) * m_pow - 1)}
    (hg_s : New.IsGroupBaseChange (New.Arakelov.genericBase L') (R := ℤ) g_s)
    (hg_bot : New.IsGroupBaseChange (New.Arakelov.genericBase L') (R := ℤ) g_bot)
    (hMod : New.ModuleObj (𝓞 (P.E s)) A_s)
    {V : A_s.left.Opens} {z : InfinitePlace (P.E s) × Unit → Γ(A_s.left, V)}
    {m : 𝓞 (P.E s) → Matrix (InfinitePlace (P.E s) × Unit) (InfinitePlace (P.E s) × Unit) (of L)}
    (hz : letI := hMod; New.IsLieChart A_s (genericBase L) V z m)
    (A' : (L →+* ℂ) → Over (Spec (of ℂ)))
    [∀ σ, New.AddObj (A' σ)] (hMod' : ∀ σ, New.ModuleObj (𝓞 (P.E s)) (A' σ))
    (p : ∀ σ : L →+* ℂ, (Over.map (complexBase σ)).obj (A' σ) ⟶ A_s)
    (hp : ∀ σ : L →+* ℂ, letI := hMod; letI := hMod' σ
      New.IsGroupBaseChange (complexBase σ) (R := 𝓞 (P.E s)) (p σ))
    (u : ∀ σ : L →+* ℂ, Uniformisation (A' σ) (InfinitePlace (P.E s) × Unit → ℂ))
    (hlat : ∀ σ : L →+* ℂ, (u σ).lattice = realLattice (P.E s) Unit)
    (χ : (L →+* ℂ) → 𝓞 (P.E s) → InfinitePlace (P.E s) × Unit → ℂ)
    (hm : ∀ (σ : L →+* ℂ) a, (m a).map σ = Matrix.diagonal (χ σ a))
    (hR : ∀ (σ : L →+* ℂ) a v, letI := hMod' σ
      (u σ).expMap ((Matrix.diagonal (χ σ a)).mulVec v) = a • (u σ).expMap v)
    (hχ : ∀ (σ : L →+* ℂ) (i j : InfinitePlace (P.E s) × Unit), i ≠ j →
      ∃ a : 𝓞 (P.E s), χ σ a i ≠ χ σ a j)
    (μ_emb : (L →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    (hμ : ∀ (emb : L →ₐ[ℚ] ℂ) (τ : P.Φ s), letI := hMod; letI := hMod' emb.toRingHom
      μ_emb emb τ = Real.log (‖(fderiv ℂ
        (fun v ↦ PointFn.ofSection (z (τ, ())) (of ℂ)
          ((fibrePointEquiv (hp emb.toRingHom) ((u emb.toRingHom).expMap v)).left))
        0 (Pi.single (τ, ()) 1))⁻¹‖ ^ 2))
    (h_int : ∀ i : InfinitePlace (P.E s) × Unit,
      (Pi.single i 1 : InfinitePlace (P.E s) × Unit → L) ∈ lieLattice A_s z)
    (h_idx :
      2 * Real.log ((Submodule.span (𝓞 L) (Set.range fun i : InfinitePlace (P.E s) × Unit ↦
        (Pi.single i 1 : InfinitePlace (P.E s) × Unit → L))).toAddSubgroup.relIndex
          (lieLattice A_s z).toAddSubgroup : ℝ) / Module.finrank ℚ L =
        stageDiscrCorrection P s) :
    ∑ τ : P.Φ s, New.avgOverComplexEmbs L (fun emb ↦ μ_emb emb τ) =
      2 * (Module.finrank P.F (P.E s) : ℝ) * M.height P.vacuumBottomCMType +
        stageDiscrCorrection P s := by
  let eProd : P.Φ s ≃ (InfinitePlace (P.E s) × Unit) :=
    (Equiv.prodUnique (InfinitePlace (P.E s)) Unit).symm
  have hdiag (σ : L →+* ℂ) := by
    letI := hMod
    letI := hMod' σ
    exact isPeriodDatum_diagonal_one_of_realLattice hz (hp σ) (u σ) (hlat σ)
      (χ σ) (hm σ) (hR σ) (hχ σ)
  let t : (L →ₐ[ℚ] ℂ) → P.Φ s → ℂ := fun emb τ ↦
    letI := hMod; letI := hMod' emb.toRingHom
    (fderiv ℂ (fun v ↦ PointFn.ofSection (z (τ, ())) (of ℂ)
      ((fibrePointEquiv (hp emb.toRingHom) ((u emb.toRingHom).expMap v)).left))
      0 (Pi.single (τ, ()) 1))⁻¹
  have ht : ∀ emb τ, t emb τ ≠ 0 := fun emb τ ↦ (hdiag emb.toRingHom).1 (τ, ())
  have h_per : ∀ σ : L →+* ℂ,
      IsPeriodDatum A_s (z ∘ eProd) σ (Matrix.diagonal (t (RingHom.equivRatAlgHom L ℂ σ))) 1 := by
    intro σ
    have hre := (hdiag σ).2.reindex eProd
    rw [matrix_diagonal_submatrix_equiv] at hre
    exact hre
  let : New.ModuleObj ℤ A_s := New.instModuleObjInt
  have hw : New.IsLieChart A_s (genericBase L) V (z ∘ eProd)
      (fun n : ℤ ↦ (m (n : 𝓞 (P.E s))).submatrix eProd eProd) :=
    (hz.restrictInt hMod).reindex eProd
  have h_int' : ∀ τ : P.Φ s, (Pi.single τ 1 : P.Φ s → L) ∈ lieLattice A_s (z ∘ eProd) := by
    intro τ
    rw [lieLattice_reindex]
    refine ⟨Pi.single (τ, ()) 1, h_int (τ, ()), ?_⟩
    funext τ'
    change Pi.single (M := fun _ ↦ L) (τ, ()) (1 : L) (τ', ()) =
      Pi.single (M := fun _ ↦ L) τ (1 : L) τ'
    by_cases h : τ' = τ
    · subst h; simp
    · have hne : (τ', ()) ≠ (τ, ()) := fun h' ↦ h (congrArg Prod.fst h')
      simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne hne]
  have h_idx' :
      2 * Real.log ((Submodule.span (𝓞 L) (Set.range fun τ : P.Φ s ↦
        (Pi.single τ 1 : P.Φ s → L))).toAddSubgroup.relIndex
          (lieLattice A_s (z ∘ eProd)).toAddSubgroup : ℝ) / Module.finrank ℚ L =
        stageDiscrCorrection P s := by
    rw [lieLattice_reindex, relIndex_span_single_reindex]
    exact h_idx
  exact detHeight_of_faltingsHeight_marked_of_genericFibre_stableProductIso P s M μ_emb hsm hemb
    hw ht hμ h_per h_int' h_idx' φ_s φ_bot h_bc_s h_bc_bot hm_pow hg_s hg_bot

/-- **Ultimate end-to-end `hμ_avg` (`∀ τ, avgOverComplexEmbs L (μ_emb · τ) = -Real.log (P.bigOmega s)`)
from an `𝓞 (P.E s)`-eigen-chart + equivariant `realLattice` uniformisations + GENERIC-FIBRE
stable-product isomorphism over `Spec L'` + `hμ_const` + `hAvg` on `erh-14`'s ONE geometric height!** -/
theorem avgOverComplexEmbs_eq_neg_log_bigOmega_of_eigenChart_realLattice_genericFibre_stableProductIso
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : New.Parameters k) (s : ℕ) (M : ERH.BottomCMModelFamily P)
    (hAvg : ERH.YuanZhangAveraged P M.height)
    {L : IntermediateField ℚ ℂ} [NumberField L]
    {A_s : Over (Spec (of (𝓞 L)))} [New.AddObj A_s] [UniversallyClosed A_s.hom]
    {d : ℕ} (hsm : SmoothOfRelativeDimension d A_s.hom)
    (hemb : Variety.HasProjEmbedding A_s.hom)
    {L' : Type} [Field L'] [NumberField L']
    (φ_s : L →+* L') (φ_bot : M.K P.vacuumBottomCMType →+* L')
    {A_s' A_bot' : Over (Spec (of (𝓞 L')))} [New.AddObj A_s'] [New.AddObj A_bot']
    {p_s : (Over.map (New.Arakelov.intBaseOfRingHom φ_s)).obj A_s' ⟶ A_s}
    (h_bc_s : New.IsGroupBaseChange (New.Arakelov.intBaseOfRingHom φ_s) (R := ℤ) p_s)
    {p_bot : (Over.map (New.Arakelov.intBaseOfRingHom φ_bot)).obj A_bot' ⟶ M.A P.vacuumBottomCMType}
    (h_bc_bot : New.IsGroupBaseChange (New.Arakelov.intBaseOfRingHom φ_bot) (R := ℤ) p_bot)
    {m_pow : ℕ} (hm_pow : 0 < m_pow)
    {X : Over (Spec (of L'))} [New.AddObj X]
    {g_s : (Over.map (New.Arakelov.genericBase L')).obj X ⟶ New.Arakelov.iterProd A_s' (m_pow - 1)}
    {g_bot : (Over.map (New.Arakelov.genericBase L')).obj X ⟶
      New.Arakelov.iterProd A_bot' (Module.finrank P.F (P.E s) * m_pow - 1)}
    (hg_s : New.IsGroupBaseChange (New.Arakelov.genericBase L') (R := ℤ) g_s)
    (hg_bot : New.IsGroupBaseChange (New.Arakelov.genericBase L') (R := ℤ) g_bot)
    (hMod : New.ModuleObj (𝓞 (P.E s)) A_s)
    {V : A_s.left.Opens} {z : InfinitePlace (P.E s) × Unit → Γ(A_s.left, V)}
    {m : 𝓞 (P.E s) → Matrix (InfinitePlace (P.E s) × Unit) (InfinitePlace (P.E s) × Unit) (of L)}
    (hz : letI := hMod; New.IsLieChart A_s (genericBase L) V z m)
    (A' : (L →+* ℂ) → Over (Spec (of ℂ)))
    [∀ σ, New.AddObj (A' σ)] (hMod' : ∀ σ, New.ModuleObj (𝓞 (P.E s)) (A' σ))
    (p : ∀ σ : L →+* ℂ, (Over.map (complexBase σ)).obj (A' σ) ⟶ A_s)
    (hp : ∀ σ : L →+* ℂ, letI := hMod; letI := hMod' σ
      New.IsGroupBaseChange (complexBase σ) (R := 𝓞 (P.E s)) (p σ))
    (u : ∀ σ : L →+* ℂ, Uniformisation (A' σ) (InfinitePlace (P.E s) × Unit → ℂ))
    (hlat : ∀ σ : L →+* ℂ, (u σ).lattice = realLattice (P.E s) Unit)
    (χ : (L →+* ℂ) → 𝓞 (P.E s) → InfinitePlace (P.E s) × Unit → ℂ)
    (hm : ∀ (σ : L →+* ℂ) a, (m a).map σ = Matrix.diagonal (χ σ a))
    (hR : ∀ (σ : L →+* ℂ) a v, letI := hMod' σ
      (u σ).expMap ((Matrix.diagonal (χ σ a)).mulVec v) = a • (u σ).expMap v)
    (hχ : ∀ (σ : L →+* ℂ) (i j : InfinitePlace (P.E s) × Unit), i ≠ j →
      ∃ a : 𝓞 (P.E s), χ σ a i ≠ χ σ a j)
    (μ_emb : (L →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    (hμ : ∀ (emb : L →ₐ[ℚ] ℂ) (τ : P.Φ s), letI := hMod; letI := hMod' emb.toRingHom
      μ_emb emb τ = Real.log (‖(fderiv ℂ
        (fun v ↦ PointFn.ofSection (z (τ, ())) (of ℂ)
          ((fibrePointEquiv (hp emb.toRingHom) ((u emb.toRingHom).expMap v)).left))
        0 (Pi.single (τ, ()) 1))⁻¹‖ ^ 2))
    (h_int : ∀ i : InfinitePlace (P.E s) × Unit,
      (Pi.single i 1 : InfinitePlace (P.E s) × Unit → L) ∈ lieLattice A_s z)
    (h_idx :
      2 * Real.log ((Submodule.span (𝓞 L) (Set.range fun i : InfinitePlace (P.E s) × Unit ↦
        (Pi.single i 1 : InfinitePlace (P.E s) × Unit → L))).toAddSubgroup.relIndex
          (lieLattice A_s z).toAddSubgroup : ℝ) / Module.finrank ℚ L =
        stageDiscrCorrection P s)
    (hμ_const : ∀ τ₁ τ₂ : P.Φ s,
      New.avgOverComplexEmbs L (fun emb ↦ μ_emb emb τ₁) =
        New.avgOverComplexEmbs L (fun emb ↦ μ_emb emb τ₂))
    (τ : P.Φ s) :
    New.avgOverComplexEmbs L (fun emb ↦ μ_emb emb τ) = -Real.log (P.bigOmega s) :=
  avgOverComplexEmbs_eq_neg_log_bigOmega_of_faltingsHeight_detHeight P s M hAvg μ_emb hμ_const
    (detHeight_of_eigenChart_realLattice_genericFibre_stableProductIso P s M hsm hemb φ_s φ_bot
      h_bc_s h_bc_bot hm_pow hg_s hg_bot hMod hz A' hMod' p hp u hlat χ hm hR hχ μ_emb hμ
      h_int h_idx) τ

end ERH.MarkedCotangent

end
