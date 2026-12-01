import New.Derivatives.Vacuum.ProductGerms
import New.Derivatives.Vacuum.YuanZhangProductHeight

/-!
# The Faltings height without a projective embedding of the integral model

`New.Arakelov.HasFaltingsHeight A` asks for a projective embedding of the integral model `A` over
`Spec 𝓞 K`. For an abelian scheme glued from local good models no such embedding is at hand (that
abelian schemes over a Dedekind ring are projective is a theorem of Raynaud). The embedding is
not needed for the height: this file gives the same theory for the predicate

> `HasHeight A`: `A` is smooth of some relative dimension over `Spec 𝓞 K` and has a Faltings
> height in some chart at the origin of its generic fibre,

which asks nothing of the integral model beyond smoothness.

* **Existence** (`hasHeight_of_uniformisation`): a uniformisation of every COMPLEX fibre is
  enough; in particular (`hasHeight_of_isPeriodDatum`) period data at every embedding in some
  chart. `HasFaltingsHeight.hasHeight`: the old predicate implies the new one.
* **Products** (`IsPeriodDatum.prod'`, `IsFaltingsHeight.prod'`, `faltingsHeight_prod'`,
  `HasHeight.prod`, `faltingsHeight_tensor'`, `HasHeight.iterProd`, `faltingsHeight_iterProd'`):
  the proofs of `IsPeriodDatum.prod` (erh-15) and `IsFaltingsHeight.prod` with the one use of the
  embeddings — holomorphy of the product family — replaced by Team C's
  `New.HasGermAt.of_isPullback` (`ProductGerms.lean`: a family of points of a fibre product over
  an affine base is holomorphic if its two projections are). The old theorems are the special
  case with embeddings and can call these.
* **Base change** (`HasHeight.baseChange`, `HasHeight.ringHom`).
* **Model independence** (`faltingsHeight_eq_of_genericFibre_of_hasHeight`,
  `faltingsHeight_eq_of_genericFibre_ringHom'`): node (U) for `HasHeight`.
-/

noncomputable section

namespace New.Arakelov

open CategoryTheory AlgebraicGeometry CommRingCat NumberField MeasureTheory MonoidalCategory
  CartesianMonoidalCategory Limits New.Colmez Topology

variable {K : Type} [Field K] [NumberField K] {A B : Over (Spec (of (𝓞 K)))} [AddObj A] [AddObj B]
  {ιA ιB : Type} [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB]

/-! ### The period datum of a product -/

omit [NumberField K] [DecidableEq ιA] [DecidableEq ιB] in
/-- The product family is holomorphic where the two families are. No projective embedding and no
properness is used: the product is a fibre product over the affine base `Spec 𝓞 K`. -/
lemma holomorphicAt_prodFamily' {σ : K →+* ℂ}
    (eA : (ιA → ℂ) →+ (Over.mk (complexBase σ) ⟶ A))
    (eB : (ιB → ℂ) →+ (Over.mk (complexBase σ) ⟶ B)) (w : ιA ⊕ ιB → ℂ)
    (hA : HolomorphicAt (fun v ↦ (eA v).left) (w ∘ Sum.inl))
    (hB : HolomorphicAt (fun v ↦ (eB v).left) (w ∘ Sum.inr)) :
    HolomorphicAt (fun v ↦ (prodFamily eA eB v).left) w := by
  refine HasGermAt.of_isPullback (IsPullback.of_hasPullback A.hom B.hom) ?_ ?_
  · have h := HolomorphicAt.comp (g := (restrictInl : (ιA ⊕ ιB → ℂ) →L[ℂ] (ιA → ℂ))) (v₀ := w)
      hA (ContinuousLinearMap.analyticAt _ _)
    have h_fun : (fun v ↦ (prodFamily eA eB v).left ≫ pullback.fst A.hom B.hom) =
        fun v ↦ (eA ((restrictInl : (ιA ⊕ ιB → ℂ) →L[ℂ] _) v)).left :=
      funext fun v ↦ congrArg CommaMorphism.left (prodFamily_fst eA eB v)
    exact (congrArg (fun φ ↦ HolomorphicAt φ w) h_fun).mpr h
  · have h := HolomorphicAt.comp (g := (restrictInr : (ιA ⊕ ιB → ℂ) →L[ℂ] (ιB → ℂ))) (v₀ := w)
      hB (ContinuousLinearMap.analyticAt _ _)
    have h_fun : (fun v ↦ (prodFamily eA eB v).left ≫ pullback.snd A.hom B.hom) =
        fun v ↦ (eB ((restrictInr : (ιA ⊕ ιB → ℂ) →L[ℂ] _) v)).left :=
      funext fun v ↦ congrArg CommaMorphism.left (prodFamily_snd eA eB v)
    exact (congrArg (fun φ ↦ HolomorphicAt φ w) h_fun).mpr h

variable {O : Type} [Ring O] [ModuleObj O A] [ModuleObj O B]
  {VA : A.left.Opens} {VB : B.left.Opens} {zA : ιA → Γ(A.left, VA)} {zB : ιB → Γ(B.left, VB)}
  {mA : O → Matrix ιA ιA (of K)} {mB : O → Matrix ιB ιB (of K)}

omit [DecidableEq ιA] [DecidableEq ιB] in
/-- **The period datum of a product, without projective embeddings.** If `(P_A, κ_A)` is a period datum of `(A, z_A)` at `σ` and
`(P_B, κ_B)` one of `(B, z_B)`, with `κ_A, κ_B > 0`, then `diag(P_A, P_B)` and the `κ > 0` with
`κ ^ (g_A + g_B) = κ_A ^ g_A * κ_B ^ g_B` form a period datum of `A ⊗ B` in the chart
`prodChart z_A z_B`. -/
theorem IsPeriodDatum.prod' (hzA : IsLieChart A (genericBase K) VA zA mA)
    (hzB : IsLieChart B (genericBase K) VB zB mB) {σ : K →+* ℂ} {PA : Matrix ιA ιA ℂ} {PB : Matrix ιB ιB ℂ} {κA κB : ℝ}
    (hA : IsPeriodDatum A zA σ PA κA) (hB : IsPeriodDatum B zB σ PB κB)
    (hκA : 0 < κA) (hκB : 0 < κB) :
    ∃ κ : ℝ, 0 < κ ∧
      κ ^ (Fintype.card ιA + Fintype.card ιB) = κA ^ Fintype.card ιA * κB ^ Fintype.card ιB ∧
      IsPeriodDatum (A ⊗ B) (prodChart zA zB) σ (Matrix.fromBlocks PA 0 0 PB) κ := by
  obtain ⟨eA, ΛA, DA, hkerA, hsurjA, hholA, hDA, hκA_eq, hderA, hdiscA, hunivA⟩ := hA
  obtain ⟨eB, ΛB, DB, hkerB, hsurjB, hholB, hDB, hκB_eq, hderB, hdiscB, hunivB⟩ := hB
  -- the covolumes are positive, because `κ_A`, `κ_B` are
  have hvA : 0 < (volume DA).toReal := by
    by_contra h
    have h0 : (volume DA).toReal = 0 := le_antisymm (not_lt.1 h) ENNReal.toReal_nonneg
    rw [h0, div_zero] at hκA_eq
    exact (pow_pos hκA _).ne' hκA_eq
  have hvB : 0 < (volume DB).toReal := by
    by_contra h
    have h0 : (volume DB).toReal = 0 := le_antisymm (not_lt.1 h) ENNReal.toReal_nonneg
    rw [h0, div_zero] at hκB_eq
    exact (pow_pos hκB _).ne' hκB_eq
  have hD := isAddFundamentalDomain_sumLattice hDA hDB
  have hvol : (volume (sumDomain DA DB)).toReal = (volume DA).toReal * (volume DB).toReal := by
    rw [volume_sumDomain hDA.nullMeasurableSet hDB.nullMeasurableSet, ENNReal.toReal_mul]
  obtain ⟨κ, hκ, hκ_eq⟩ :=
    exists_pow_eq_pi_pow_div_volume hD (by rw [hvol]; exact mul_pos hvA hvB)
  -- the two projections of the family
  have h_fst (v : ιA ⊕ ιB → ℂ) :
      (prodFamily eA eB v).left ≫ (fst A B).left = (eA (v ∘ Sum.inl)).left :=
    congrArg CommaMorphism.left (prodFamily_fst eA eB v)
  have h_snd (v : ιA ⊕ ιB → ℂ) :
      (prodFamily eA eB v).left ≫ (snd A B).left = (eB (v ∘ Sum.inr)).left :=
    congrArg CommaMorphism.left (prodFamily_snd eA eB v)
  have h_hol (w : ιA ⊕ ιB → ℂ) : HolomorphicAt (fun v ↦ (prodFamily eA eB v).left) w :=
    holomorphicAt_prodFamily' eA eB w (hholA _) (hholB _)
  refine ⟨κ, hκ, ?_, prodFamily eA eB, sumLattice ΛA ΛB, sumDomain DA DB, ?_, ?_, h_hol, hD,
    hκ_eq, ?_, discreteTopology_sumLattice hdiscA hdiscB, ?_⟩
  · rw [← Fintype.card_sum, hκ_eq, hvol, hκA_eq, hκB_eq, Fintype.card_sum, pow_add]
    field_simp
  · intro w
    rw [prodFamily_eq_zero_iff, hkerA, hkerB]
    exact mem_sumLattice.symm
  · exact prodFamily_surjective eA eB hsurjA hsurjB
  · -- the derivative clause: near `0` the coordinates of the product chart along the family are
    -- the coordinates of the factors along the two families
    intro w k
    have h_zeroA : LandsIn (eA 0).left VA := by
      rw [map_zero]
      exact hzA.zero_landsIn (specMap_comp_genericBase σ)
    have h_zeroB : LandsIn (eB 0).left VB := by
      rw [map_zero]
      exact hzB.zero_landsIn (specMap_comp_genericBase σ)
    have h_zero : LandsIn (prodFamily eA eB 0).left (prodOpen VA VB) := by
      rw [landsIn_prodOpen_iff, h_fst, h_snd]
      exact ⟨h_zeroA, h_zeroB⟩
    have h_near : ∀ᶠ v in 𝓝 (0 : ιA ⊕ ιB → ℂ),
        LandsIn (prodFamily eA eB v).left (prodOpen VA VB) :=
      (h_hol 0 (PointFn.isRegularOn_ofSection (0 : Γ((A ⊗ B).left, prodOpen VA VB))) h_zero).1
    rcases k with i | j
    · have h_eq : (fun v ↦ PointFn.ofSection (prodChart zA zB (Sum.inl i)) (of ℂ)
          (prodFamily eA eB v).left) =ᶠ[𝓝 0]
          (fun u ↦ PointFn.ofSection (zA i) (of ℂ) (eA u).left) ∘
            (restrictInl : (ιA ⊕ ιB → ℂ) →L[ℂ] (ιA → ℂ)) := by
        filter_upwards [h_near] with v hv
        rw [ofSection_prodChart_inl zA zB hv i, h_fst]
        rfl
      have h_diff : DifferentiableAt ℂ (fun u ↦ PointFn.ofSection (zA i) (of ℂ) (eA u).left)
          ((restrictInl : (ιA ⊕ ιB → ℂ) →L[ℂ] (ιA → ℂ)) 0) := by
        rw [map_zero]
        exact (hholA 0 (PointFn.isRegularOn_ofSection (zA i)) h_zeroA).2.differentiableAt
      have h_vec : (restrictInl : (ιA ⊕ ιB → ℂ) →L[ℂ] (ιA → ℂ))
          ((Matrix.fromBlocks PA 0 0 PB).mulVec w) = PA.mulVec (w ∘ Sum.inl) := by
        conv_lhs => rw [← Sum.elim_comp_inl_inr w, Matrix.fromBlocks_mulVec]
        simp
      rw [h_eq.fderiv_eq, fderiv_comp _ h_diff (ContinuousLinearMap.differentiableAt _),
        ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply, h_vec, map_zero]
      exact hderA (w ∘ Sum.inl) i
    · have h_eq : (fun v ↦ PointFn.ofSection (prodChart zA zB (Sum.inr j)) (of ℂ)
          (prodFamily eA eB v).left) =ᶠ[𝓝 0]
          (fun u ↦ PointFn.ofSection (zB j) (of ℂ) (eB u).left) ∘
            (restrictInr : (ιA ⊕ ιB → ℂ) →L[ℂ] (ιB → ℂ)) := by
        filter_upwards [h_near] with v hv
        rw [ofSection_prodChart_inr zA zB hv j, h_snd]
        rfl
      have h_diff : DifferentiableAt ℂ (fun u ↦ PointFn.ofSection (zB j) (of ℂ) (eB u).left)
          ((restrictInr : (ιA ⊕ ιB → ℂ) →L[ℂ] (ιB → ℂ)) 0) := by
        rw [map_zero]
        exact (hholB 0 (PointFn.isRegularOn_ofSection (zB j)) h_zeroB).2.differentiableAt
      have h_vec : (restrictInr : (ιA ⊕ ιB → ℂ) →L[ℂ] (ιB → ℂ))
          ((Matrix.fromBlocks PA 0 0 PB).mulVec w) = PB.mulVec (w ∘ Sum.inr) := by
        conv_lhs => rw [← Sum.elim_comp_inl_inr w, Matrix.fromBlocks_mulVec]
        simp
      rw [h_eq.fderiv_eq, fderiv_comp _ h_diff (ContinuousLinearMap.differentiableAt _),
        ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply, h_vec, map_zero]
      exact hderB (w ∘ Sum.inr) j
  · -- universality, componentwise
    intro W _ γ hγ
    obtain ⟨FA, hFA⟩ := hunivA ((compHom (fst A B)).comp γ) (hγ.comp_hom (fst A B).left)
    obtain ⟨FB, hFB⟩ := hunivB ((compHom (snd A B)).comp γ) (hγ.comp_hom (snd A B).left)
    refine ⟨ContinuousLinearMap.pi (Sum.elim (fun i ↦ (ContinuousLinearMap.proj i).comp FA)
      (fun j ↦ (ContinuousLinearMap.proj j).comp FB)),
      fun v ↦ CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
    · rw [prodFamily_fst]
      exact hFA v
    · rw [prodFamily_snd]
      exact hFB v

end New.Arakelov

namespace New.Arakelov

open CategoryTheory AlgebraicGeometry CommRingCat NumberField MeasureTheory MonoidalCategory
  CartesianMonoidalCategory Limits

/-! ### Heights of products -/

section Height

variable {K : Type} [Field K] [NumberField K] {A B : Over (Spec (of (𝓞 K)))} [AddObj A] [AddObj B]
  {ιA ιB : Type} [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB]
  {VA : A.left.Opens} {VB : B.left.Opens} {zA : ιA → Γ(A.left, VA)} {zB : ιB → Γ(B.left, VB)}
  {mA : ℤ → Matrix ιA ιA (of K)} {mB : ℤ → Matrix ιB ιB (of K)}

/-- **Faltings heights add on products**, in the product chart; no projective embedding. -/
theorem IsFaltingsHeight.prod' {dA dB : ℕ} (hsmA : SmoothOfRelativeDimension dA A.hom)
    (hsmB : SmoothOfRelativeDimension dB B.hom) (hzA : IsLieChart A (genericBase K) VA zA mA)
    (hzB : IsLieChart B (genericBase K) VB zB mB) {xA xB : ℝ} (hA : IsFaltingsHeight A zA xA)
    (hB : IsFaltingsHeight B zB xB) :
    IsFaltingsHeight (A ⊗ B) (prodChart zA zB) (xA + xB) := by
  obtain ⟨PA, hPA, κA, hκA, h_perA, rfl⟩ := hA
  obtain ⟨PB, hPB, κB, hκB, h_perB, rfl⟩ := hB
  choose κ hκ hκ_pow h_per using fun σ ↦
    IsPeriodDatum.prod' hzA hzB (h_perA σ) (h_perB σ) (hκA σ) (hκB σ)
  have hP (σ : K →+* ℂ) : (Matrix.fromBlocks (PA σ) 0 0 (PB σ)).det ≠ 0 := by
    rw [Matrix.det_fromBlocks_zero₁₂]
    exact mul_ne_zero (hPA σ) (hPB σ)
  refine ⟨fun σ ↦ Matrix.fromBlocks (PA σ) 0 0 (PB σ), hP, κ, hκ, h_per, ?_⟩
  obtain ⟨d₁, hd₁, h₁⟩ := exists_single_mem_lieLattice hsmA hzA
  obtain ⟨d₂, hd₂, h₂⟩ := exists_single_mem_lieLattice hsmB hzB
  have hdA (i : ιA) : (Pi.single i ((d₁ * d₂ : 𝓞 K) : K) : ιA → K) ∈ lieLattice A zA := by
    have h := Submodule.smul_mem _ d₂ (h₁ i)
    have h_eq : d₂ • (Pi.single i (d₁ : K) : ιA → K) = Pi.single i ((d₁ * d₂ : 𝓞 K) : K) := by
      funext k
      by_cases hk : k = i
      · subst hk
        simp [Algebra.smul_def, mul_comm]
      · simp [hk]
    rwa [h_eq] at h
  have hdB (j : ιB) : (Pi.single j ((d₁ * d₂ : 𝓞 K) : K) : ιB → K) ∈ lieLattice B zB := by
    have h := Submodule.smul_mem _ d₁ (h₂ j)
    have h_eq : d₁ • (Pi.single j (d₂ : K) : ιB → K) = Pi.single j ((d₁ * d₂ : 𝓞 K) : K) := by
      funext k
      by_cases hk : k = j
      · subst hk
        simp [Algebra.smul_def]
      · simp [hk]
    rwa [h_eq] at h
  simp only [faltingsHeightInChart]
  rw [lieLattice_prod hzA hzB,
    deg_ofPeriods_prodLattice PA hPA κA hκA PB hPB κB hκB κ hκ hκ_pow hP (lieLattice_fg hsmA hzA)
      (lieLattice_fg hsmB hzB) (mul_ne_zero hd₁ hd₂) hdA hdB]
  ring

/-- **The Faltings height is additive on products**: for `A`, `B` smooth over `Spec 𝓞 K`, each
with a Faltings height in some chart (no projective embedding, no properness),
`faltingsHeight (A ⊗ B) = faltingsHeight A + faltingsHeight B`. -/
theorem faltingsHeight_prod' {dA dB : ℕ} (hsmA : SmoothOfRelativeDimension dA A.hom)
    (hsmB : SmoothOfRelativeDimension dB B.hom) (hzA : IsLieChart A (genericBase K) VA zA mA)
    (hzB : IsLieChart B (genericBase K) VB zB mB) {xA xB : ℝ} (hA : IsFaltingsHeight A zA xA)
    (hB : IsFaltingsHeight B zB xB) :
    faltingsHeight (A ⊗ B) = faltingsHeight A + faltingsHeight B := by
  rw [faltingsHeight_eq_of_fintype (smoothOfRelativeDimension_prod hsmA hsmB) (hzA.prod hzB)
      (IsFaltingsHeight.prod' hsmA hsmB hzA hzB hA hB),
    faltingsHeight_eq_of_fintype hsmA hzA hA, faltingsHeight_eq_of_fintype hsmB hzB hB]

end Height

/-! ### The predicate `HasHeight` -/

/-- `A` is smooth of some relative dimension over `Spec 𝓞 K` and has a Faltings height in some
chart at the origin of its generic fibre (indexed by some `Fin n`, with the action of `ℤ`).
Unlike `HasFaltingsHeight`, no projective embedding of the integral model is asked for. -/
structure HasHeight {K : Type} [Field K] [NumberField K] (A : Over (Spec (of (𝓞 K)))) [AddObj A] :
    Prop where
  /-- `A` is smooth of some relative dimension. -/
  smooth : ∃ d : ℕ, SmoothOfRelativeDimension d A.hom
  /-- `A` has a Faltings height in some chart. -/
  height : ∃ (n : ℕ) (V : A.left.Opens) (z : Fin n → Γ(A.left, V))
    (m : ℤ → Matrix (Fin n) (Fin n) (of K)) (x : ℝ),
    IsLieChart A (genericBase K) V z m ∧ IsFaltingsHeight A z x

section Predicate

variable {K : Type} [Field K] [NumberField K] {A B : Over (Spec (of (𝓞 K)))} [AddObj A] [AddObj B]

/-- The predicate with a projective embedding implies the predicate without. -/
theorem HasFaltingsHeight.hasHeight (h : HasFaltingsHeight A) : HasHeight A :=
  ⟨h.smooth, h.height⟩

/-- A Faltings height computed in a chart indexed by any finite type gives `HasHeight`. -/
theorem hasHeight_of_isFaltingsHeight {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (hsm : SmoothOfRelativeDimension d A.hom) {V : A.left.Opens} {z : ι → Γ(A.left, V)}
    {m : ℤ → Matrix ι ι (of K)} (hz : IsLieChart A (genericBase K) V z m) {x : ℝ}
    (hx : IsFaltingsHeight A z x) : HasHeight A :=
  ⟨⟨d, hsm⟩, Fintype.card ι, V, z ∘ (Fintype.equivFin ι).symm, _, x,
    hz.reindex (Fintype.equivFin ι).symm,
    hx.reindex (lieLattice_fg hsm hz) (Fintype.equivFin ι).symm⟩

/-- **Period data at every embedding give a height.** -/
theorem hasHeight_of_isPeriodDatum {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (hsm : SmoothOfRelativeDimension d A.hom) {V : A.left.Opens} {z : ι → Γ(A.left, V)}
    {m : ℤ → Matrix ι ι (of K)} (hz : IsLieChart A (genericBase K) V z m)
    {P : (K →+* ℂ) → Matrix ι ι ℂ} (hP : ∀ σ, (P σ).det ≠ 0) {κ : (K →+* ℂ) → ℝ}
    (hκ : ∀ σ, 0 < κ σ) (h_per : ∀ σ, IsPeriodDatum A z σ (P σ) (κ σ)) : HasHeight A :=
  hasHeight_of_isFaltingsHeight hsm hz ⟨P, hP, κ, hκ, h_per, rfl⟩

/-- **Existence of the height from uniformisations of the complex fibres.** If `A` is smooth of
relative dimension `d` and, for every embedding `σ : K →+* ℂ`, some base change of `A` along the
complex base of `σ` has a uniformisation by `ℂ^d`, then `A` has a height. Nothing is asked of the
integral model. -/
theorem hasHeight_of_uniformisation {d : ℕ} (hsm : SmoothOfRelativeDimension d A.hom)
    (h : ∀ σ : K →+* ℂ, ∃ (A' : Over (Spec (of ℂ))) (_ : AddObj A')
      (p : (Over.map (complexBase σ)).obj A' ⟶ A),
      IsGroupBaseChange (R := ℤ) (complexBase σ) p ∧ Nonempty (Uniformisation A' (Fin d → ℂ))) :
    HasHeight A := by
  obtain ⟨V, z, m, hm⟩ := exists_isLieChart (O := ℤ) hsm (genericBase K)
  have hz : IsLieChart A (genericBase K) V z fun a ↦ (m a).map (𝟙 (of K)) := hm (by simp)
  obtain ⟨x, hx⟩ := exists_isFaltingsHeight_of_uniformisation hz fun σ ↦ by
    obtain ⟨A', _, p, hp, hu⟩ := h σ
    exact ⟨A', inferInstance, inferInstance, p, hp, hu⟩
  exact ⟨⟨d, hsm⟩, d, V, z, _, x, hz, hx⟩

/-- The product of two group schemes with a height has one. -/
theorem HasHeight.prod (hA : HasHeight A) (hB : HasHeight B) : HasHeight (A ⊗ B) := by
  obtain ⟨⟨dA, hsmA⟩, nA, VA, zA, mA, xA, hzA, hxA⟩ := hA
  obtain ⟨⟨dB, hsmB⟩, nB, VB, zB, mB, xB, hzB, hxB⟩ := hB
  exact hasHeight_of_isFaltingsHeight (smoothOfRelativeDimension_prod hsmA hsmB) (hzA.prod hzB)
    (IsFaltingsHeight.prod' hsmA hsmB hzA hzB hxA hxB)

/-- **The Faltings height is additive on products** of group schemes with a height. -/
theorem faltingsHeight_tensor' (hA : HasHeight A) (hB : HasHeight B) :
    faltingsHeight (A ⊗ B) = faltingsHeight A + faltingsHeight B := by
  obtain ⟨⟨dA, hsmA⟩, nA, VA, zA, mA, xA, hzA, hxA⟩ := hA
  obtain ⟨⟨dB, hsmB⟩, nB, VB, zB, mB, xB, hzB, hxB⟩ := hB
  exact faltingsHeight_prod' hsmA hsmB hzA hzB hxA hxB

/-- Iterated products of a group scheme with a height have one. -/
theorem HasHeight.iterProd (hA : HasHeight A) : ∀ n : ℕ, HasHeight (iterProd A n)
  | 0 => hA
  | n + 1 => (hA.iterProd n).prod hA

/-- `faltingsHeight (iterProd A n) = (n + 1) * faltingsHeight A` for a group scheme with a
height. -/
theorem faltingsHeight_iterProd' (hA : HasHeight A) :
    ∀ n : ℕ, faltingsHeight (iterProd A n) = ((n + 1 : ℕ) : ℝ) * faltingsHeight A
  | 0 => by
      change faltingsHeight A = ((0 + 1 : ℕ) : ℝ) * faltingsHeight A
      simp
  | n + 1 => by
    change faltingsHeight (iterProd A n ⊗ A) = _
    rw [faltingsHeight_tensor' (hA.iterProd n) hA, faltingsHeight_iterProd' hA n]
    push_cast
    ring

end Predicate

/-! ### Base change -/

/-- Base change along an extension of number fields `K ⊆ K'` preserves `HasHeight` and the
height. -/
theorem HasHeight.baseChange {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K']
    [Algebra K K'] {A : Over (Spec (of (𝓞 K)))} [AddObj A] {A' : Over (Spec (of (𝓞 K')))}
    [AddObj A'] {p : (Over.map (intBase K K')).obj A' ⟶ A}
    (h : IsGroupBaseChange (intBase K K') (R := ℤ) p) (hA : HasHeight A) :
    HasHeight A' ∧ faltingsHeight A' = faltingsHeight A := by
  obtain ⟨⟨d, hsm⟩, n, V, z, m, x, hz, hx⟩ := hA
  have hsm' : SmoothOfRelativeDimension d A'.hom := MorphismProperty.of_isPullback h.isPullback hsm
  have hz' : IsLieChart A' (genericBase K') (p.left ⁻¹ᵁ V) (pullChart p z)
      (fun a ↦ (m a).map (ofHom (algebraMap K K'))) := isLieChart_pullChart h hz
  have hx' : IsFaltingsHeight A' (pullChart p z) x := hx.baseChange h hsm hz
  refine ⟨⟨⟨d, hsm'⟩, n, _, _, _, x, hz', hx'⟩, ?_⟩
  rw [faltingsHeight_eq hsm' hz' hx', faltingsHeight_eq hsm hz hx]

/-- Base change along any ring homomorphism `φ : K →+* K'` of number fields preserves
`HasHeight` and the height. -/
theorem HasHeight.ringHom {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K']
    (φ : K →+* K') {A : Over (Spec (of (𝓞 K)))} [AddObj A] {A' : Over (Spec (of (𝓞 K')))}
    [AddObj A'] {p : (Over.map (intBaseOfRingHom φ)).obj A' ⟶ A}
    (h : IsGroupBaseChange (intBaseOfRingHom φ) (R := ℤ) p) (hA : HasHeight A) :
    HasHeight A' ∧ faltingsHeight A' = faltingsHeight A := by
  let : Algebra K K' := φ.toAlgebra
  have hmap : ringOfIntegersMap φ = algebraMap (𝓞 K) (𝓞 K') := by ext x; rfl
  have hbase : intBaseOfRingHom φ = intBase K K' := by
    simp only [intBaseOfRingHom, intBase, hmap]
  have h_cast : ∀ {b : Spec (of (𝓞 K')) ⟶ Spec (of (𝓞 K))} (_ : intBaseOfRingHom φ = b),
      ∃ p' : (Over.map b).obj A' ⟶ A, IsGroupBaseChange b (R := ℤ) p' := by
    intro b hb
    subst hb
    exact ⟨p, h⟩
  obtain ⟨p', hp'⟩ := h_cast hbase
  exact hA.baseChange hp'

/-! ### Model independence (node (U)) for `HasHeight` -/

/-- **Two models with the same generic fibre have the same height**, `B` with a height in the
sense of `HasHeight`; then `A` has a height too. -/
theorem hasHeight_and_faltingsHeight_eq_of_genericFibre {K : Type} [Field K] [NumberField K]
    {A B : Over (Spec (of (𝓞 K)))} [AddObj A] [AddObj B] [UniversallyClosed A.hom]
    [UniversallyClosed B.hom] {X : Over (Spec (of K))} [AddObj X]
    {p : (Over.map (genericBase K)).obj X ⟶ A} {q : (Over.map (genericBase K)).obj X ⟶ B}
    (hp : IsGroupBaseChange (R := ℤ) (genericBase K) p)
    (hq : IsGroupBaseChange (R := ℤ) (genericBase K) q)
    {dA : ℕ} (hsmA : SmoothOfRelativeDimension dA A.hom) (hB : HasHeight B) :
    HasHeight A ∧ faltingsHeight A = faltingsHeight B := by
  obtain ⟨⟨dB, hsmB⟩, n, V', z', m', xB, hz', hxB⟩ := hB
  obtain ⟨V, z, m, hm⟩ := exists_isLieChart (O := ℤ) hsmA (genericBase K)
  have hz : IsLieChart A (genericBase K) V z fun a ↦ (m a).map (𝟙 (of K)) := hm (by simp)
  obtain rfl : dA = n := by
    have h := (genTangentEquiv hp hq hz hz' (genDualBase_eq K)).finrank_eq
    rwa [Module.finrank_fin_fun, Module.finrank_fin_fun] at h
  have hA : IsFaltingsHeight A z xB := IsFaltingsHeight.of_genericFibre hp hq hsmA hsmB hz hz' hxB
  refine ⟨⟨⟨dA, hsmA⟩, dA, V, z, _, xB, hz, hA⟩, ?_⟩
  rw [faltingsHeight_eq hsmA hz hA, faltingsHeight_eq hsmB hz' hxB]

/-- **Model independence across number fields**, for `HasHeight`: two universally closed models
`A / 𝓞 K`, `B / 𝓞 K'` with heights whose base changes to `𝓞 L'` have the same generic fibre have
the same height. -/
theorem faltingsHeight_eq_of_genericFibre_ringHom' {K K' L' : Type} [Field K] [NumberField K]
    [Field K'] [NumberField K'] [Field L'] [NumberField L'] (φ_A : K →+* L') (φ_B : K' →+* L')
    {A : Over (Spec (of (𝓞 K)))} [AddObj A] [UniversallyClosed A.hom] (hA : HasHeight A)
    {B : Over (Spec (of (𝓞 K')))} [AddObj B] [UniversallyClosed B.hom] (hB : HasHeight B)
    {A' B' : Over (Spec (of (𝓞 L')))} [AddObj A'] [AddObj B']
    {p_A : (Over.map (intBaseOfRingHom φ_A)).obj A' ⟶ A}
    (h_bc_A : IsGroupBaseChange (intBaseOfRingHom φ_A) (R := ℤ) p_A)
    {p_B : (Over.map (intBaseOfRingHom φ_B)).obj B' ⟶ B}
    (h_bc_B : IsGroupBaseChange (intBaseOfRingHom φ_B) (R := ℤ) p_B)
    {X : Over (Spec (of L'))} [AddObj X]
    {p : (Over.map (genericBase L')).obj X ⟶ A'} {q : (Over.map (genericBase L')).obj X ⟶ B'}
    (hp : IsGroupBaseChange (R := ℤ) (genericBase L') p)
    (hq : IsGroupBaseChange (R := ℤ) (genericBase L') q) :
    faltingsHeight A = faltingsHeight B := by
  obtain ⟨hA', h_eq_A⟩ := hA.ringHom φ_A h_bc_A
  obtain ⟨hB', h_eq_B⟩ := hB.ringHom φ_B h_bc_B
  have : UniversallyClosed A'.hom := MorphismProperty.of_isPullback h_bc_A.isPullback inferInstance
  have : UniversallyClosed B'.hom := MorphismProperty.of_isPullback h_bc_B.isPullback inferInstance
  obtain ⟨dA', hsmA'⟩ := hA'.smooth
  rw [← h_eq_A, ← h_eq_B]
  exact (hasHeight_and_faltingsHeight_eq_of_genericFibre hp hq hsmA' hB').2

end New.Arakelov

namespace ERH.BottomCMModelFamily

open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Arakelov

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
  {P : New.Parameters k} (M : BottomCMModelFamily P)

/-- Every model `M.A Φ` in an embedding-free `BottomCMModelFamily` satisfies `HasHeight (M.A Φ)`. -/
theorem hasHeight_model (Φ : P.BottomCMType) : HasHeight (M.A Φ) :=
  ⟨⟨Module.finrank ℚ k, M.smooth Φ⟩, M.hasHeight Φ⟩

/-- **Embedding-free Geometric Node (S) from an integral stable-product isomorphism:**
no projective embedding of `A_s` or `M.A Φ_vac` is required! -/
theorem faltingsHeight_eq_finrank_mul_of_stableProductIso
    (s : ℕ) {L_s L' : Type} [Field L_s] [NumberField L_s] [Field L'] [NumberField L']
    (φ_s : L_s →+* L') (φ_bot : M.K P.vacuumBottomCMType →+* L')
    {A_s : Over (Spec (of (𝓞 L_s)))} [New.AddObj A_s] (hAs : HasHeight A_s)
    {A_s' A_bot' : Over (Spec (of (𝓞 L')))} [New.AddObj A_s'] [New.AddObj A_bot']
    {p_s : (Over.map (intBaseOfRingHom φ_s)).obj A_s' ⟶ A_s}
    (h_bc_s : IsGroupBaseChange (intBaseOfRingHom φ_s) (R := ℤ) p_s)
    {p_bot : (Over.map (intBaseOfRingHom φ_bot)).obj A_bot' ⟶ M.A P.vacuumBottomCMType}
    (h_bc_bot : IsGroupBaseChange (intBaseOfRingHom φ_bot) (R := ℤ) p_bot)
    {m : ℕ} (hm : 0 < m)
    {p_iso : (Over.map (𝟙 (Spec (of (𝓞 L'))))).obj (iterProd A_s' (m - 1)) ⟶
      iterProd A_bot' (Module.finrank P.F (P.E s) * m - 1)}
    (h_iso : IsGroupBaseChange (𝟙 (Spec (of (𝓞 L')))) (R := ℤ) p_iso) :
    faltingsHeight A_s = (Module.finrank P.F (P.E s) : ℝ) * M.height P.vacuumBottomCMType := by
  obtain ⟨hAs', h_eq_s⟩ := hAs.ringHom φ_s h_bc_s
  obtain ⟨hAbot', h_eq_bot⟩ := (M.hasHeight_model P.vacuumBottomCMType).ringHom φ_bot h_bc_bot
  have hd_pos : 0 < Module.finrank P.F (P.E s) := Module.finrank_pos
  have hdm_pos : 0 < Module.finrank P.F (P.E s) * m := Nat.mul_pos hd_pos hm
  have hid : 𝟙 (Spec (of (𝓞 L'))) = intBaseOfRingHom (RingHom.id L') := by
    have hrm : ringOfIntegersMap (RingHom.id L') = RingHom.id (𝓞 L') := by ext x; rfl
    rw [intBaseOfRingHom, hrm]
    exact (Spec.map_id _).symm
  have h_iso' : ∃ p' : (Over.map (intBaseOfRingHom (RingHom.id L'))).obj (iterProd A_s' (m - 1)) ⟶
      iterProd A_bot' (Module.finrank P.F (P.E s) * m - 1),
      IsGroupBaseChange (intBaseOfRingHom (RingHom.id L')) (R := ℤ) p' := by
    rw [← hid]; exact ⟨p_iso, h_iso⟩
  obtain ⟨p', hp'⟩ := h_iso'
  have h_pow_eq : faltingsHeight (iterProd A_s' (m - 1)) =
      faltingsHeight (iterProd A_bot' (Module.finrank P.F (P.E s) * m - 1)) :=
    ((hAbot'.iterProd _).ringHom (RingHom.id L') hp').2
  rw [faltingsHeight_iterProd' hAs' (m - 1),
    faltingsHeight_iterProd' hAbot' (Module.finrank P.F (P.E s) * m - 1),
    Nat.sub_add_cancel hm, Nat.sub_add_cancel hdm_pos, h_eq_s, h_eq_bot] at h_pow_eq
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  apply mul_left_cancel₀ hm_ne
  rw [h_pow_eq, Nat.cast_mul]
  change ((Module.finrank P.F (P.E s) : ℝ) * (m : ℝ)) * M.height P.vacuumBottomCMType =
    (m : ℝ) * ((Module.finrank P.F (P.E s) : ℝ) * M.height P.vacuumBottomCMType)
  ring

/-- **Embedding-free generic-fibre Galois invariance (`ERH.YuanZhangAveraged.gal_invariant`):** -/
theorem gal_invariant_of_genericFibre_galConj
    (h_conj : ∀ (γ : Gal(New.galoisClosureC P.F / ℚ)) (Φ : P.BottomCMType),
      ∃ (L' : Type) (_ : Field L') (_ : NumberField L')
        (φ₁ : M.K Φ →+* L') (φ₂ : M.K (P.galActCMType γ Φ) →+* L')
        (A₁' A₂' : Over (Spec (of (𝓞 L')))) (_ : New.AddObj A₁') (_ : New.AddObj A₂')
        (p₁ : (Over.map (intBaseOfRingHom φ₁)).obj A₁' ⟶ M.A Φ)
        (p₂ : (Over.map (intBaseOfRingHom φ₂)).obj A₂' ⟶ M.A (P.galActCMType γ Φ))
        (X : Over (Spec (of L'))) (_ : New.AddObj X)
        (g₁ : (Over.map (genericBase L')).obj X ⟶ A₁')
        (g₂ : (Over.map (genericBase L')).obj X ⟶ A₂'),
        IsGroupBaseChange (intBaseOfRingHom φ₁) (R := ℤ) p₁ ∧
        IsGroupBaseChange (intBaseOfRingHom φ₂) (R := ℤ) p₂ ∧
        IsGroupBaseChange (genericBase L') (R := ℤ) g₁ ∧
        IsGroupBaseChange (genericBase L') (R := ℤ) g₂) :
    ∀ (γ : Gal(New.galoisClosureC P.F / ℚ)) (Φ : P.BottomCMType),
      M.height (P.galActCMType γ Φ) = M.height Φ := by
  intro γ Φ
  obtain ⟨L', _, _, φ₁, φ₂, A₁', A₂', _, _, p₁, p₂, X, _, g₁, g₂, h₁, h₂, hg₁, hg₂⟩ := h_conj γ Φ
  exact (faltingsHeight_eq_of_genericFibre_ringHom' φ₁ φ₂
    (M.hasHeight_model Φ) (M.hasHeight_model (P.galActCMType γ Φ)) h₁ h₂ hg₁ hg₂).symm

/-- **Embedding-free Geometric Node (S) from a GENERIC-FIBRE stable-product isomorphism:**
no projective embedding of `A_s` or `M.A Φ_vac`, and no integral product isomorphism! -/
theorem faltingsHeight_eq_finrank_mul_of_genericFibre_stableProductIso
    (s : ℕ) {L_s L' : Type} [Field L_s] [NumberField L_s] [Field L'] [NumberField L']
    (φ_s : L_s →+* L') (φ_bot : M.K P.vacuumBottomCMType →+* L')
    {A_s : Over (Spec (of (𝓞 L_s)))} [New.AddObj A_s] [UniversallyClosed A_s.hom]
    (hAs : HasHeight A_s)
    {A_s' A_bot' : Over (Spec (of (𝓞 L')))} [New.AddObj A_s'] [New.AddObj A_bot']
    {p_s : (Over.map (intBaseOfRingHom φ_s)).obj A_s' ⟶ A_s}
    (h_bc_s : IsGroupBaseChange (intBaseOfRingHom φ_s) (R := ℤ) p_s)
    {p_bot : (Over.map (intBaseOfRingHom φ_bot)).obj A_bot' ⟶ M.A P.vacuumBottomCMType}
    (h_bc_bot : IsGroupBaseChange (intBaseOfRingHom φ_bot) (R := ℤ) p_bot)
    {m : ℕ} (hm : 0 < m)
    {X : Over (Spec (of L'))} [New.AddObj X]
    {g_s : (Over.map (genericBase L')).obj X ⟶ iterProd A_s' (m - 1)}
    {g_bot : (Over.map (genericBase L')).obj X ⟶
      iterProd A_bot' (Module.finrank P.F (P.E s) * m - 1)}
    (hg_s : IsGroupBaseChange (genericBase L') (R := ℤ) g_s)
    (hg_bot : IsGroupBaseChange (genericBase L') (R := ℤ) g_bot) :
    faltingsHeight A_s = (Module.finrank P.F (P.E s) : ℝ) * M.height P.vacuumBottomCMType := by
  obtain ⟨hAs', h_eq_s⟩ := hAs.ringHom φ_s h_bc_s
  obtain ⟨hAbot', h_eq_bot⟩ := (M.hasHeight_model P.vacuumBottomCMType).ringHom φ_bot h_bc_bot
  have : UniversallyClosed A_s'.hom :=
    MorphismProperty.of_isPullback h_bc_s.isPullback inferInstance
  have : UniversallyClosed A_bot'.hom :=
    MorphismProperty.of_isPullback h_bc_bot.isPullback inferInstance
  have hd_pos : 0 < Module.finrank P.F (P.E s) := Module.finrank_pos
  have hdm_pos : 0 < Module.finrank P.F (P.E s) * m := Nat.mul_pos hd_pos hm
  obtain ⟨d_pow, hsm_pow⟩ := (hAs'.iterProd (m - 1)).smooth
  have h_pow_eq : faltingsHeight (iterProd A_s' (m - 1)) =
      faltingsHeight (iterProd A_bot' (Module.finrank P.F (P.E s) * m - 1)) :=
    (hasHeight_and_faltingsHeight_eq_of_genericFibre hg_s hg_bot hsm_pow (hAbot'.iterProd _)).2
  rw [faltingsHeight_iterProd' hAs' (m - 1),
    faltingsHeight_iterProd' hAbot' (Module.finrank P.F (P.E s) * m - 1),
    Nat.sub_add_cancel hm, Nat.sub_add_cancel hdm_pos, h_eq_s, h_eq_bot] at h_pow_eq
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  apply mul_left_cancel₀ hm_ne
  rw [h_pow_eq, Nat.cast_mul]
  change ((Module.finrank P.F (P.E s) : ℝ) * (m : ℝ)) * M.height P.vacuumBottomCMType =
    (m : ℝ) * ((Module.finrank P.F (P.E s) : ℝ) * M.height P.vacuumBottomCMType)
  ring

end ERH.BottomCMModelFamily
