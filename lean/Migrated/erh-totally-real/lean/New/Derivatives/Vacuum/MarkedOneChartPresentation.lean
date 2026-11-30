import New.Derivatives.Vacuum.MarkedSquarePresentation

/-!
# One-Chart Primitive Presentation for Native Marked Jet Integrality

Eliminates ALL 12 square-scheme & `q⁻¹`-rescaling hypotheses
`(T, [IsAbelianScheme T], V₂, Y₂, M₂, hc₂, hi₂, x, y, hx, hy, (q : ℂ)⁻¹)` from
`New.Parameters.norm_jet_rescale_of_primitive_presentation` (`MarkedPhysicalEndpoint.lean:97`)
for every totally real base field `k`:

1. `New.MarkedFrame.MatchedFormalPoint.square`: given a single `MatchedFormalPoint M₁` on `A` over
   `Spec ⟨O⟩` and a projective embedding `hemb : N.IsProjEmbedding A.hom`, constructs the canonical
   product `MatchedFormalPoint` on `A ⊗ A` for `U.square hemb` at `fun j ↦ t j.2` (proving
   `ReadsMarkedGerms` via the Segre affine chart `LineBundle.isProjEmbedding_pi` +
   `exists_affine_chart` + `exists_eq_pow_mul_of_isAffineOpen`).
2. `New.Parameters.norm_jet_rescale_of_one_chart_presentation` and
   `ERH.ThetaModel.hasStandardDataIntegrality_of_oneChartPresentations`: discharge
   `P.HasStandardDataIntegrality (ERH.ThetaModel.sourceProfile M)` at `P.markedDiscrClearer`
   directly from ONE `δ`-independent single-scheme, one-chart presentation on `A` alone per
   `(s, p, ιₚ)`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory NumberField MvPowerSeries Filter New.PointFn
open scoped Topology Classical

namespace New

namespace MarkedFrame

section SquareMatchedFormalPoint

variable {O X Y ι : Type} [CommRing O] [ValuativeArc O] [Fintype X] [Fintype Y] [Finite ι]
  {A : Over (Spec ⟨O⟩)} [IsAbelianScheme A] {N : LineBundle A.left ι}
  {U : Uniformisation A (X → ℂ)} {t : X → ℂ} {p : ℕ} [Fact p.Prime] [PadicPlace p]

private lemma alongLine_C (v : X → ℂ) (a : ℂ) :
    alongLine v (MvPowerSeries.C a) = PowerSeries.C a := by
  simp [alongLine, rescale_eq_subst, subst_C]
  rfl

private lemma alongLine_zero_constantCoeff (F : MvPowerSeries X ℂ) :
    PowerSeries.constantCoeff (alongLine 0 F) = MvPowerSeries.constantCoeff F := by
  rw [alongLine_eq_subst]
  have h0 : ∀ x : X, PowerSeries.constantCoeff (linearSeries (fun _ : Unit ↦ (0 : X → ℂ) x)) = 0 := by
    intro x; simp [linearSeries]
  have hzero : PowerSeries.constantCoeff ((F - MvPowerSeries.C (MvPowerSeries.constantCoeff F)).subst
      (fun x ↦ linearSeries (fun _ : Unit ↦ (0 : X → ℂ) x))) = 0 :=
    constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero h0) h0 (by simp)
  rw [← coe_substAlgHom (hasSubst_of_constantCoeff_zero h0), map_sub, coe_substAlgHom,
    subst_C, map_sub, sub_eq_zero] at hzero
  rwa [show PowerSeries.constantCoeff (MvPowerSeries.C (MvPowerSeries.constantCoeff F)) =
      MvPowerSeries.constantCoeff F from MvPowerSeries.constantCoeff_C _] at hzero

private lemma complexPoint_comp_hom (M₁ : MatchedFormalPoint (atGeneric U.expMap) t p Y) :
    M₁.complexPoint ≫ A.hom =
      specMap ((MvPowerSeries.C (σ := X)).comp (Spec.preimage (ValuativeArc.genericPt (O := O))).hom) := by
  let b : Spec ⟨ℂ⟩ ⟶ Spec ⟨O⟩ := ValuativeArc.genericPt (O := O)
  have h_eq : (Spec.preimage (M₁.complexPoint ≫ A.hom)).hom =
      (MvPowerSeries.C (σ := X)).comp (Spec.preimage b).hom := by
    refine RingHom.ext fun a ↦ ?_
    let g_a : PointFn A.left := fun B u ↦ (Spec.preimage (u ≫ A.hom)).hom a
    have hg_a : g_a.IsRegularOn ⊤ := by
      intro B₁ B₂ φ u _
      change (Spec.preimage ((Spec.map φ ≫ u) ≫ A.hom)).hom a =
        φ.hom ((Spec.preimage (u ≫ A.hom)).hom a)
      rw [Category.assoc, Spec.preimage_comp, Spec.preimage_map]
      rfl
    apply mvPowerSeries_eq_of_forall_line
    intro v
    have hread := M₁.reads g_a hg_a (by simp [LandsIn]) (by simp [LandsIn]) v
    have hconst : ∀ z : ℂ, g_a ⟨ℂ⟩ (atGeneric U.expMap (z • (t * v))) = (Spec.preimage b).hom a := by
      intro z
      have hw : atGeneric U.expMap (z • (t * v)) ≫ A.hom = b :=
        Over.w (toUnit (Over.mk b) ≫ U.expMap (z • (t * v)))
      change (Spec.preimage (atGeneric U.expMap (z • (t * v)) ≫ A.hom)).hom a = _
      rw [hw]
    simp_rw [hconst, taylorAtZero_const] at hread
    change alongLine v _ = alongLine v _
    rw [hread, RingHom.comp_apply, alongLine_C]
  rw [← Spec.map_preimage (M₁.complexPoint ≫ A.hom)]
  exact congrArg (fun f : O →+* MvPowerSeries X ℂ ↦ specMap f) h_eq

private lemma closedPoint_complexPoint_eq
    (M₁ : MatchedFormalPoint (atGeneric U.expMap) t p Y)
    (hc : CenteredAtIdentity M₁.complexPoint) :
    M₁.complexPoint (IsLocalRing.closedPoint (MvPowerSeries X ℂ)) =
      (atGeneric U.expMap 0) (IsLocalRing.closedPoint ℂ) := by
  let b : Spec ⟨ℂ⟩ ⟶ Spec ⟨O⟩ := ValuativeArc.genericPt (O := O)
  let e_inv : Spec ⟨O⟩ ⟶ (𝟙_ (Over (Spec ⟨O⟩))).left :=
    (toUnit (Over.mk (𝟙 (Spec ⟨O⟩)))).left
  have h_e_right : e_inv ≫ (𝟙_ (Over (Spec ⟨O⟩))).hom = 𝟙 (Spec ⟨O⟩) :=
    Over.w (toUnit (Over.mk (𝟙 (Spec ⟨O⟩))))
  have h_e_left : (𝟙_ (Over (Spec ⟨O⟩))).hom ≫ e_inv = 𝟙 (𝟙_ (Over (Spec ⟨O⟩))).left := by
    have h_over : Over.homMk (U := 𝟙_ (Over (Spec ⟨O⟩))) (V := 𝟙_ (Over (Spec ⟨O⟩)))
        ((𝟙_ (Over (Spec ⟨O⟩))).hom ≫ e_inv) (by rw [Category.assoc, h_e_right, Category.comp_id]) =
        𝟙 (𝟙_ (Over (Spec ⟨O⟩))) := Subsingleton.elim _ _
    exact congrArg Over.Hom.left h_over
  have h_toUnit_eq : (toUnit (Over.mk b)).left = b ≫ e_inv := by
    have h_over : toUnit (Over.mk b) =
        Over.homMk (U := Over.mk b) (V := 𝟙_ (Over (Spec ⟨O⟩))) (b ≫ e_inv)
          (by rw [Category.assoc, h_e_right, Category.comp_id]; rfl) := Subsingleton.elim _ _
    exact congrArg Over.Hom.left h_over
  have h_at0 : atGeneric U.expMap 0 = (b ≫ e_inv) ≫ (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A).left := by
    change (toUnit (Over.mk b) ≫ U.expMap 0).left = _
    rw [map_zero U.expMap, Over.comp_left, h_toUnit_eq]
  let x₀ : (Spec ⟨ℂ⟩) := IsLocalRing.closedPoint ℂ
  let x₁ : (Spec ⟨MvPowerSeries X ℂ⟩) := IsLocalRing.closedPoint (MvPowerSeries X ℂ)
  obtain ⟨y, hy⟩ := hc
  have hy' : (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A).left y = M₁.complexPoint x₁ := hy
  have hy_eq : y = e_inv (b x₀) := by
    have h1 : (𝟙_ (Over (Spec ⟨O⟩))).hom y = A.hom ((0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A).left y) := by
      have hw := congrArg (fun f : (𝟙_ (Over (Spec ⟨O⟩))).left ⟶ Spec ⟨O⟩ ↦ f y)
        (Over.w (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A))
      exact hw.symm.trans (Scheme.Hom.comp_apply _ _ _)
    have h2 : A.hom (M₁.complexPoint x₁) = b x₀ := by
      have h_clC : (specMap (MvPowerSeries.C (σ := X) (R := ℂ))) x₁ = x₀ := by
        apply PrimeSpectrum.ext
        change Ideal.comap (MvPowerSeries.C (σ := X) (R := ℂ)) (IsLocalRing.maximalIdeal _) =
          IsLocalRing.maximalIdeal ℂ
        rw [IsLocalRing.maximalIdeal_eq_bot]
        ext c
        simp only [Ideal.mem_comap, Ideal.mem_bot, IsLocalRing.mem_maximalIdeal,
          mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff, MvPowerSeries.constantCoeff_C,
          isUnit_iff_ne_zero, not_not]
      have h_split : specMap ((MvPowerSeries.C (σ := X) (R := ℂ)).comp (Spec.preimage b).hom) =
          specMap (MvPowerSeries.C (σ := X) (R := ℂ)) ≫ b := by
        unfold specMap
        rw [CommRingCat.ofHom_comp, Spec.map_comp]
        congr 1
        exact Spec.map_preimage b
      have h_eq_hom : M₁.complexPoint ≫ A.hom = specMap (MvPowerSeries.C (σ := X) (R := ℂ)) ≫ b :=
        (complexPoint_comp_hom M₁).trans h_split
      have hcomp : A.hom (M₁.complexPoint x₁) =
          b ((specMap (MvPowerSeries.C (σ := X) (R := ℂ))) x₁) := by
        have h0 := congrArg (fun f : Spec ⟨MvPowerSeries X ℂ⟩ ⟶ Spec ⟨O⟩ ↦ f x₁) h_eq_hom
        exact (Scheme.Hom.comp_apply _ _ _).symm.trans (h0.trans (Scheme.Hom.comp_apply _ _ _))
      rw [hcomp, h_clC]
    have h_id_y : e_inv ((𝟙_ (Over (Spec ⟨O⟩))).hom y) = y := by
      have hw := congrArg (fun f : (𝟙_ (Over (Spec ⟨O⟩))).left ⟶ (𝟙_ (Over (Spec ⟨O⟩))).left ↦ f y)
        h_e_left
      exact (Scheme.Hom.comp_apply _ _ _).symm.trans (hw.trans (by simp [Scheme.Hom.id_base]))
    rw [← h_id_y, h1, hy', h2]
  change M₁.complexPoint x₁ = (atGeneric U.expMap 0) x₀
  rw [← hy', hy_eq, h_at0, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]

private lemma landsIn_of_closedPoint_mem {R : Type} [CommRing R] [IsLocalRing R]
    {Z : Scheme.{0}} {x : Spec (CommRingCat.of R) ⟶ Z} {W : Z.Opens}
    (hx : x (IsLocalRing.closedPoint R) ∈ W) : LandsIn x W :=
  ((IsLocalRing.closedPoint_mem_iff (x ⁻¹ᵁ W)).1 hx).ge

private lemma specMap_constantCoeff_comp_complexPoint
    (M₁ : MatchedFormalPoint (atGeneric U.expMap) t p Y)
    (hc : CenteredAtIdentity M₁.complexPoint) :
    specMap (MvPowerSeries.constantCoeff (σ := X) (R := ℂ)) ≫ M₁.complexPoint = atGeneric U.expMap 0 := by
  let cc : MvPowerSeries X ℂ →+* ℂ := MvPowerSeries.constantCoeff (σ := X) (R := ℂ)
  obtain ⟨W, hW, hi0⟩ := exists_isAffineOpen_landsIn (atGeneric U.expMap 0)
  have hcpW : LandsIn M₁.complexPoint W :=
    landsIn_of_closedPoint_mem (by
      rw [closedPoint_complexPoint_eq M₁ hc]
      exact hi0 (show IsLocalRing.closedPoint ℂ ∈ (⊤ : (Spec ⟨ℂ⟩).Opens) from trivial))
  refine point_eq_of_ofSection_eq hW (hcpW.comp _) hi0 fun s ↦ ?_
  have h_eval : PointFn.ofSection s ⟨ℂ⟩ (specMap cc ≫ M₁.complexPoint) =
      cc (PointFn.ofSection s ⟨MvPowerSeries X ℂ⟩ M₁.complexPoint) :=
    PointFn.isRegularOn_ofSection s (CommRingCat.ofHom cc) M₁.complexPoint hcpW
  have h_read : alongLine 0 (PointFn.ofSection s ⟨MvPowerSeries X ℂ⟩ M₁.complexPoint) =
      taylorAtZero (fun z : ℂ ↦ PointFn.ofSection s ⟨ℂ⟩ (atGeneric U.expMap (z • (t * 0)))) :=
    M₁.reads (PointFn.ofSection s) (PointFn.isRegularOn_ofSection s) hi0 hcpW 0
  have h0 : (fun z : ℂ ↦ PointFn.ofSection s ⟨ℂ⟩ (atGeneric U.expMap (z • (t * 0)))) =
      fun _ ↦ PointFn.ofSection s ⟨ℂ⟩ (atGeneric U.expMap 0) := by
    funext z
    rw [mul_zero, smul_zero]
  rw [h0, taylorAtZero_const] at h_read
  calc PointFn.ofSection s ⟨ℂ⟩ (specMap cc ≫ M₁.complexPoint)
      = cc (PointFn.ofSection s ⟨MvPowerSeries X ℂ⟩ M₁.complexPoint) := h_eval
    _ = PowerSeries.constantCoeff (alongLine 0 (PointFn.ofSection s ⟨MvPowerSeries X ℂ⟩ M₁.complexPoint)) :=
        (alongLine_zero_constantCoeff _).symm
    _ = PowerSeries.constantCoeff (PowerSeries.C (PointFn.ofSection s ⟨ℂ⟩ (atGeneric U.expMap 0))) :=
        congrArg PowerSeries.constantCoeff h_read
    _ = PointFn.ofSection s ⟨ℂ⟩ (atGeneric U.expMap 0) := PowerSeries.constantCoeff_C _

private lemma specMap_rename_closedPoint {Z₁ Z₂ R : Type} [Fintype Z₁] [Fintype Z₂]
    [CommRing R] [IsLocalRing R] (f : Z₁ → Z₂) :
    (specMap (MvPowerSeries.rename (R := R) f).toRingHom)
      (IsLocalRing.closedPoint (MvPowerSeries Z₂ R)) =
      IsLocalRing.closedPoint (MvPowerSeries Z₁ R) := by
  have hloc : IsLocalHom (MvPowerSeries.rename (R := R) f).toRingHom := by
    refine ⟨fun g hg ↦ ?_⟩
    rw [MvPowerSeries.isUnit_iff_constantCoeff] at hg ⊢
    simpa [MvPowerSeries.constantCoeff_rename] using hg
  apply PrimeSpectrum.ext
  change Ideal.comap (MvPowerSeries.rename (R := R) f).toRingHom (IsLocalRing.maximalIdeal _) =
    IsLocalRing.maximalIdeal _
  exact ((IsLocalRing.local_hom_tfae (MvPowerSeries.rename (R := R) f).toRingHom).out 1 5).mp hloc

private lemma specMap_constantCoeff_closedPoint {Z R : Type} [CommRing R] [IsLocalRing R] :
    (specMap (MvPowerSeries.constantCoeff (σ := Z) (R := R)))
      (IsLocalRing.closedPoint R) = IsLocalRing.closedPoint (MvPowerSeries Z R) := by
  have hloc : IsLocalHom (MvPowerSeries.constantCoeff (σ := Z) (R := R)) :=
    ⟨fun f hf ↦ (MvPowerSeries.isUnit_iff_constantCoeff).2 hf⟩
  apply PrimeSpectrum.ext
  change Ideal.comap (MvPowerSeries.constantCoeff (σ := Z) (R := R))
    (IsLocalRing.maximalIdeal R) = IsLocalRing.maximalIdeal _
  exact ((IsLocalRing.local_hom_tfae (MvPowerSeries.constantCoeff (σ := Z) (R := R))).out 1 5).mp hloc

private abbrev renameFin2 (R Z : Type) [CommRing R] [Fintype Z] (b : Fin 2) :
    MvPowerSeries Z R →+* MvPowerSeries (Fin 2 × Z) R :=
  (MvPowerSeries.rename (R := R) (fun z : Z ↦ (b, z))).toRingHom

private lemma renameFin2_C (R Z : Type) [CommRing R] [Fintype Z] (b : Fin 2) :
    (renameFin2 R Z b).comp (MvPowerSeries.C (σ := Z)) = MvPowerSeries.C (σ := Fin 2 × Z) := by
  refine RingHom.ext fun c ↦ ?_
  simp [renameFin2]

private noncomputable def squareComplexPoint
    (M₁ : MatchedFormalPoint (atGeneric U.expMap) t p Y) :
    Spec ⟨MvPowerSeries (Fin 2 × X) ℂ⟩ ⟶ (A ⊗ A).left :=
  pullback.lift
    (specMap (renameFin2 ℂ X 0) ≫ M₁.complexPoint)
    (specMap (renameFin2 ℂ X 1) ≫ M₁.complexPoint) (by
      rw [Category.assoc, Category.assoc, complexPoint_comp_hom M₁, ← Spec.map_comp, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, ← RingHom.comp_assoc, ← RingHom.comp_assoc,
        renameFin2_C ℂ X 0, renameFin2_C ℂ X 1])

private noncomputable def squareIntegralPoint
    (M₁ : MatchedFormalPoint (atGeneric U.expMap) t p Y)
    (baseHom : O →+* valRingCp p)
    (h_base_int : M₁.integralPoint ≫ A.hom =
      specMap ((MvPowerSeries.C (σ := Y)).comp baseHom)) :
    Spec ⟨MvPowerSeries (Fin 2 × Y) (valRingCp p)⟩ ⟶ (A ⊗ A).left :=
  pullback.lift
    (specMap (renameFin2 (valRingCp p) Y 0) ≫ M₁.integralPoint)
    (specMap (renameFin2 (valRingCp p) Y 1) ≫ M₁.integralPoint) (by
      rw [Category.assoc, Category.assoc, h_base_int, ← Spec.map_comp, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, ← RingHom.comp_assoc, ← RingHom.comp_assoc,
        renameFin2_C (valRingCp p) Y 0, renameFin2_C (valRingCp p) Y 1])

private noncomputable def segreBundle (N : LineBundle A.left ι) :
    LineBundle (A ⊗ A).left (Fin 2 → ι) :=
  LineBundle.pi fun l : Fin 2 ↦ N.pull (![fst A A, snd A A] l).left

private lemma squareComplexPoint_origin
    (M₁ : MatchedFormalPoint (atGeneric U.expMap) t p Y)
    (hemb : N.IsProjEmbedding A.hom) (hc : CenteredAtIdentity M₁.complexPoint) :
    specMap (MvPowerSeries.constantCoeff (σ := Fin 2 × X)) ≫ squareComplexPoint M₁ =
      atGeneric (U.square hemb).expMap 0 := by
  have hrX_cc (b : Fin 2) :
      (MvPowerSeries.constantCoeff (σ := Fin 2 × X)).comp (renameFin2 ℂ X b) =
        MvPowerSeries.constantCoeff (σ := X) := by
    refine RingHom.ext fun f ↦ ?_
    simp [renameFin2, MvPowerSeries.constantCoeff_rename]
  have h_at_fst : atGeneric (U.square hemb).expMap 0 ≫ (fst A A).left = atGeneric U.expMap 0 := by
    change (toUnit (Over.mk ValuativeArc.genericPt) ≫ ((U.square hemb).expMap 0 ≫ fst A A)).left = _
    rw [U.square_expMap_fst hemb 0]
    rfl
  have h_at_snd : atGeneric (U.square hemb).expMap 0 ≫ (snd A A).left = atGeneric U.expMap 0 := by
    change (toUnit (Over.mk ValuativeArc.genericPt) ≫ ((U.square hemb).expMap 0 ≫ snd A A)).left = _
    rw [U.square_expMap_snd hemb 0]
    rfl
  apply pullback.hom_ext
  · rw [Category.assoc, squareComplexPoint, pullback.lift_fst, ← Category.assoc, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, hrX_cc 0, specMap_constantCoeff_comp_complexPoint M₁ hc]
    exact h_at_fst.symm
  · rw [Category.assoc, squareComplexPoint, pullback.lift_snd, ← Category.assoc, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, hrX_cc 1, specMap_constantCoeff_comp_complexPoint M₁ hc]
    exact h_at_snd.symm

private lemma alongLine_renameFin2 (v : Fin 2 × X → ℂ) (b : Fin 2) (F : MvPowerSeries X ℂ) :
    alongLine v (renameFin2 ℂ X b F) = alongLine (fun x ↦ v (b, x)) F := by
  have hv : HasSubst (fun ij : Fin 2 × X ↦ linearSeries (fun _ : Unit ↦ v ij)) :=
    hasSubst_of_constantCoeff_zero fun _ ↦ by simp [linearSeries]
  rw [alongLine_eq_subst, alongLine_eq_subst]
  change (MvPowerSeries.rename (fun x : X ↦ (b, x)) F).subst _ = _
  rw [rename_eq_subst, subst_comp_subst_apply (HasSubst.X_comp _) hv]
  congr 1
  funext x
  rw [Function.comp_apply, subst_X hv]

private lemma square_reads_segre_section
    (M₁ : MatchedFormalPoint (atGeneric U.expMap) t p Y)
    (hemb : N.IsProjEmbedding A.hom) (hc : CenteredAtIdentity M₁.complexPoint)
    (i : ι) (hi0 : LandsIn (atGeneric U.expMap 0) (N.opens i))
    (v : Fin 2 × X → ℂ)
    (s : Γ((A ⊗ A).left, (segreBundle N).opens (fun _ : Fin 2 ↦ i))) :
    alongLine v (PointFn.ofSection s _ (squareComplexPoint M₁)) =
      taylorAtZero (fun z : ℂ ↦ PointFn.ofSection s ⟨ℂ⟩
        (atGeneric (U.square hemb).expMap (z • ((fun j ↦ t j.2) * v)))) ∧
    AnalyticAt ℂ (fun z : ℂ ↦ PointFn.ofSection s ⟨ℂ⟩
      (atGeneric (U.square hemb).expMap (z • ((fun j ↦ t j.2) * v)))) 0 := by
  let i_sq : Fin 2 → ι := fun _ ↦ i
  have hcx_fst : squareComplexPoint M₁ ≫ (fst A A).left =
      specMap (renameFin2 ℂ X 0) ≫ M₁.complexPoint :=
    pullback.lift_fst _ _ _
  have hcx_snd : squareComplexPoint M₁ ≫ (snd A A).left =
      specMap (renameFin2 ℂ X 1) ≫ M₁.complexPoint :=
    pullback.lift_snd _ _ _
  have h_at_fst (z : Fin 2 × X → ℂ) :
      atGeneric (U.square hemb).expMap z ≫ (fst A A).left = atGeneric U.expMap (fun x ↦ z (0, x)) := by
    change (toUnit (Over.mk ValuativeArc.genericPt) ≫ ((U.square hemb).expMap z ≫ fst A A)).left = _
    rw [U.square_expMap_fst hemb z]
    rfl
  have h_at_snd (z : Fin 2 × X → ℂ) :
      atGeneric (U.square hemb).expMap z ≫ (snd A A).left = atGeneric U.expMap (fun x ↦ z (1, x)) := by
    change (toUnit (Over.mk ValuativeArc.genericPt) ≫ ((U.square hemb).expMap z ≫ snd A A)).left = _
    rw [U.square_expMap_snd hemb z]
    rfl
  have hN_sq : (segreBundle N).IsProjEmbedding (A ⊗ A).hom :=
    LineBundle.isProjEmbedding_pi ![fst A A, snd A A]
      (Fin.forall_fin_two.mpr ⟨hemb, hemb⟩)
      (fun h_eq ↦ CartesianMonoidalCategory.hom_ext _ _ (h_eq 0) (h_eq 1))
  obtain ⟨_, φ, hφ_surj, -, hφ_eval⟩ := hN_sq.exists_affine_chart i_sq
  have h0_P : LandsIn (atGeneric (U.square hemb).expMap 0) ((segreBundle N).opens i_sq) := by
    rw [segreBundle, LineBundle.pi_opens, landsIn_iInf]
    exact Fin.forall_fin_two.mpr
      ⟨landsIn_preimage.2 (by dsimp only [i_sq]; rw [Matrix.cons_val_zero, h_at_fst 0]; exact hi0),
       landsIn_preimage.2 (by dsimp only [i_sq]; rw [Matrix.cons_val_one, Matrix.cons_val_zero, h_at_snd 0]; exact hi0)⟩
  have hcp_P : LandsIn (squareComplexPoint M₁) ((segreBundle N).opens i_sq) := by
    refine ((IsLocalRing.closedPoint_mem_iff (squareComplexPoint M₁ ⁻¹ᵁ (segreBundle N).opens i_sq)).1 ?_).ge
    change squareComplexPoint M₁ (IsLocalRing.closedPoint _) ∈ (segreBundle N).opens i_sq
    rw [← specMap_constantCoeff_closedPoint (Z := Fin 2 × X) (R := ℂ)]
    change (specMap (MvPowerSeries.constantCoeff (σ := Fin 2 × X)) ≫ squareComplexPoint M₁)
      (IsLocalRing.closedPoint ℂ) ∈ (segreBundle N).opens i_sq
    rw [squareComplexPoint_origin M₁ hemb hc]
    exact h0_P (show IsLocalRing.closedPoint ℂ ∈ (⊤ : (Spec ⟨ℂ⟩).Opens) from trivial)
  have hM1_in : LandsIn M₁.complexPoint (N.opens i) := by
    have hfst_in : LandsIn (specMap (renameFin2 ℂ X 0) ≫ M₁.complexPoint) (N.opens i) := by
      rw [← hcx_fst]
      exact landsIn_preimage.1 ((landsIn_iInf (squareComplexPoint M₁)).1 hcp_P 0)
    refine ((IsLocalRing.closedPoint_mem_iff (M₁.complexPoint ⁻¹ᵁ N.opens i)).1 ?_).ge
    change M₁.complexPoint (IsLocalRing.closedPoint _) ∈ N.opens i
    rw [← specMap_rename_closedPoint (R := ℂ) (fun x : X ↦ ((0 : Fin 2), x))]
    exact hfst_in (show IsLocalRing.closedPoint _ ∈ (⊤ : (Spec _).Opens) from trivial)
  obtain ⟨Q, rfl⟩ := hφ_surj s
  have h_eval_cx : PointFn.ofSection (φ Q) _ (squareComplexPoint M₁) =
      MvPolynomial.eval₂Hom ((MvPowerSeries.C (σ := Fin 2 × X)).comp
        (Spec.preimage (ValuativeArc.genericPt (O := O))).hom)
        (fun j : Fin 2 → ι ↦
          renameFin2 ℂ X 0 (N.transition i (j 0) _ M₁.complexPoint) *
            renameFin2 ℂ X 1 (N.transition i (j 1) _ M₁.complexPoint)) Q := by
    rw [hφ_eval hcp_P Q]
    have h_base : (Spec.preimage (squareComplexPoint M₁ ≫ (A ⊗ A).hom)).hom =
        (MvPowerSeries.C (σ := Fin 2 × X)).comp
          (Spec.preimage (ValuativeArc.genericPt (O := O))).hom := by
      have hcomp : squareComplexPoint M₁ ≫ (A ⊗ A).hom =
          specMap ((MvPowerSeries.C (σ := Fin 2 × X)).comp
            (Spec.preimage (ValuativeArc.genericPt (O := O))).hom) := by
        have h1 : (A ⊗ A).hom = (fst A A).left ≫ A.hom := rfl
        rw [h1, ← Category.assoc, hcx_fst, Category.assoc, complexPoint_comp_hom M₁,
          ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← RingHom.comp_assoc, renameFin2_C ℂ X 0]
      rw [hcomp]
      exact congrArg ConcreteCategory.hom (Spec.preimage_map _)
    rw [h_base]
    refine congrArg (fun g ↦ MvPolynomial.eval₂Hom _ g Q) (funext fun j ↦ ?_)
    have h_tr : (segreBundle N).transition i_sq j _ (squareComplexPoint M₁) =
        N.transition i (j 0) _ (squareComplexPoint M₁ ≫ (fst A A).left) *
          N.transition i (j 1) _ (squareComplexPoint M₁ ≫ (snd A A).left) := by
      rw [segreBundle, LineBundle.pi_transition]
      simp only [Finset.prod_apply, Fin.prod_univ_two, LineBundle.pull_transition, i_sq,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rfl
    rw [h_tr, hcx_fst, hcx_snd,
      hemb.isLinearSystem.isRegularOn_transition i (j 0) (CommRingCat.ofHom (renameFin2 ℂ X 0))
        M₁.complexPoint hM1_in,
      hemb.isLinearSystem.isRegularOn_transition i (j 1) (CommRingCat.ofHom (renameFin2 ℂ X 1))
        M₁.complexPoint hM1_in]
    rfl
  have h_eval_at (z : ℂ) :
      LandsIn (atGeneric (U.square hemb).expMap (z • ((fun j ↦ t j.2) * v))) ((segreBundle N).opens i_sq) →
      PointFn.ofSection (φ Q) ⟨ℂ⟩ (atGeneric (U.square hemb).expMap (z • ((fun j ↦ t j.2) * v))) =
      MvPolynomial.eval₂Hom (Spec.preimage (ValuativeArc.genericPt (O := O))).hom
        (fun j : Fin 2 → ι ↦
          N.transition i (j 0) ⟨ℂ⟩ (atGeneric U.expMap (z • (t * fun x ↦ v (0, x)))) *
            N.transition i (j 1) ⟨ℂ⟩ (atGeneric U.expMap (z • (t * fun x ↦ v (1, x))))) Q := by
    intro hz_in
    rw [hφ_eval hz_in Q]
    have h_base : (Spec.preimage (atGeneric (U.square hemb).expMap (z • ((fun j ↦ t j.2) * v)) ≫
        (A ⊗ A).hom)).hom = (Spec.preimage (ValuativeArc.genericPt (O := O))).hom := by
      have hw : atGeneric (U.square hemb).expMap (z • ((fun j ↦ t j.2) * v)) ≫ (A ⊗ A).hom =
          ValuativeArc.genericPt (O := O) :=
        Over.w (toUnit (Over.mk ValuativeArc.genericPt) ≫ (U.square hemb).expMap _)
      rw [hw]
    rw [h_base]
    refine congrArg (fun g ↦ MvPolynomial.eval₂Hom _ g Q) (funext fun j ↦ ?_)
    have h_tr : (segreBundle N).transition i_sq j ⟨ℂ⟩
        (atGeneric (U.square hemb).expMap (z • ((fun j ↦ t j.2) * v))) =
        N.transition i (j 0) ⟨ℂ⟩ (atGeneric (U.square hemb).expMap (z • ((fun j ↦ t j.2) * v)) ≫ (fst A A).left) *
          N.transition i (j 1) ⟨ℂ⟩ (atGeneric (U.square hemb).expMap (z • ((fun j ↦ t j.2) * v)) ≫ (snd A A).left) := by
      rw [segreBundle, LineBundle.pi_transition]
      simp only [Finset.prod_apply, Fin.prod_univ_two, LineBundle.pull_transition, i_sq,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rfl
    rw [h_tr, h_at_fst, h_at_snd]
    rfl
  have h_path : AnalyticAt ℂ (fun z : ℂ ↦ z • ((fun j ↦ t j.2) * v)) 0 :=
    (show Differentiable ℂ (fun z : ℂ ↦ z • ((fun j ↦ t j.2) * v)) by fun_prop).analyticAt 0
  have h_near : ∀ᶠ z : ℂ in 𝓝 0,
      LandsIn (atGeneric (U.square hemb).expMap (z • ((fun j ↦ t j.2) * v))) ((segreBundle N).opens i_sq) := by
    have h_ev := ((U.square hemb).holomorphicAt 0 (PointFn.isRegularOn_ofSection (φ Q)) h0_P).1
    exact h_path.continuousAt.eventually (by simpa using h_ev)
  have h_an_s : AnalyticAt ℂ (fun z : ℂ ↦ PointFn.ofSection (φ Q) ⟨ℂ⟩
      (atGeneric (U.square hemb).expMap (z • ((fun j ↦ t j.2) * v)))) 0 :=
    ((U.square hemb).holomorphicAt 0 (PointFn.isRegularOn_ofSection (φ Q)) h0_P).2.comp_of_eq
      h_path (by simp)
  refine ⟨?_, h_an_s⟩
  have h_germ : (fun z : ℂ ↦ PointFn.ofSection (φ Q) ⟨ℂ⟩
        (atGeneric (U.square hemb).expMap (z • ((fun j ↦ t j.2) * v)))) =ᶠ[𝓝 0]
      fun z : ℂ ↦ MvPolynomial.eval₂Hom (Spec.preimage (ValuativeArc.genericPt (O := O))).hom
        (fun j : Fin 2 → ι ↦
          N.transition i (j 0) ⟨ℂ⟩ (atGeneric U.expMap (z • (t * fun x ↦ v (0, x)))) *
            N.transition i (j 1) ⟨ℂ⟩ (atGeneric U.expMap (z • (t * fun x ↦ v (1, x))))) Q :=
    h_near.mono fun z hz ↦ h_eval_at z hz
  rw [h_eval_cx, taylorAtZero_eq_of_germ h_germ]
  have h_tr_an (b : Fin 2) (k_i : ι) :
      AnalyticAt ℂ (fun z : ℂ ↦
        N.transition i k_i ⟨ℂ⟩ (atGeneric U.expMap (z • (t * fun x ↦ v (b, x))))) 0 := by
    have hp_b : AnalyticAt ℂ (fun z : ℂ ↦ z • (t * fun x ↦ v (b, x))) 0 :=
      (show Differentiable ℂ (fun z : ℂ ↦ z • (t * fun x ↦ v (b, x))) by fun_prop).analyticAt 0
    exact ((U.holomorphicAt 0 (hemb.isLinearSystem.isRegularOn_transition i k_i) hi0).2).comp_of_eq
      hp_b (by simp)
  have h_poly : ∀ P : MvPolynomial (Fin 2 → ι) O,
      alongLine v (MvPolynomial.eval₂Hom ((MvPowerSeries.C (σ := Fin 2 × X)).comp
        (Spec.preimage (ValuativeArc.genericPt (O := O))).hom)
        (fun j : Fin 2 → ι ↦
          renameFin2 ℂ X 0 (N.transition i (j 0) _ M₁.complexPoint) *
            renameFin2 ℂ X 1 (N.transition i (j 1) _ M₁.complexPoint)) P) =
      taylorAtZero (fun z : ℂ ↦ MvPolynomial.eval₂Hom (Spec.preimage (ValuativeArc.genericPt (O := O))).hom
        (fun j : Fin 2 → ι ↦
          N.transition i (j 0) ⟨ℂ⟩ (atGeneric U.expMap (z • (t * fun x ↦ v (0, x)))) *
            N.transition i (j 1) ⟨ℂ⟩ (atGeneric U.expMap (z • (t * fun x ↦ v (1, x))))) P) ∧
      AnalyticAt ℂ (fun z : ℂ ↦ MvPolynomial.eval₂Hom (Spec.preimage (ValuativeArc.genericPt (O := O))).hom
        (fun j : Fin 2 → ι ↦
          N.transition i (j 0) ⟨ℂ⟩ (atGeneric U.expMap (z • (t * fun x ↦ v (0, x)))) *
            N.transition i (j 1) ⟨ℂ⟩ (atGeneric U.expMap (z • (t * fun x ↦ v (1, x))))) P) 0 := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a =>
      simp only [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, alongLine_C, taylorAtZero_const]
      exact ⟨trivial, analyticAt_const⟩
    | add P₁ P₂ h₁ h₂ =>
      simp only [map_add]
      rw [taylorAtZero_add h₁.2 h₂.2, h₁.1, h₂.1]
      exact ⟨rfl, h₁.2.add h₂.2⟩
    | mul_X P₁ j h₁ =>
      simp only [map_mul, MvPolynomial.eval₂Hom_X']
      have h_j0 : alongLine v (renameFin2 ℂ X 0 (N.transition i (j 0) _ M₁.complexPoint)) =
          taylorAtZero (fun z : ℂ ↦ N.transition i (j 0) ⟨ℂ⟩
            (atGeneric U.expMap (z • (t * fun x ↦ v (0, x))))) := by
        rw [alongLine_renameFin2, M₁.reads (N.transition i (j 0))
          (hemb.isLinearSystem.isRegularOn_transition i (j 0)) hi0 hM1_in (fun x ↦ v (0, x))]
      have h_j1 : alongLine v (renameFin2 ℂ X 1 (N.transition i (j 1) _ M₁.complexPoint)) =
          taylorAtZero (fun z : ℂ ↦ N.transition i (j 1) ⟨ℂ⟩
            (atGeneric U.expMap (z • (t * fun x ↦ v (1, x))))) := by
        rw [alongLine_renameFin2, M₁.reads (N.transition i (j 1))
          (hemb.isLinearSystem.isRegularOn_transition i (j 1)) hi0 hM1_in (fun x ↦ v (1, x))]
      have h_an_j : AnalyticAt ℂ (fun z : ℂ ↦
          N.transition i (j 0) ⟨ℂ⟩ (atGeneric U.expMap (z • (t * fun x ↦ v (0, x)))) *
            N.transition i (j 1) ⟨ℂ⟩ (atGeneric U.expMap (z • (t * fun x ↦ v (1, x))))) 0 :=
        (h_tr_an 0 (j 0)).mul (h_tr_an 1 (j 1))
      rw [taylorAtZero_mul h₁.2 h_an_j, taylorAtZero_mul (h_tr_an 0 (j 0)) (h_tr_an 1 (j 1)),
        h₁.1, h_j0, h_j1]
      exact ⟨rfl, h₁.2.mul h_an_j⟩
  exact (h_poly Q).1

private lemma square_reads
    (M₁ : MatchedFormalPoint (atGeneric U.expMap) t p Y)
    (hemb : N.IsProjEmbedding A.hom) (hc : CenteredAtIdentity M₁.complexPoint) :
    ReadsMarkedGerms (atGeneric (U.square hemb).expMap) (fun j ↦ t j.2) (squareComplexPoint M₁) := by
  intro U_op g hg h0 _ v
  let cxPt := squareComplexPoint M₁
  have h_at_fst : atGeneric (U.square hemb).expMap 0 ≫ (fst A A).left = atGeneric U.expMap 0 := by
    change (toUnit (Over.mk ValuativeArc.genericPt) ≫ ((U.square hemb).expMap 0 ≫ fst A A)).left = _
    rw [U.square_expMap_fst hemb 0]
    rfl
  have h_at_snd : atGeneric (U.square hemb).expMap 0 ≫ (snd A A).left = atGeneric U.expMap 0 := by
    change (toUnit (Over.mk ValuativeArc.genericPt) ≫ ((U.square hemb).expMap 0 ≫ snd A A)).left = _
    rw [U.square_expMap_snd hemb 0]
    rfl
  obtain ⟨i, hi0⟩ := N.exists_landsIn (atGeneric U.expMap 0)
  have hN_sq : (segreBundle N).IsProjEmbedding (A ⊗ A).hom :=
    LineBundle.isProjEmbedding_pi ![fst A A, snd A A]
      (Fin.forall_fin_two.mpr ⟨hemb, hemb⟩)
      (fun h_eq ↦ CartesianMonoidalCategory.hom_ext _ _ (h_eq 0) (h_eq 1))
  let i_sq : Fin 2 → ι := fun _ ↦ i
  obtain ⟨hP, -, -, -, -⟩ := hN_sq.exists_affine_chart i_sq
  have h0_P : LandsIn (atGeneric (U.square hemb).expMap 0) ((segreBundle N).opens i_sq) := by
    rw [segreBundle, LineBundle.pi_opens, landsIn_iInf]
    exact Fin.forall_fin_two.mpr
      ⟨landsIn_preimage.2 (by dsimp only [i_sq]; rw [Matrix.cons_val_zero, h_at_fst]; exact hi0),
       landsIn_preimage.2 (by dsimp only [i_sq]; rw [Matrix.cons_val_one, Matrix.cons_val_zero, h_at_snd]; exact hi0)⟩
  obtain ⟨H, basic_le, mem_basic⟩ :=
    hP.exists_basicOpen_le ⟨_, landsIn_iff_mem.mp h0⟩ (landsIn_iff_mem.mp h0_P)
  obtain ⟨a, ha⟩ := (hg.mono basic_le).exists_ofSection
  obtain ⟨n, G, hG⟩ := exists_eq_pow_mul_of_isAffineOpen _ _ hP _ a
  have h0_basic : LandsIn (atGeneric (U.square hemb).expMap 0) ((A ⊗ A).left.basicOpen H) :=
    landsIn_iff_mem.mpr mem_basic
  have hcp_basic : LandsIn (squareComplexPoint M₁) ((A ⊗ A).left.basicOpen H) := by
    refine ((IsLocalRing.closedPoint_mem_iff (squareComplexPoint M₁ ⁻¹ᵁ (A ⊗ A).left.basicOpen H)).1 ?_).ge
    change squareComplexPoint M₁ (IsLocalRing.closedPoint _) ∈ (A ⊗ A).left.basicOpen H
    rw [← specMap_constantCoeff_closedPoint (Z := Fin 2 × X) (R := ℂ)]
    change (specMap (MvPowerSeries.constantCoeff (σ := Fin 2 × X)) ≫ squareComplexPoint M₁)
      (IsLocalRing.closedPoint ℂ) ∈ (A ⊗ A).left.basicOpen H
    rw [squareComplexPoint_origin M₁ hemb hc]
    exact mem_basic
  have h_eval_rel {B : CommRingCat} (pt : Spec B ⟶ (A ⊗ A).left)
      (hpt : LandsIn pt ((A ⊗ A).left.basicOpen H)) :
      PointFn.ofSection G B pt = PointFn.ofSection H B pt ^ n * g B pt := by
    have h_ev := congrArg (evalSection pt hpt) hG
    rw [map_mul, map_pow] at h_ev
    have h1 : evalSection pt hpt ((A ⊗ A).left.presheaf.map (homOfLE ((A ⊗ A).left.basicOpen_le H)).op G) =
        PointFn.ofSection G B pt := by
      rw [← ofSection_eq hpt, ofSection_map _ _ hpt]
    have h2 : evalSection pt hpt ((A ⊗ A).left.presheaf.map (homOfLE ((A ⊗ A).left.basicOpen_le H)).op H) =
        PointFn.ofSection H B pt := by
      rw [← ofSection_eq hpt, ofSection_map _ _ hpt]
    have h3 : evalSection pt hpt a = g B pt := by
      rw [← ofSection_eq hpt, ha B pt hpt]
    change evalSection pt hpt ((A ⊗ A).left.presheaf.map (homOfLE ((A ⊗ A).left.basicOpen_le H)).op G) =
      evalSection pt hpt ((A ⊗ A).left.presheaf.map (homOfLE ((A ⊗ A).left.basicOpen_le H)).op H) ^ n *
        evalSection pt hpt a at h_ev
    rw [h1, h2, h3] at h_ev
    exact h_ev
  have h_eq_cx : PointFn.ofSection G _ (squareComplexPoint M₁) =
      PointFn.ofSection H _ (squareComplexPoint M₁) ^ n * g _ (squareComplexPoint M₁) :=
    h_eval_rel (squareComplexPoint M₁) hcp_basic
  have h_path : AnalyticAt ℂ (fun z : ℂ ↦ z • ((fun j ↦ t j.2) * v)) 0 :=
    (show Differentiable ℂ (fun z : ℂ ↦ z • ((fun j ↦ t j.2) * v)) by fun_prop).analyticAt 0
  have h_near_basic : ∀ᶠ z : ℂ in 𝓝 0,
      LandsIn (atGeneric (U.square hemb).expMap (z • ((fun j ↦ t j.2) * v)))
        ((A ⊗ A).left.basicOpen H) := by
    have h_ev := ((U.square hemb).holomorphicAt 0 (hg.mono basic_le) h0_basic).1
    exact h_path.continuousAt.eventually (by simpa using h_ev)
  have h_germ_eq : (fun z : ℂ ↦ PointFn.ofSection G ⟨ℂ⟩
        (atGeneric (U.square hemb).expMap (z • ((fun j ↦ t j.2) * v)))) =ᶠ[𝓝 0]
      fun z : ℂ ↦ PointFn.ofSection H ⟨ℂ⟩
        (atGeneric (U.square hemb).expMap (z • ((fun j ↦ t j.2) * v))) ^ n *
        g ⟨ℂ⟩ (atGeneric (U.square hemb).expMap (z • ((fun j ↦ t j.2) * v))) :=
    h_near_basic.mono fun z hz ↦ h_eval_rel _ hz
  have h_an_g : AnalyticAt ℂ (fun z : ℂ ↦ g ⟨ℂ⟩
      (atGeneric (U.square hemb).expMap (z • ((fun j ↦ t j.2) * v)))) 0 :=
    ((U.square hemb).holomorphicAt 0 hg h0).2.comp_of_eq h_path (by simp)
  have h_G := square_reads_segre_section M₁ hemb hc i hi0 v G
  have h_H := square_reads_segre_section M₁ hemb hc i hi0 v H
  have h_H_ne0 : alongLine v (PointFn.ofSection H _ (squareComplexPoint M₁)) ≠ 0 := by
    intro h0_H
    have h_cc : PowerSeries.constantCoeff (alongLine v (PointFn.ofSection H _ (squareComplexPoint M₁))) = 0 := by
      rw [h0_H, map_zero]
    rw [h_H.1, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_taylorAtZero] at h_cc
    simp only [Nat.factorial_zero, Nat.cast_one, div_one, iteratedDeriv_zero, zero_smul] at h_cc
    have h_unit : IsUnit (PointFn.ofSection H ⟨ℂ⟩ (atGeneric (U.square hemb).expMap 0)) :=
      (landsIn_basicOpen h0_P H).1 h0_basic
    exact h_unit.ne_zero h_cc
  let fH : ℂ → ℂ := fun z ↦ PointFn.ofSection H ⟨ℂ⟩
    (atGeneric (U.square hemb).expMap (z • ((fun j ↦ t j.2) * v)))
  let fG : ℂ → ℂ := fun z ↦ PointFn.ofSection G ⟨ℂ⟩
    (atGeneric (U.square hemb).expMap (z • ((fun j ↦ t j.2) * v)))
  let fg : ℂ → ℂ := fun z ↦ g ⟨ℂ⟩
    (atGeneric (U.square hemb).expMap (z • ((fun j ↦ t j.2) * v)))
  have hH_an : AnalyticAt ℂ fH 0 := h_H.2
  have h_pow_all : ∀ m : ℕ, taylorAtZero (fun z ↦ fH z ^ m) = taylorAtZero fH ^ m := by
    intro m
    induction m with
    | zero =>
      simp only [pow_zero]
      exact taylorAtZero_const 1
    | succ k ih =>
      have h_step : (fun z ↦ fH z ^ (k + 1)) = fun z ↦ (fH ^ k) z * fH z := by
        funext z; exact pow_succ (fH z) k
      have h_mul := taylorAtZero_mul (hH_an.pow k) hH_an
      have h_eq_pow : (fH ^ k) = fun z ↦ fH z ^ k := rfl
      rw [h_step, h_mul, h_eq_pow, ih, pow_succ]
  have h_pow_taylor : taylorAtZero (fun z ↦ fH z ^ n) =
      alongLine v (PointFn.ofSection H _ (squareComplexPoint M₁)) ^ n := by
    rw [h_pow_all n, ← h_H.1]
  have h_mul_eq :
      alongLine v (PointFn.ofSection H _ (squareComplexPoint M₁)) ^ n *
          alongLine v (g _ (squareComplexPoint M₁)) =
        alongLine v (PointFn.ofSection H _ (squareComplexPoint M₁)) ^ n *
          taylorAtZero fg := by
    calc alongLine v (PointFn.ofSection H _ (squareComplexPoint M₁)) ^ n *
            alongLine v (g _ (squareComplexPoint M₁))
        = alongLine v (PointFn.ofSection G _ (squareComplexPoint M₁)) := by
            rw [h_eq_cx, map_mul, map_pow]
      _ = taylorAtZero fG := h_G.1
      _ = taylorAtZero (fun z ↦ fH z ^ n * fg z) := taylorAtZero_eq_of_germ h_germ_eq
      _ = taylorAtZero (fun z ↦ fH z ^ n) * taylorAtZero fg :=
          taylorAtZero_mul (h_H.2.pow n) h_an_g
      _ = alongLine v (PointFn.ofSection H _ (squareComplexPoint M₁)) ^ n *
            taylorAtZero fg := by
          rw [h_pow_taylor]
  exact mul_left_cancel₀ (pow_ne_zero n h_H_ne0) h_mul_eq

private lemma square_addition (M₁ : MatchedFormalPoint (atGeneric U.expMap) t p Y)
    (by_ : Fin 2 × Y) :
    pull (fun (_ : Fin 2) (_ : Fin 2 × X) ↦ (1 : ℂ_[p]))
        (renameFin2 ℂ_[p] X by_.1 (M₁.param by_.2)) =
      (seriesToCp (MvPowerSeries.rename (fun ty : Fin 2 × Y ↦ (ty.1, (by_.1, ty.2)))
        (M₁.law by_.2))).subst (block fun v : Fin 2 × Y ↦ renameFin2 ℂ_[p] X v.1 (M₁.param v.2)) := by
  rcases by_ with ⟨b, y⟩
  let paramSq : Fin 2 × Y → MvPowerSeries (Fin 2 × X) ℂ_[p] :=
    fun v ↦ renameFin2 ℂ_[p] X v.1 (M₁.param v.2)
  have hcentSq (v : Fin 2 × Y) : constantCoeff (paramSq v) = 0 := by
    simp [paramSq, renameFin2, MvPowerSeries.constantCoeff_rename, M₁.centered]
  have h_lhs : pull (fun (_ : Fin 2) (_ : Fin 2 × X) ↦ (1 : ℂ_[p])) (paramSq (b, y)) =
      MvPowerSeries.rename (fun tx : Fin 2 × X ↦ (tx.1, (b, tx.2)))
        (pull (fun (_ : Fin 2) (_ : X) ↦ (1 : ℂ_[p])) (M₁.param y)) := by
    have ha1 : HasSubst (fun x : X ↦ ∑ t : Fin 2, (1 : ℂ_[p]) •
        (MvPowerSeries.X (t, x) : MvPowerSeries (Fin 2 × X) ℂ_[p])) :=
      hasSubst_of_constantCoeff_zero (by simp)
    have ha2 : HasSubst (fun bx : Fin 2 × X ↦ ∑ t : Fin 2, (1 : ℂ_[p]) •
        (MvPowerSeries.X (t, bx) : MvPowerSeries (Fin 2 × Fin 2 × X) ℂ_[p])) :=
      hasSubst_of_constantCoeff_zero (by simp)
    simp only [paramSq, renameFin2, pull, substAlgHom_apply, rename_eq_subst, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
    rw [subst_comp_subst_apply (HasSubst.X_comp _) ha2,
      subst_comp_subst_apply ha1 (HasSubst.X_comp _)]
    congr 1
    funext x
    rw [Function.comp_apply, subst_X ha2, ← coe_substAlgHom (HasSubst.X_comp _), map_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [coe_substAlgHom, subst_smul (HasSubst.X_comp _), subst_X (HasSubst.X_comp _)]
    rfl
  have h_rhs : (seriesToCp (MvPowerSeries.rename (fun ty : Fin 2 × Y ↦ (ty.1, (b, ty.2)))
        (M₁.law y))).subst (block paramSq) =
      MvPowerSeries.rename (fun tx : Fin 2 × X ↦ (tx.1, (b, tx.2)))
        ((seriesToCp (M₁.law y)).subst (block M₁.param)) := by
    have hb1 : HasSubst (block M₁.param) :=
      hasSubst_of_constantCoeff_zero fun v ↦ by simp [block, origin_pull, M₁.centered]
    have hb2 : HasSubst (block paramSq) :=
      hasSubst_of_constantCoeff_zero fun v ↦ by simp [block, origin_pull, hcentSq]
    have h_ser : seriesToCp (MvPowerSeries.rename (fun ty : Fin 2 × Y ↦ (ty.1, (b, ty.2))) (M₁.law y)) =
        MvPowerSeries.rename (fun ty : Fin 2 × Y ↦ (ty.1, (b, ty.2))) (seriesToCp (M₁.law y)) := by
      simp only [seriesToCp, MvPowerSeries.rename_map]
    rw [h_ser, rename_eq_subst, rename_eq_subst,
      subst_comp_subst_apply (HasSubst.X_comp _) hb2,
      subst_comp_subst_apply hb1 (HasSubst.X_comp _)]
    congr 1
    funext ⟨t_i, y'⟩
    rw [Function.comp_apply, subst_X hb2]
    simp only [block, paramSq, renameFin2, pull, substAlgHom_apply, rename_eq_subst,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    have hc1 : HasSubst (fun x : X ↦ ∑ t : Fin 2, (if t = t_i then (1 : ℂ_[p]) else 0) •
        (MvPowerSeries.X (t, x) : MvPowerSeries (Fin 2 × X) ℂ_[p])) :=
      hasSubst_of_constantCoeff_zero (by simp)
    have hc2 : HasSubst (fun bx : Fin 2 × X ↦ ∑ t : Fin 2, (if t = t_i then (1 : ℂ_[p]) else 0) •
        (MvPowerSeries.X (t, bx) : MvPowerSeries (Fin 2 × Fin 2 × X) ℂ_[p])) :=
      hasSubst_of_constantCoeff_zero (by simp)
    rw [subst_comp_subst_apply (HasSubst.X_comp _) hc2,
      subst_comp_subst_apply hc1 (HasSubst.X_comp _)]
    congr 1
    funext x
    rw [Function.comp_apply, subst_X hc2, ← coe_substAlgHom (HasSubst.X_comp _), map_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [coe_substAlgHom, subst_smul (HasSubst.X_comp _), subst_X (HasSubst.X_comp _)]
    rfl
  rw [h_lhs, h_rhs, M₁.addition y]

private lemma square_tangent (M₁ : MatchedFormalPoint (atGeneric U.expMap) t p Y)
    (bi : Fin 2 × X) (by_ : Fin 2 × Y) :
    ‖constantCoeff (pderiv bi (renameFin2 ℂ_[p] X by_.1 (M₁.param by_.2)))‖ ≤ 1 := by
  rcases bi with ⟨b₁, i⟩
  rcases by_ with ⟨b₂, y⟩
  have h_pd : pderiv (b₁, i) (renameFin2 ℂ_[p] X b₂ (M₁.param y)) =
      if b₁ = b₂ then renameFin2 ℂ_[p] X b₂ (pderiv i (M₁.param y)) else 0 := by
    have h_var (x : X) : pderiv (b₁, i)
        (MvPowerSeries.X (b₂, x) : MvPowerSeries (Fin 2 × X) ℂ_[p]) =
        if b₁ = b₂ ∧ i = x then 1 else 0 := by
      rw [pderiv_X, Pi.single_apply]
      by_cases h1 : b₁ = b₂ ∧ i = x <;> simp [h1, Prod.ext_iff, eq_comm]
    simp only [renameFin2, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_eq_subst]
    rw [New.pderiv_subst (HasSubst.X_comp _)]
    by_cases hb : b₁ = b₂
    · subst hb
      simp only [↓reduceIte, Function.comp_apply]
      rw [Finset.sum_eq_single i]
      · simp [h_var i]
      · intro x _ hxi
        simp [h_var x, hxi.symm]
      · intro hi_m; exact absurd (Finset.mem_univ i) hi_m
    · simp only [hb, ↓reduceIte, Function.comp_apply]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      simp [h_var x, hb]
  rw [h_pd]
  split_ifs with hb
  · simpa [renameFin2, MvPowerSeries.constantCoeff_rename] using M₁.tangent i y
  · simp

private lemma square_compare (M₁ : MatchedFormalPoint (atGeneric U.expMap) t p Y)
    (baseHom : O →+* valRingCp p)
    (h_base_int : M₁.integralPoint ≫ A.hom =
      specMap ((MvPowerSeries.C (σ := Y)).comp baseHom)) :
    specMap (MvPowerSeries.map (σ := Fin 2 × X) ιₚ) ≫ squareComplexPoint M₁ =
      specMap (coordinatePullback (fun by_ : Fin 2 × Y ↦ renameFin2 ℂ_[p] X by_.1 (M₁.param by_.2))
        (fun by_ ↦ by simp [renameFin2, MvPowerSeries.constantCoeff_rename, M₁.centered])) ≫
        squareIntegralPoint M₁ baseHom h_base_int := by
  let paramSq : Fin 2 × Y → MvPowerSeries (Fin 2 × X) ℂ_[p] :=
    fun by_ ↦ renameFin2 ℂ_[p] X by_.1 (M₁.param by_.2)
  have hcentSq (by_ : Fin 2 × Y) : constantCoeff (paramSq by_) = 0 := by
    simp [paramSq, renameFin2, MvPowerSeries.constantCoeff_rename, M₁.centered]
  have h_map_rX (b : Fin 2) :
      (MvPowerSeries.map (σ := Fin 2 × X) ιₚ).comp (renameFin2 ℂ X b) =
        (renameFin2 ℂ_[p] X b).comp (MvPowerSeries.map (σ := X) ιₚ) := by
    refine RingHom.ext fun f ↦ ?_
    simp [renameFin2, MvPowerSeries.rename_map]
  have h_cp_rY (b : Fin 2) :
      (coordinatePullback paramSq hcentSq).comp (renameFin2 (valRingCp p) Y b) =
        (renameFin2 ℂ_[p] X b).comp (coordinatePullback M₁.param M₁.centered) := by
    refine RingHom.ext fun f ↦ ?_
    simp only [coordinatePullback, renameFin2, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, substAlgHom_apply]
    have h_ser : seriesToCp (MvPowerSeries.rename (fun y : Y ↦ (b, y)) f) =
        MvPowerSeries.rename (fun y : Y ↦ (b, y)) (seriesToCp f) := by
      simp [seriesToCp, MvPowerSeries.rename_map]
    rw [h_ser, rename_eq_subst, rename_eq_subst,
      subst_comp_subst_apply (HasSubst.X_comp _) (hasSubst_of_constantCoeff_zero hcentSq),
      subst_comp_subst_apply (hasSubst_of_constantCoeff_zero M₁.centered) (HasSubst.X_comp _)]
    congr 1
    funext y
    rw [Function.comp_apply, subst_X (hasSubst_of_constantCoeff_zero hcentSq)]
    simp [paramSq, renameFin2, rename_eq_subst]
  apply pullback.hom_ext
  · rw [Category.assoc, squareComplexPoint, pullback.lift_fst,
      Category.assoc, squareIntegralPoint, pullback.lift_fst,
      ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h_map_rX 0,
      CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, M₁.compare,
      ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← h_cp_rY 0,
      CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
  · rw [Category.assoc, squareComplexPoint, pullback.lift_snd,
      Category.assoc, squareIntegralPoint, pullback.lift_snd,
      ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h_map_rX 1,
      CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, M₁.compare,
      ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← h_cp_rY 1,
      CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]

/-- **Product of a `MatchedFormalPoint` onto `A ⊗ A`:** given a single `MatchedFormalPoint M₁` on
`A` over `Spec ⟨O⟩` (centered at the identity on both formal points) and a projective embedding
`hemb : N.IsProjEmbedding A.hom`, constructs the canonical product `MatchedFormalPoint` on
`A ⊗ A` for `U.square hemb` at `fun j ↦ t j.2` (eliminating all square-scheme formal-point
hypotheses `(Y₂, M₂, hc₂, hi₂)`). -/
noncomputable def MatchedFormalPoint.square
    (M₁ : MatchedFormalPoint (atGeneric U.expMap) t p Y)
    (hemb : N.IsProjEmbedding A.hom) (hc : CenteredAtIdentity M₁.complexPoint)
    (baseHom : O →+* valRingCp p)
    (h_base_int : M₁.integralPoint ≫ A.hom =
      specMap ((MvPowerSeries.C (σ := Y)).comp baseHom)) :
    MatchedFormalPoint (atGeneric (U.square hemb).expMap) (fun j ↦ t j.2) p (Fin 2 × Y) where
  complexPoint := squareComplexPoint M₁
  reads := square_reads M₁ hemb hc
  integralPoint := squareIntegralPoint M₁ baseHom h_base_int
  param by_ := renameFin2 ℂ_[p] X by_.1 (M₁.param by_.2)
  centered by_ := by simp [renameFin2, MvPowerSeries.constantCoeff_rename, M₁.centered]
  law by_ := MvPowerSeries.rename (fun ty : Fin 2 × Y ↦ (ty.1, (by_.1, ty.2))) (M₁.law by_.2)
  addition := square_addition M₁
  tangent := square_tangent M₁
  compare := square_compare M₁ baseHom h_base_int

theorem CenteredAtIdentity.square_complexPoint
    (M₁ : MatchedFormalPoint (atGeneric U.expMap) t p Y)
    (hemb : N.IsProjEmbedding A.hom) (hc : CenteredAtIdentity M₁.complexPoint)
    (baseHom : O →+* valRingCp p)
    (h_base_int : M₁.integralPoint ≫ A.hom =
      specMap ((MvPowerSeries.C (σ := Y)).comp baseHom)) :
    @CenteredAtIdentity _ _ (A ⊗ A) (IsAbelianScheme.prod (A := A) (B := A)) _ _ _
      (M₁.square hemb hc baseHom h_base_int).complexPoint := by
  let b : Spec ⟨ℂ⟩ ⟶ Spec ⟨O⟩ := ValuativeArc.genericPt (O := O)
  have h_orig : specMap (MvPowerSeries.constantCoeff (σ := Fin 2 × X)) ≫
      (M₁.square hemb hc baseHom h_base_int).complexPoint =
      b ≫ (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A ⊗ A).left := by
    have h_at0 : atGeneric (U.square hemb).expMap 0 = b ≫ (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A ⊗ A).left := by
      change (toUnit (Over.mk b) ≫ (U.square hemb).expMap 0).left = _
      rw [map_zero (U.square hemb).expMap]
      rfl
    exact (squareComplexPoint_origin M₁ hemb hc).trans h_at0
  refine ⟨b (IsLocalRing.closedPoint ℂ), ?_⟩
  change (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A ⊗ A).left (b (IsLocalRing.closedPoint ℂ)) =
    (M₁.square hemb hc baseHom h_base_int).complexPoint (IsLocalRing.closedPoint _)
  rw [← specMap_constantCoeff_closedPoint (Z := Fin 2 × X) (R := ℂ)]
  exact congrArg (fun f : Spec ⟨ℂ⟩ ⟶ (A ⊗ A).left ↦ f (IsLocalRing.closedPoint ℂ)) h_orig.symm

theorem MatchedFormalPoint.square_integralPoint_comp_hom
    (M₁ : MatchedFormalPoint (atGeneric U.expMap) t p Y)
    (hemb : N.IsProjEmbedding A.hom) (hc : CenteredAtIdentity M₁.complexPoint)
    (baseHom : O →+* valRingCp p)
    (h_base_int : M₁.integralPoint ≫ A.hom =
      specMap ((MvPowerSeries.C (σ := Y)).comp baseHom)) :
    (M₁.square hemb hc baseHom h_base_int).integralPoint ≫ (A ⊗ A).hom =
      specMap ((MvPowerSeries.C (σ := Fin 2 × Y)).comp baseHom) := by
  change squareIntegralPoint M₁ baseHom h_base_int ≫ (pullback.fst A.hom A.hom ≫ A.hom) = _
  rw [← Category.assoc, squareIntegralPoint, pullback.lift_fst, Category.assoc, h_base_int,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← RingHom.comp_assoc, renameFin2_C]

theorem MatchedFormalPoint.square_integralPoint_origin
    (M₁ : MatchedFormalPoint (atGeneric U.expMap) t p Y)
    (hemb : N.IsProjEmbedding A.hom) (hc : CenteredAtIdentity M₁.complexPoint)
    (baseHom : O →+* valRingCp p)
    (h_base_int : M₁.integralPoint ≫ A.hom =
      specMap ((MvPowerSeries.C (σ := Y)).comp baseHom))
    (h_origin_int : specMap (MvPowerSeries.constantCoeff (σ := Y)) ≫ M₁.integralPoint =
      specMap baseHom ≫ (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A).left) :
    specMap (MvPowerSeries.constantCoeff (σ := Fin 2 × Y)) ≫
        (M₁.square hemb hc baseHom h_base_int).integralPoint =
      specMap baseHom ≫ (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A ⊗ A).left := by
  have hrY_cc (j : Fin 2) :
      (MvPowerSeries.constantCoeff (σ := Fin 2 × Y)).comp (renameFin2 (valRingCp p) Y j) =
        MvPowerSeries.constantCoeff (σ := Y) := by
    refine RingHom.ext fun f ↦ ?_
    simp [renameFin2, MvPowerSeries.constantCoeff_rename]
  apply pullback.hom_ext
  · rw [Category.assoc, MatchedFormalPoint.square]
    change specMap (MvPowerSeries.constantCoeff (σ := Fin 2 × Y)) ≫
        squareIntegralPoint M₁ baseHom h_base_int ≫ pullback.fst A.hom A.hom =
      specMap baseHom ≫ (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A ⊗ A).left ≫ (fst A A).left
    rw [squareIntegralPoint, pullback.lift_fst, ← Category.assoc, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, hrY_cc 0, h_origin_int]
    congr 1
    exact congrArg Over.Hom.left (AddMonObj.zero_comp (fst A A)).symm
  · rw [Category.assoc, MatchedFormalPoint.square]
    change specMap (MvPowerSeries.constantCoeff (σ := Fin 2 × Y)) ≫
        squareIntegralPoint M₁ baseHom h_base_int ≫ pullback.snd A.hom A.hom =
      specMap baseHom ≫ (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A ⊗ A).left ≫ (snd A A).left
    rw [squareIntegralPoint, pullback.lift_snd, ← Category.assoc, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, hrY_cc 1, h_origin_int]
    congr 1
    exact congrArg Over.Hom.left (AddMonObj.zero_comp (snd A A)).symm

theorem CenteredAtIdentity.square_integralPoint
    (M₁ : MatchedFormalPoint (atGeneric U.expMap) t p Y)
    (hemb : N.IsProjEmbedding A.hom) (hc : CenteredAtIdentity M₁.complexPoint)
    (baseHom : O →+* valRingCp p)
    (h_base_int : M₁.integralPoint ≫ A.hom =
      specMap ((MvPowerSeries.C (σ := Y)).comp baseHom))
    (h_origin_int : specMap (MvPowerSeries.constantCoeff (σ := Y)) ≫ M₁.integralPoint =
      specMap baseHom ≫ (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A).left) :
    @CenteredAtIdentity _ _ (A ⊗ A) (IsAbelianScheme.prod (A := A) (B := A)) _ _ _
      (M₁.square hemb hc baseHom h_base_int).integralPoint := by
  have h_orig := M₁.square_integralPoint_origin hemb hc baseHom h_base_int h_origin_int
  refine ⟨(specMap baseHom) (IsLocalRing.closedPoint (valRingCp p)), ?_⟩
  change (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A ⊗ A).left ((specMap baseHom) (IsLocalRing.closedPoint _)) =
    (M₁.square hemb hc baseHom h_base_int).integralPoint (IsLocalRing.closedPoint _)
  rw [← specMap_constantCoeff_closedPoint (Z := Fin 2 × Y) (R := valRingCp p)]
  exact congrArg (fun f : Spec ⟨valRingCp p⟩ ⟶ (A ⊗ A).left ↦ f (IsLocalRing.closedPoint _)) h_orig.symm

end SquareMatchedFormalPoint

end MarkedFrame

namespace Parameters

open MarkedFrame Variety Space

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : Parameters k}
  {s p : ℕ} [Fact p.Prime] [PadicPlace p]

/-- **One-chart primitive presentation for native marked jet integrality:**
eliminates ALL 12 square-scheme & `q⁻¹`-rescaling hypotheses
`(T, [IsAbelianScheme T], V₂, Y₂, M₂, hc₂, hi₂, x, y, hx, hy, (q : ℂ)⁻¹)` from
`MarkedPhysicalEndpoint.norm_jet_rescale_of_primitive_presentation` for every totally real field `k`,
requiring ONLY a single integral CM abelian scheme `A`, uniformisation `U`, tame projective line `N`,
and ONE pointed `MatchedFormalPoint M₁` on `A` over `Spec ⟨embValRing⟩`. -/
theorem norm_jet_rescale_of_one_chart_presentation
    {A : Over (Spec (CommRingCat.of (embValRing (p := p))))} [IsAbelianScheme A]
    [ModuleObj (𝓞 (P.E s)) A] {U : Uniformisation A (P.Φ s × Unit → ℂ)}
    {κ ι Y : Type} {L : LineBundle A.left κ} [Finite ι] [Fintype Y] {q : ℕ}
    (M : ERH.ThetaModel P s) (hVac : P.HasIntegralVacuum)
    {N : LineBundle A.left ι} {θ : (P.Φ s × Unit → ℂ) → ι → ℂ} {χ : (P.Φ s × Unit → ℂ) → ℂ}
    (H : HasThetaCoords U.lattice (atGeneric U.expMap) N
      (pullForm (q • ContinuousLinearMap.id ℂ _) (fockForm _)) χ θ)
    (hΛ : U.lattice = realLattice (P.E s) Unit) (hq : p.Coprime q)
    (hemb : N.IsProjEmbedding A.hom)
    (hpull : N.picClass = (L.pull (q • 𝟙 A).left).picClass)
    (hpar : L.picClass.ParallelogramLaw)
    (hχ : ∀ γ ∈ idealLattice (P.E s) Unit,
      χ (realImage γ) = (stdLattice.semichar (finiteImage (q • γ)))⁻¹)
    (he : ∀ (b : 𝓞 (P.E s)) z, U.expMap (cmActionFock (P.E s) Unit b z) = b • U.expMap z)
    (hclass : ∀ {B : Over (Spec (CommRingCat.of (embValRing (p := p))))} (b : 𝓞 (P.E s)) (x y : B ⟶ A),
      L.picClass.pairing (b • x) y = L.picClass.pairing x (star b • y))
    (M₁ : MatchedFormalPoint (atGeneric U.expMap) (fun j ↦ M.s_upper j.1) p Y)
    (hc : CenteredAtIdentity M₁.complexPoint)
    (baseHom : embValRing (p := p) →+* valRingCp p)
    (h_base_int : M₁.integralPoint ≫ A.hom =
      specMap ((MvPowerSeries.C (σ := Y)).comp baseHom))
    (h_origin_int : specMap (MvPowerSeries.constantCoeff (σ := Y)) ≫ M₁.integralPoint =
      specMap baseHom ≫ (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶ A).left)
    {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} {V : Space (P.E s) n ε} [V.IsStd]
    {δ : 𝓞 P.F} (hδ : δ ≠ 0)
    {f : 𝒮 V} (hf : f ∈ standardData (p := p) V (algebraMap (𝓞 P.F) (𝓞 (P.E s)) δ))
    (Q : MvPolynomial (P.Φ s × n) embValRing) :
    ‖jet ℂ_[p] (Q.map (ιₚ.comp embValRing.subtype))
      (rescale (fun _ : P.Φ s × n ↦ (P.markedDiscrClearer : ℂ_[p]))
        ((V.jetSeriesPi (fun τ ↦ Φ τ (star (algebraMap P.F (P.E s) (δ : P.F))) *
          M.s_upper τ) f).map ιₚ))‖ ≤ 1 := by
  have hi : CenteredAtIdentity M₁.integralPoint := by
    refine ⟨(specMap baseHom) (IsLocalRing.closedPoint (valRingCp p)), ?_⟩
    change (0 : 𝟙_ (Over (Spec ⟨embValRing (p := p)⟩)) ⟶ A).left
      ((specMap baseHom) (IsLocalRing.closedPoint _)) = M₁.integralPoint (IsLocalRing.closedPoint _)
    rw [← specMap_constantCoeff_closedPoint (Z := Y) (R := valRingCp p)]
    exact congrArg (fun g : Spec ⟨valRingCp p⟩ ⟶ A.left ↦ g (IsLocalRing.closedPoint _)) h_origin_int.symm
  exact norm_jet_rescale_of_single_scheme_presentation M hVac H hΛ hq hemb hpull hpar hχ he hclass
    M₁ hc hi (M₁.square hemb hc baseHom h_base_int)
    (CenteredAtIdentity.square_complexPoint M₁ hemb hc baseHom h_base_int)
    (CenteredAtIdentity.square_integralPoint M₁ hemb hc baseHom h_base_int h_origin_int) hδ hf Q

/-- A single `δ`-independent one-chart integral CM presentation on `A` alone at `(s, p, ιₚ)`
(zero auxiliary square scheme `T`, zero square uniformisation `V₂`, zero square formal point `M₂`,
zero `q⁻¹`-rescaling). -/
def _root_.ERH.ThetaModel.HasOneChartPresentation (M : ERH.ThetaModel P s)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] : Prop :=
  ∃ (A : Over (Spec (CommRingCat.of (embValRing (p := p)))))
    (_ : IsAbelianScheme A) (_ : ModuleObj (𝓞 (P.E s)) A)
    (U : Uniformisation A (P.Φ s × Unit → ℂ))
    (κ ι Y : Type) (L : LineBundle A.left κ) (_ : Finite ι) (_ : Fintype Y)
    (q : ℕ) (N : LineBundle A.left ι) (θ : (P.Φ s × Unit → ℂ) → ι → ℂ)
    (χ : (P.Φ s × Unit → ℂ) → ℂ)
    (_ : HasThetaCoords U.lattice (atGeneric U.expMap) N
      (pullForm (q • ContinuousLinearMap.id ℂ _) (fockForm _)) χ θ)
    (_ : U.lattice = realLattice (P.E s) Unit) (_ : p.Coprime q)
    (_ : N.IsProjEmbedding A.hom)
    (_ : N.picClass = (L.pull (q • 𝟙 A).left).picClass)
    (_ : L.picClass.ParallelogramLaw)
    (_ : ∀ γ ∈ idealLattice (P.E s) Unit,
      χ (realImage γ) = (stdLattice.semichar (finiteImage (q • γ)))⁻¹)
    (_ : ∀ (b : 𝓞 (P.E s)) z, U.expMap (cmActionFock (P.E s) Unit b z) = b • U.expMap z)
    (_ : ∀ {B : Over (Spec (CommRingCat.of (embValRing (p := p))))} (b : 𝓞 (P.E s)) (x y : B ⟶ A),
      L.picClass.pairing (b • x) y = L.picClass.pairing x (star b • y))
    (M₁ : MatchedFormalPoint (atGeneric U.expMap) (fun j ↦ M.s_upper j.1) p Y)
    (_ : CenteredAtIdentity M₁.complexPoint)
    (baseHom : embValRing (p := p) →+* valRingCp p),
    M₁.integralPoint ≫ A.hom = specMap ((MvPowerSeries.C (σ := Y)).comp baseHom) ∧
    specMap (MvPowerSeries.constantCoeff (σ := Y)) ≫ M₁.integralPoint =
      specMap baseHom ≫ (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶ A).left

/-- One `δ`-independent one-chart presentation on `A` alone per `(s, p, ιₚ)` discharges
`P.HasStandardDataIntegrality (ERH.ThetaModel.sourceProfile M)` at `P.markedDiscrClearer`
for every nonzero level `δ : 𝓞 P.F` and every rank `n`. -/
theorem _root_.ERH.ThetaModel.hasStandardDataIntegrality_of_oneChartPresentations
    (M : ∀ s : ℕ, ERH.ThetaModel P s) (hVac : P.HasIntegralVacuum)
    (hpres : ∀ (s p : ℕ) [Fact p.Prime] [PadicPlace p], (M s).HasOneChartPresentation p) :
    P.HasStandardDataIntegrality (ERH.ThetaModel.sourceProfile M) := by
  refine ⟨fun {s n _ _ ε V _ p _ _ δ} hδ {f} hf Q ↦ ?_⟩
  obtain ⟨A, _, _, U, κ, ι, Y, L, _, _, q, N, θ, χ, H, hΛ, hq, hemb, hpull, hpar, hχ, he,
    hclass, M₁, hc, baseHom, h_base_int, h_origin_int⟩ := hpres s p
  exact norm_jet_rescale_of_one_chart_presentation (M s) hVac H hΛ hq hemb hpull hpar hχ he
    hclass M₁ hc baseHom h_base_int h_origin_int hδ hf Q

end Parameters

end New
