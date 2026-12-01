import New.Derivatives.Vacuum.EtaleMatchedPoint
import New.Derivatives.Vacuum.MarkedOneChartPresentation

/-!
# Étale-Chart Presentation for Native Marked Jet Integrality (`P.HasStandardDataIntegrality`)

Connects `New.MarkedFrame.exists_matchedFormalPoint` (`EtaleMatchedPoint.lean`) directly into
`New.Parameters.norm_jet_rescale_of_one_chart_presentation` (`MarkedOneChartPresentation.lean`)
for every totally real base field `k`, **eliminating `MatchedFormalPoint M₁`, `IsTaylorPoint`,
`chartParam`, formal group laws, `Comparisons`, `HasSmoothMarkedTranslates`, ALL 12 square-scheme
hypotheses, AND the level quantifier `δ : 𝓞 P.F`**:

1. `New.MarkedFrame.CenteredAtIdentity.of_isTaylorPoint`: any Taylor point of
   `w ↦ atGeneric U.expMap (t * w)` is centered at the identity section.
2. `New.MarkedFrame.constantCoeff_pderiv_chartParam_eq_deriv`: at a Taylor point `x`, the `(i, y)`
   entry of the first-order derivative matrix `constantCoeff (pderiv i (chartParam z β x y))`
   equals `ιₚ (deriv (fun c ↦ PointFn.ofSection (z y) ⟨ℂ⟩ (atGeneric U.expMap (c • Pi.single i (t i)))) 0)`.
3. `New.Parameters.norm_jet_rescale_of_etale_presentation` and
   `ERH.ThetaModel.hasStandardDataIntegrality_of_etalePresentations`: discharge
   `P.HasStandardDataIntegrality (ERH.ThetaModel.sourceProfile M)` at `P.markedDiscrClearer`
   for EVERY nonzero level `δ : 𝓞 P.F` and EVERY rank `n` from ONE integral CM abelian scheme `A`
   over `Spec ⟨embValRing⟩` with an affine étale chart `(V, z)` at `0` whose directional derivatives
   along the marked complex Lie directions `M.s_upper τ • e_τ` are `p`-integral.

Next consumer: `grh/src/New/Derivatives/Divisibility/All.lean` and
`grh/src/New/Reduction/EndpointInputs.lean`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory NumberField MvPowerSeries New.PointFn

namespace New

namespace MarkedFrame

section EtaleToOneChart

variable {O X Y : Type} [CommRing O] [ValuativeArc O] [Fintype X] [Fintype Y]
  {A : Over (Spec ⟨O⟩)} [IsAbelianScheme A] {U : Uniformisation A (X → ℂ)} {t : X → ℂ}
  {p : ℕ} [Fact p.Prime] [PadicPlace p]

omit [Fintype X] in
private lemma specMap_constantCoeff_closedPoint_cx :
    (specMap (MvPowerSeries.constantCoeff (σ := X) (R := ℂ)))
      (IsLocalRing.closedPoint ℂ) = IsLocalRing.closedPoint (MvPowerSeries X ℂ) := by
  have hloc : IsLocalHom (MvPowerSeries.constantCoeff (σ := X) (R := ℂ)) :=
    ⟨fun f hf ↦ (MvPowerSeries.isUnit_iff_constantCoeff).2 hf⟩
  apply PrimeSpectrum.ext
  change Ideal.comap (MvPowerSeries.constantCoeff (σ := X) (R := ℂ))
    (IsLocalRing.maximalIdeal ℂ) = IsLocalRing.maximalIdeal _
  exact ((IsLocalRing.local_hom_tfae (MvPowerSeries.constantCoeff (σ := X) (R := ℂ))).out 1 5).mp hloc

/-- Any Taylor point of `w ↦ atGeneric U.expMap (t * w)` is centered at the identity section. -/
theorem CenteredAtIdentity.of_isTaylorPoint
    {x : Spec (CommRingCat.of (MvPowerSeries X ℂ)) ⟶ A.left}
    (hx : IsTaylorPoint (fun w ↦ atGeneric U.expMap (t * w)) x) :
    CenteredAtIdentity x := by
  have h_const : specMap (MvPowerSeries.constantCoeff (σ := X) (R := ℂ)) ≫ x =
      ValuativeArc.genericPt (O := O) ≫ (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A).left := by
    have h0 : (fun w : X → ℂ ↦ atGeneric U.expMap (t * w)) 0 = atGeneric U.expMap 0 := by simp
    exact (hx.constantCoeff_comp.trans h0).trans (atGeneric_expMap_zero (U := U))
  let x₀ : (Spec ⟨ℂ⟩) := IsLocalRing.closedPoint ℂ
  refine ⟨(ValuativeArc.genericPt (O := O)) x₀, ?_⟩
  have h_app := congrArg (fun f : Spec ⟨ℂ⟩ ⟶ A.left ↦ f x₀) h_const
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h_app
  change (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A).left ((ValuativeArc.genericPt (O := O)) x₀) =
    x (IsLocalRing.closedPoint (MvPowerSeries X ℂ))
  rw [← h_app, specMap_constantCoeff_closedPoint_cx]

private lemma coeff_one_alongLine_single [DecidableEq X] (i : X) (F : MvPowerSeries X ℂ) :
    PowerSeries.coeff 1 (alongLine (Pi.single i (1 : ℂ)) F) =
      MvPowerSeries.constantCoeff (pderiv i F) := by
  have h_coeff : PowerSeries.coeff 1 (alongLine (Pi.single i (1 : ℂ)) F) =
      MvPowerSeries.coeff (Finsupp.single i 1) F := by
    change MvPowerSeries.coeff (Finsupp.single () 1)
      (MvPowerSeries.rename (fun _ : X ↦ ()) (MvPowerSeries.rescale (Pi.single i (1 : ℂ)) F)) = _
    rw [MvPowerSeries.coeff_rename]
    rw [Finset.sum_eq_single (Finsupp.single i 1)]
    · rw [MvPowerSeries.coeff_rescale]
      have hprod1 : (Finsupp.single i 1).prod
          (fun s m ↦ (Pi.single (M := fun _ : X ↦ ℂ) i (1 : ℂ) s) ^ m) = 1 := by
        rw [Finsupp.prod_single_index (by simp), pow_one, Pi.single_eq_same]
      rw [hprod1, one_mul]
    · intro d hd_mem hd
      have h_dom : Finsupp.mapDomain (fun _ : X ↦ ()) d = Finsupp.single () 1 := by
        simpa using hd_mem
      have hsum : ∑ x : X, d x = 1 := by
        have h1 := congrArg (fun f : Unit →₀ ℕ ↦ f ()) h_dom
        rw [Finsupp.single_eq_same] at h1
        have h1' : (Finsupp.mapDomain (fun _ : X ↦ ()) d) () = ∑ x : X, d x := by
          rw [Finsupp.mapDomain, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
          simp [Finset.sum_apply]
        exact h1'.symm.trans h1
      obtain ⟨j, hj_pos⟩ : ∃ j : X, d j ≠ 0 := by
        by_contra hall
        push Not at hall
        simp [hall] at hsum
      have hj_ne : j ≠ i := by
        intro hji
        subst hji
        apply hd
        ext x
        by_cases hx : x = j
        · subst hx
          have hle : d x ≤ 1 := by
            calc d x ≤ ∑ y : X, d y :=
                Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ x)
              _ = 1 := hsum
          have : d x = 1 := by omega
          simp [this]
        · have h0 : d x = 0 := by
            have h2 : d j + d x ≤ ∑ y : X, d y := by
              rw [← Finset.sum_pair (Ne.symm hx)]
              exact Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
            omega
          simp [hx, h0]
      rw [MvPowerSeries.coeff_rescale]
      have hprod0 : d.prod (fun s m ↦ (Pi.single (M := fun _ : X ↦ ℂ) i (1 : ℂ) s) ^ m) = 0 := by
        rw [Finsupp.prod]
        refine Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hj_pos) ?_
        rw [Pi.single_eq_of_ne hj_ne, zero_pow hj_pos]
      rw [hprod0, zero_mul]
    · intro hnot
      exfalso
      apply hnot
      simp [Finsupp.mapDomain_single]
  rw [h_coeff, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_pderiv,
    zero_add]
  simp

omit [Fintype Y] in
/-- At any Taylor point `x` of `w ↦ atGeneric U.expMap (t * w)`, the first-order derivative
`constantCoeff (pderiv i (chartParam z β x y))` equals `ιₚ` of the 1-variable complex directional
derivative of the coordinate `z y` along `c ↦ atGeneric U.expMap (c • Pi.single i (t i))` at `0`. -/
theorem constantCoeff_pderiv_chartParam_eq_deriv [DecidableEq X]
    {V : A.left.Opens} {z : Y → Γ(A.left, V)} (β : O →+* valRingCp p)
    (h₀ : LandsIn (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A).left V)
    {x : Spec (CommRingCat.of (MvPowerSeries X ℂ)) ⟶ A.left}
    (hx : IsTaylorPoint (fun w ↦ atGeneric U.expMap (t * w)) x)
    (i : X) (y : Y) :
    MvPowerSeries.constantCoeff (pderiv i (chartParam z β x y)) =
      ιₚ (deriv (fun c : ℂ ↦ PointFn.ofSection (z y) ⟨ℂ⟩
        (atGeneric U.expMap (c • Pi.single i (t i)))) 0) := by
  have hV0 : LandsIn (atGeneric U.expMap 0) V := by
    rw [atGeneric_expMap_zero]
    exact h₀.comp _
  have hxV : LandsIn x V := by
    have h_zero : (fun w : X → ℂ ↦ atGeneric U.expMap (t * w)) 0 = atGeneric U.expMap 0 := by simp
    exact (hx (by rwa [h_zero])).1
  have h_pd_eq : pderiv i (chartParam z β x y) =
      MvPowerSeries.map ιₚ (pderiv i (PointFn.ofSection (z y) _ x)) := by
    rw [chartParam, map_sub, pderiv_C, sub_zero, New.map_pderiv]
  rw [h_pd_eq, MvPowerSeries.constantCoeff_map, ← coeff_one_alongLine_single i]
  have h_read := hx.readsMarkedGerms t (PointFn.ofSection (z y))
    (PointFn.isRegularOn_ofSection (z y)) hV0 hxV (Pi.single i (1 : ℂ))
  have h_mul : t * Pi.single i (1 : ℂ) = Pi.single i (t i) := by
    funext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  rw [h_read, h_mul, coeff_taylorAtZero]
  simp

end EtaleToOneChart

end MarkedFrame

namespace Parameters

open MarkedFrame Variety Space

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : Parameters k}
  {s p : ℕ} [Fact p.Prime] [PadicPlace p]

/-- The canonical ring homomorphism `embValRing (p := p) →+* valRingCp p` sending `⟨a, ha⟩` to
`⟨ιₚ a, ha⟩`. -/
def embValRingToValRingCp : embValRing (p := p) →+* valRingCp p where
  toFun a := ⟨ιₚ a.1, a.2⟩
  map_one' := Subtype.ext (map_one ιₚ)
  map_mul' a b := Subtype.ext (map_mul ιₚ a.1 b.1)
  map_zero' := Subtype.ext (map_zero ιₚ)
  map_add' a b := Subtype.ext (map_add ιₚ a.1 b.1)

lemma embValRingToValRingCp_spec (a : embValRing (p := p)) :
    (embValRingToValRingCp a : ℂ_[p]) = ιₚ (algebraMap (embValRing (p := p)) ℂ a) := rfl

/-- **Étale-chart primitive presentation for native marked jet integrality:**
eliminates `MatchedFormalPoint M₁`, `IsTaylorPoint`, `chartParam`, formal group laws,
`Comparisons`, `HasSmoothMarkedTranslates`, ALL 12 square-scheme hypotheses, AND the level
quantifier `δ : 𝓞 P.F` for every totally real field `k`: a single integral CM abelian scheme `A`
over `Spec ⟨embValRing⟩` with one affine étale chart `(V, z)` at the identity whose directional
derivatives along `c ↦ exp(c • M.s_upper τ • e_τ)` are `p`-integral discharges
`HasStandardDataIntegrality` at `P.markedDiscrClearer` in every rank and for every nonzero `δ`. -/
theorem norm_jet_rescale_of_etale_presentation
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
    {V_et : A.left.Opens} (hV : IsAffineOpen V_et) {z : Y → Γ(A.left, V_et)}
    (hz : IsEtaleChart A.hom V_et z)
    (h₀ : LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶ A).left V_et)
    (htan : ∀ (i : P.Φ s × Unit) (y : Y),
      ‖ιₚ (deriv (fun c : ℂ ↦ PointFn.ofSection (z y) ⟨ℂ⟩
        (atGeneric U.expMap (c • Pi.single i (M.s_upper i.1)))) 0)‖ ≤ 1)
    {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} {V : Space (P.E s) n ε} [V.IsStd]
    {δ : 𝓞 P.F} (hδ : δ ≠ 0)
    {f : 𝒮 V} (hf : f ∈ standardData (p := p) V (algebraMap (𝓞 P.F) (𝓞 (P.E s)) δ))
    (Q : MvPolynomial (P.Φ s × n) embValRing) :
    ‖jet ℂ_[p] (Q.map (ιₚ.comp embValRing.subtype))
      (rescale (fun _ : P.Φ s × n ↦ (P.markedDiscrClearer : ℂ_[p]))
        ((V.jetSeriesPi (fun τ ↦ Φ τ (star (algebraMap P.F (P.E s) (δ : P.F))) *
          M.s_upper τ) f).map ιₚ))‖ ≤ 1 := by
  obtain ⟨M₀, hx, hparam⟩ :=
    exists_matchedFormalPoint (U := U) (t := fun j : P.Φ s × Unit ↦ M.s_upper j.1)
      (β := embValRingToValRingCp) hV hz h₀ embValRingToValRingCp_spec
      (fun x hx i y ↦ by
        rw [constantCoeff_pderiv_chartParam_eq_deriv embValRingToValRingCp h₀ hx i y]
        exact htan i y)
  have hz_f : integralZero (A := A) embValRingToValRingCp ≫ A.hom =
      Spec.map (CommRingCat.ofHom embValRingToValRingCp) := by
    rw [integralZero, Category.assoc, Over.w]
    exact Category.comp_id _
  have hz_V : LandsIn (integralZero (A := A) embValRingToValRingCp) V_et := h₀.comp _
  obtain ⟨I, ⟨hI_f, hI_V, hI_coords, hI_const⟩, -⟩ :=
    existsUnique_formalPoint (ι := Y) hV hz hz_f hz_V
  have hI_f' : I ≫ A.hom =
      specMap ((C (σ := Y) (R := valRingCp p)).comp embValRingToValRingCp) := hI_f
  obtain ⟨centered, hcmp⟩ :=
    exists_compare_chartParam (U := U) (t := fun j : P.Φ s × Unit ↦ M.s_upper j.1)
      (β := embValRingToValRingCp) hV hz h₀ embValRingToValRingCp_spec hx hI_f' hI_V hI_coords
      hI_const
  let M₁ : MatchedFormalPoint (atGeneric U.expMap) (fun j : P.Φ s × Unit ↦ M.s_upper j.1) p Y :=
    { M₀ with
      integralPoint := I
      compare := by
        have hcp : coordinatePullback M₀.param M₀.centered =
            coordinatePullback (chartParam z embValRingToValRingCp M₀.complexPoint) centered := by
          congr 1
        rw [hcp]
        exact hcmp }
  exact norm_jet_rescale_of_one_chart_presentation M hVac H hΛ hq hemb hpull hpar hχ he hclass
    M₁ (CenteredAtIdentity.of_isTaylorPoint hx) embValRingToValRingCp hI_f' hI_const
    hδ hf Q

/-- A single `δ`-independent étale-chart integral CM presentation on `A` alone at `(s, p, ιₚ)`
(zero `MatchedFormalPoint`, zero `IsTaylorPoint`, zero formal group laws, zero square scheme,
zero `q⁻¹`-rescaling). -/
def _root_.ERH.ThetaModel.HasEtalePresentation (M : ERH.ThetaModel P s)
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
    (V_et : A.left.Opens) (_ : IsAffineOpen V_et) (z : Y → Γ(A.left, V_et))
    (_ : IsEtaleChart A.hom V_et z)
    (_ : LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶ A).left V_et),
    ∀ (i : P.Φ s × Unit) (y : Y),
      ‖ιₚ (deriv (fun c : ℂ ↦ PointFn.ofSection (z y) ⟨ℂ⟩
        (atGeneric U.expMap (c • Pi.single i (M.s_upper i.1)))) 0)‖ ≤ 1

/-- Any étale-chart presentation automatically produces a one-chart presentation via
`exists_matchedFormalPoint` + `existsUnique_formalPoint` + `exists_compare_chartParam`. -/
theorem _root_.ERH.ThetaModel.HasEtalePresentation.hasOneChartPresentation
    {M : ERH.ThetaModel P s} (h : M.HasEtalePresentation p) :
    M.HasOneChartPresentation p := by
  obtain ⟨A, _, _, U, κ, ι, Y, L, _, _, q, N, θ, χ, H, hΛ, hq, hemb, hpull, hpar, hχ, he,
    hclass, V_et, hV, z, hz, h₀, htan⟩ := h
  obtain ⟨M₀, hx, hparam⟩ :=
    exists_matchedFormalPoint (U := U) (t := fun j : P.Φ s × Unit ↦ M.s_upper j.1)
      (β := embValRingToValRingCp) hV hz h₀ embValRingToValRingCp_spec
      (fun x hx i y ↦ by
        rw [constantCoeff_pderiv_chartParam_eq_deriv embValRingToValRingCp h₀ hx i y]
        exact htan i y)
  have hz_f : integralZero (A := A) embValRingToValRingCp ≫ A.hom =
      Spec.map (CommRingCat.ofHom embValRingToValRingCp) := by
    rw [integralZero, Category.assoc, Over.w]
    exact Category.comp_id _
  have hz_V : LandsIn (integralZero (A := A) embValRingToValRingCp) V_et := h₀.comp _
  obtain ⟨I, ⟨hI_f, hI_V, hI_coords, hI_const⟩, -⟩ :=
    existsUnique_formalPoint (ι := Y) hV hz hz_f hz_V
  have hI_f' : I ≫ A.hom =
      specMap ((C (σ := Y) (R := valRingCp p)).comp embValRingToValRingCp) := hI_f
  obtain ⟨centered, hcmp⟩ :=
    exists_compare_chartParam (U := U) (t := fun j : P.Φ s × Unit ↦ M.s_upper j.1)
      (β := embValRingToValRingCp) hV hz h₀ embValRingToValRingCp_spec hx hI_f' hI_V hI_coords
      hI_const
  let M₁ : MatchedFormalPoint (atGeneric U.expMap) (fun j ↦ M.s_upper j.1) p Y :=
    { M₀ with
      integralPoint := I
      compare := by
        have hcp : coordinatePullback M₀.param M₀.centered =
            coordinatePullback (chartParam z embValRingToValRingCp M₀.complexPoint) centered := by
          congr 1
        rw [hcp]
        exact hcmp }
  exact ⟨A, inferInstance, inferInstance, U, κ, ι, Y, L, inferInstance, inferInstance, q, N, θ, χ,
    H, hΛ, hq, hemb, hpull, hpar, hχ, he, hclass, M₁, CenteredAtIdentity.of_isTaylorPoint hx,
    embValRingToValRingCp, hI_f', hI_const⟩

/-- One `δ`-independent étale-chart integral CM presentation on `A` alone per `(s, p, ιₚ)`
discharges `P.HasStandardDataIntegrality (ERH.ThetaModel.sourceProfile M)` at
`P.markedDiscrClearer` for every nonzero level `δ : 𝓞 P.F` and every rank `n`. -/
theorem _root_.ERH.ThetaModel.hasStandardDataIntegrality_of_etalePresentations
    (M : ∀ s : ℕ, ERH.ThetaModel P s) (hVac : P.HasIntegralVacuum)
    (hpres : ∀ (s p : ℕ) [Fact p.Prime] [PadicPlace p], (M s).HasEtalePresentation p) :
    P.HasStandardDataIntegrality (ERH.ThetaModel.sourceProfile M) := by
  refine ⟨fun {s n _ _ ε V _ p _ _ δ} hδ {f} hf Q ↦ ?_⟩
  obtain ⟨A, _, _, U, κ, ι, Y, L, _, _, q, N, θ, χ, H, hΛ, hq, hemb, hpull, hpar, hχ, he,
    hclass, V_et, hV, z, hz, h₀, htan⟩ := hpres s p
  exact norm_jet_rescale_of_etale_presentation (M s) hVac H hΛ hq hemb hpull hpar hχ he
    hclass hV hz h₀ htan hδ hf Q

end Parameters

/-! ### Chart-free integral Lie presentation (`SmoothOfRelativeDimension` + `IsIntegralLieVector`) -/

section ChartFree

/-- Étale coordinates restrict to any smaller open subset. -/
theorem IsEtaleChart.mono {S X : Scheme.{0}} {f : X ⟶ S} {ι : Type}
    {V V' : X.Opens} (hV' : V' ≤ V) {z : ι → Γ(X, V)} (hz : IsEtaleChart f V z) :
    IsEtaleChart f V' (fun i ↦ X.presheaf.map (homOfLE hV').op (z i)) := by
  intro C D ψ hψ t x l hx hxt hl
  have hxV : LandsIn x V := hx.mono hV'
  have hl' : ψ ∘ l = (fun s ↦ PointFn.ofSection s D x) ∘ z := by
    funext i
    have h1 := congrFun hl i
    dsimp only [Function.comp_apply] at h1 ⊢
    rwa [PointFn.ofSection_map (s := z i) (homOfLE hV').op hx] at h1
  obtain ⟨y, ⟨hy1, hy2⟩, hyu⟩ := hz x l hxV hxt hl'
  have hyV' : LandsIn y.left V' := hψ.landsIn_of_comp (hy1.symm ▸ hx)
  refine ⟨y, ⟨hy1, ?_⟩, fun y' ⟨hy'1, hy'2⟩ ↦ hyu y' ⟨hy'1, ?_⟩⟩
  · funext i
    dsimp only [Function.comp_apply]
    rw [PointFn.ofSection_map (s := z i) (homOfLE hV').op hyV']
    exact congrFun hy2 i
  · have hy'V' : LandsIn y'.left V' := hψ.landsIn_of_comp (hy'1.symm ▸ hx)
    funext i
    dsimp only [Function.comp_apply]
    have h2 := congrFun hy'2 i
    dsimp only [Function.comp_apply] at h2
    rwa [PointFn.ofSection_map (s := z i) (homOfLE hV').op hy'V'] at h2

/-- Any smooth abelian scheme of relative dimension `d` over `Spec ⟨O⟩` (`O` a local ring) has an
affine open neighborhood of the zero section equipped with étale coordinates. -/
theorem exists_isAffineOpen_isEtaleChart_zero
    {O : Type} [CommRing O] [IsLocalRing O] {A : Over (Spec ⟨O⟩)} [IsAbelianScheme A]
    {d : ℕ} (hsmooth : SmoothOfRelativeDimension d A.hom) :
    ∃ (V_et : A.left.Opens) (z : Fin d → Γ(A.left, V_et)),
      IsAffineOpen V_et ∧ IsEtaleChart A.hom V_et z ∧
        LandsIn (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A).left V_et := by
  let x₀ : A.left := (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A).left (IsLocalRing.closedPoint O)
  obtain ⟨V, z, hx₀, hz⟩ := exists_isEtaleChart x₀ hsmooth
  obtain ⟨V_et, hV_aff, hx₀_et, hle⟩ := exists_isAffineOpen_mem_and_subset hx₀
  refine ⟨V_et, fun i ↦ A.left.presheaf.map (homOfLE hle).op (z i), hV_aff, hz.mono hle, ?_⟩
  exact ((IsLocalRing.closedPoint_mem_iff
    ((0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A).left ⁻¹ᵁ V_et)).1 hx₀_et).ge

namespace MarkedFrame

/-- An intrinsic, chart-free integral Lie vector of an abelian scheme `A` over `Spec ⟨embValRing⟩`
with uniformisation `U`: an `embValRing[ε]`-tangent vector at `0` vanishing modulo `ε` whose
directional derivative on every regular section near `0` equals the complex directional derivative
along `c ↦ atGeneric U.expMap (c • w)` at `0`. -/
def IsIntegralLieVector {X : Type} [Fintype X] {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {A : Over (Spec (CommRingCat.of (embValRing (p := p))))} [IsAbelianScheme A]
    (U : Uniformisation A (X → ℂ)) (w : X → ℂ) : Prop :=
  ∃ v : Over.mk (specMap (TrivSqZeroExt.inlHom (embValRing (p := p)) (embValRing (p := p)))) ⟶ A,
    IsInfinitesimal (CommRingCat.ofHom
      (TrivSqZeroExt.fstHom (embValRing (p := p)) (embValRing (p := p))
        (embValRing (p := p))).toRingHom) v ∧
    ∀ (V : A.left.Opens),
      LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶ A).left V →
      ∀ s : Γ(A.left, V),
        algebraMap (embValRing (p := p)) ℂ (PointFn.ofSection s _ v.left).snd =
          deriv (fun c : ℂ ↦ PointFn.ofSection s ⟨ℂ⟩ (atGeneric U.expMap (c • w))) 0

/-- Scaling a dual number `(r, m) ↦ (r, a * m)` over a commutative ring `R`. -/
private def scaleDualHom {R : Type} [CommRing R] (a : R) :
    TrivSqZeroExt R R →+* TrivSqZeroExt R R where
  toFun x := TrivSqZeroExt.inl x.fst + TrivSqZeroExt.inr (a * x.snd)
  map_one' := by simp
  map_mul' x y := by
    ext
    · simp
    · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
        TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
        add_zero, smul_eq_mul, op_smul_eq_mul]
      ring
  map_zero' := by simp
  map_add' x y := by
    ext
    · simp
    · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
      ring

/-- Integral Lie vectors are closed under scalar multiplication by `embValRing p` (`‖ιₚ λ‖ ≤ 1`).
This lets local Lie-lattice readings at non-principal eigenline ideals scale down to `s_upper`
prime-by-prime without global principalization. -/
theorem IsIntegralLieVector.smul_of_norm_le_one {X : Type} [Fintype X] {p : ℕ}
    [Fact p.Prime] [PadicPlace p]
    {A : Over (Spec (CommRingCat.of (embValRing (p := p))))} [IsAbelianScheme A]
    {U : Uniformisation A (X → ℂ)} {w : X → ℂ}
    (hw : IsIntegralLieVector U w) {a : ℂ} (ha : ‖ιₚ a‖ ≤ 1) :
    IsIntegralLieVector U (a • w) := by
  let R := embValRing (p := p)
  let aR : R := ⟨a, ha⟩
  let φ : TrivSqZeroExt R R →+* TrivSqZeroExt R R := scaleDualHom aR
  have hφ_inl : φ.comp (TrivSqZeroExt.inlHom R R) = TrivSqZeroExt.inlHom R R := by
    ext r <;> simp [φ, scaleDualHom]
  have hφ_fst : (TrivSqZeroExt.fstHom R R R).toRingHom.comp φ =
      (TrivSqZeroExt.fstHom R R R).toRingHom :=
    RingHom.ext fun x ↦ by simp [φ, scaleDualHom]
  obtain ⟨v, hv_inf, hv_deriv⟩ := hw
  let v' : Over.mk (specMap (TrivSqZeroExt.inlHom R R)) ⟶ A :=
    Over.homMk (specMap φ ≫ v.left) (by
      rw [Category.assoc, v.w]
      change Spec.map (CommRingCat.ofHom φ) ≫ Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom R R)) = _
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hφ_inl]
      rfl)
  have hv'_inf : IsInfinitesimal (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R R).toRingHom) v' := by
    change (Over.homMk (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R R).toRingHom)) :
        Over.mk _ ⟶ Over.mk _) ≫ v' = 0
    have hcomp :
        (Over.homMk (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R R).toRingHom)) :
          Over.mk (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R R).toRingHom) ≫
            specMap (TrivSqZeroExt.inlHom R R)) ⟶ Over.mk (specMap (TrivSqZeroExt.inlHom R R))) ≫ v' =
        (Over.homMk (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R R).toRingHom)) :
          Over.mk (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R R).toRingHom) ≫
            specMap (TrivSqZeroExt.inlHom R R)) ⟶ Over.mk (specMap (TrivSqZeroExt.inlHom R R))) ≫ v := by
      apply Over.OverMorphism.ext
      change Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R R).toRingHom) ≫
          (Spec.map (CommRingCat.ofHom φ) ≫ v.left) = _
      rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hφ_fst]
      rfl
    exact hcomp.trans hv_inf
  refine ⟨v', hv'_inf, fun V hV s ↦ ?_⟩
  have hvV : LandsIn v.left V := by
    apply (isSqZeroExt_fstHom (R := R) (M := R)).landsIn_of_comp
    rw [hv_inf.map_comp_left]
    exact hV.comp _
  have hsec : PointFn.ofSection s _ v'.left = φ (PointFn.ofSection s _ v.left) :=
    PointFn.isRegularOn_ofSection s (CommRingCat.ofHom φ) v.left hvV
  have hsnd : (PointFn.ofSection s _ v'.left).snd = aR * (PointFn.ofSection s _ v.left).snd := by
    rw [hsec]
    simp [φ, scaleDualHom]
  have hzero : LandsIn (atGeneric U.expMap 0) V := by
    simp only [atGeneric, map_zero, Over.comp_left]
    exact hV.comp _
  let F : ℂ → ℂ := fun c ↦ PointFn.ofSection s ⟨ℂ⟩ (atGeneric U.expMap (c • w))
  have hF_diff : DifferentiableAt ℂ F 0 := by
    have hhol := (U.holomorphicAt 0 (PointFn.isRegularOn_ofSection s) hzero).2
    have hline : AnalyticAt ℂ (fun c : ℂ ↦ c • w) 0 := analyticAt_id.smul analyticAt_const
    exact (hhol.comp_of_eq hline (by simp)).differentiableAt
  have hchain : deriv (fun c : ℂ ↦ PointFn.ofSection s ⟨ℂ⟩ (atGeneric U.expMap (c • (a • w)))) 0 =
      a * deriv F 0 := by
    have hfun : (fun c : ℂ ↦ PointFn.ofSection s ⟨ℂ⟩ (atGeneric U.expMap (c • (a • w)))) =
        fun c ↦ F (c * a) := by
      funext c
      simp only [F, smul_smul]
    rw [hfun]
    have hmul : HasDerivAt (fun c : ℂ ↦ c * a) a 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).mul_const a
    have hcomp := (hF_diff.hasDerivAt.comp_of_eq 0 hmul (by simp)).deriv
    change deriv (F ∘ fun c ↦ c * a) 0 = a * deriv F 0
    rw [hcomp, mul_comm]
  rw [hsnd, map_mul, hv_deriv V hV s, hchain]
  rfl

end MarkedFrame

namespace Parameters

open MarkedFrame Variety Space

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : Parameters k}
  {s p : ℕ} [Fact p.Prime] [PadicPlace p]

/-- **Chart-free integral Lie presentation** of a theta model `M` at `(s, p, ιₚ)`:
a single smooth integral CM abelian scheme `A` over `Spec ⟨embValRing⟩` with a polarized projective
embedding `(L, N, q)` (`p.Coprime q`) and `p`-integral marked Lie directions
`IsIntegralLieVector U (Pi.single i (M.s_upper i.1))` — NO étale chart `(V_et, z)`, NO
`MatchedFormalPoint`, NO `IsTaylorPoint`, NO formal group laws, NO square scheme, NO level `δ`. -/
def _root_.ERH.ThetaModel.HasIntegralLiePresentation (M : ERH.ThetaModel P s)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] : Prop :=
  ∃ (A : Over (Spec (CommRingCat.of (embValRing (p := p)))))
    (_ : IsAbelianScheme A) (_ : ModuleObj (𝓞 (P.E s)) A)
    (d : ℕ) (_ : SmoothOfRelativeDimension d A.hom)
    (U : Uniformisation A (P.Φ s × Unit → ℂ))
    (κ ι : Type) (L : LineBundle A.left κ) (_ : Finite ι)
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
      L.picClass.pairing (b • x) y = L.picClass.pairing x (star b • y)),
    ∀ i : P.Φ s × Unit, IsIntegralLieVector U (Pi.single i (M.s_upper i.1))

/-- Any chart-free integral Lie presentation automatically yields an étale-chart presentation via
`exists_isAffineOpen_isEtaleChart_zero`. -/
theorem _root_.ERH.ThetaModel.HasIntegralLiePresentation.hasEtalePresentation
    {M : ERH.ThetaModel P s} (h : M.HasIntegralLiePresentation p) :
    M.HasEtalePresentation p := by
  obtain ⟨A, _, _, d, hsmooth, U, κ, ι, L, _, q, N, θ, χ, H, hΛ, hq, hemb, hpull, hpar, hχ, he,
    hclass, hlie⟩ := h
  obtain ⟨V_et, z, hV, hz, h₀⟩ := exists_isAffineOpen_isEtaleChart_zero hsmooth
  refine ⟨A, inferInstance, inferInstance, U, κ, ι, Fin d, L, inferInstance, inferInstance, q, N,
    θ, χ, H, hΛ, hq, hemb, hpull, hpar, hχ, he, hclass, V_et, hV, z, hz, h₀, fun i y ↦ ?_⟩
  obtain ⟨v, -, hv⟩ := hlie i
  rw [← hv V_et h₀ (z y)]
  exact (PointFn.ofSection (z y) _ v.left).snd.property

/-- One chart-free integral Lie presentation per `(s, p, ιₚ)` discharges
`P.HasStandardDataIntegrality (ERH.ThetaModel.sourceProfile M)` at `P.markedDiscrClearer` for every
nonzero level `δ : 𝓞 P.F` and every rank `n`. -/
theorem _root_.ERH.ThetaModel.hasStandardDataIntegrality_of_integralLiePresentations
    (M : ∀ s : ℕ, ERH.ThetaModel P s) (hVac : P.HasIntegralVacuum)
    (hpres : ∀ (s p : ℕ) [Fact p.Prime] [PadicPlace p], (M s).HasIntegralLiePresentation p) :
    P.HasStandardDataIntegrality (ERH.ThetaModel.sourceProfile M) :=
  ERH.ThetaModel.hasStandardDataIntegrality_of_etalePresentations M hVac
    (fun s p _ _ ↦ (hpres s p).hasEtalePresentation)

end Parameters

end ChartFree

end New
