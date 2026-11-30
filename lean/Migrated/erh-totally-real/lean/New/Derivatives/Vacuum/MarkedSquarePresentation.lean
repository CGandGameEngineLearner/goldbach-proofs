import Lib.Shimura.Uniformisation.Square
import New.Derivatives.Vacuum.MarkedPhysicalEndpoint

/-!
# Single-Scheme Primitive Presentation for Native Marked Jet Integrality

Eliminates the auxiliary square abelian scheme `(T, [IsAbelianScheme T], V₂, x, y, hx, hy)` and
the `q⁻¹`-rescaling of `M₂` from `New.Parameters.norm_jet_rescale_of_primitive_presentation`
(`MarkedPhysicalEndpoint.lean:97`) for every totally real base field `k`:

1. `New.IsAbelianScheme.prod`: the fibre product `A ⊗ B` of two abelian schemes over `S` is an
   abelian scheme over `S`.
2. `New.Uniformisation.square`: any `U : Uniformisation A (X → ℂ)` on a projective abelian scheme
   `A` (`hemb : N.IsProjEmbedding A.hom`) induces a canonical product uniformisation
   `U.square hemb : Uniformisation (A ⊗ A) (Fin 2 × X → ℂ)` satisfying
   `(U.square hemb).expMap z ≫ fst A A = U.expMap (fun j ↦ z (0, j))` and
   `(U.square hemb).expMap z ≫ snd A A = U.expMap (fun j ↦ z (1, j))`.
3. `New.MarkedFrame.MatchedFormalPoint.rescaleUnit`: rescaling a `MatchedFormalPoint` by any
   `p`-integral complex scalar `c` (`‖ιₚ c‖ ≤ 1`) produces a `MatchedFormalPoint` at `c * t`
   preserving `CenteredAtIdentity` on both formal points (removing the `(q : ℂ)⁻¹`-dependence on
   `M₂` whenever `p.Coprime q`).
4. `New.Parameters.norm_jet_rescale_of_single_scheme_presentation` and
   `ERH.ThetaModel.hasStandardDataIntegrality_of_singleSchemePresentations`: construct
   `P.HasStandardDataIntegrality (ERH.ThetaModel.sourceProfile M)` directly from ONE
   `δ`-independent single-scheme presentation per `(s, p, ιₚ)`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory NumberField MvPowerSeries Filter
open scoped Topology

namespace New

namespace MarkedFrame

section RescaleMatchedFormalPoint

variable {X Y : Type} [Fintype X] [Fintype Y] {S : Scheme.{0}}
  {e : (X → ℂ) → (Spec (CommRingCat.of ℂ) ⟶ S)} {t : X → ℂ}
  {p : ℕ} [Fact p.Prime] [PadicPlace p]

omit [Fintype X] in
private lemma constantCoeff_rescale_eq {R : Type} [CommRing R] (a : X → R)
    (f : MvPowerSeries X R) :
    constantCoeff (MvPowerSeries.rescale a f) = constantCoeff f := by
  rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale,
    Finsupp.prod_zero_index, one_mul]

omit [Fintype X] in
private lemma specMap_rescale_closedPoint (c : ℂ) :
    (specMap (MvPowerSeries.rescale (fun _ : X ↦ c)))
      (IsLocalRing.closedPoint (MvPowerSeries X ℂ)) =
      IsLocalRing.closedPoint (MvPowerSeries X ℂ) := by
  have hloc : IsLocalHom (MvPowerSeries.rescale (fun _ : X ↦ c)) := by
    refine ⟨fun f hf ↦ ?_⟩
    rw [MvPowerSeries.isUnit_iff_constantCoeff] at hf ⊢
    rwa [constantCoeff_rescale_eq] at hf
  apply PrimeSpectrum.ext
  change Ideal.comap (MvPowerSeries.rescale (fun _ : X ↦ c)) (IsLocalRing.maximalIdeal _) =
    IsLocalRing.maximalIdeal _
  exact ((IsLocalRing.local_hom_tfae (MvPowerSeries.rescale (fun _ : X ↦ c))).out 1 5).mp hloc

private lemma pull_rescale_comm {R I : Type} [CommRing R] [Fintype I]
    (a : I → X → R) (c : R) (f : MvPowerSeries X R) :
    pull a (MvPowerSeries.rescale (fun _ : X ↦ c) f) =
      MvPowerSeries.rescale (fun _ : I × X ↦ c) (pull a f) := by
  have ha : HasSubst (fun x : X ↦ ∑ t : I, a t x • (MvPowerSeries.X (t, x) : MvPowerSeries (I × X) R)) :=
    hasSubst_of_constantCoeff_zero (by simp)
  simp only [pull, substAlgHom_apply, rescale_eq_subst]
  rw [subst_comp_subst_apply (HasSubst.smul_X _) ha,
    subst_comp_subst_apply ha (HasSubst.smul_X _)]
  congr 1
  funext x
  rw [Pi.smul_apply', subst_smul ha, subst_X ha, ← coe_substAlgHom (HasSubst.smul_X _),
    map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [coe_substAlgHom, subst_smul (HasSubst.smul_X _), subst_X (HasSubst.smul_X _),
    Pi.smul_apply', smul_smul, smul_smul, mul_comm]

/-- Rescaling the formal Lie coordinates of a `MatchedFormalPoint` by any `p`-integral complex
scalar `c` (`‖ιₚ c‖ ≤ 1`) produces a `MatchedFormalPoint` at `fun x ↦ c * t x` with the exact
same integral formal point and formal group law. -/
noncomputable def MatchedFormalPoint.rescaleUnit (M : MatchedFormalPoint e t p Y)
    (c : ℂ) (hc : ‖ιₚ c‖ ≤ 1) :
    MatchedFormalPoint e (fun x ↦ c * t x) p Y where
  complexPoint := specMap (MvPowerSeries.rescale (fun _ : X ↦ c)) ≫ M.complexPoint
  reads := by
    intro U g hg h0 hcp v
    have hcp' : LandsIn M.complexPoint U := by
      refine ((IsLocalRing.closedPoint_mem_iff (M.complexPoint ⁻¹ᵁ U)).1 ?_).ge
      change M.complexPoint (IsLocalRing.closedPoint _) ∈ U
      rw [← specMap_rescale_closedPoint (X := X) c]
      exact hcp (show IsLocalRing.closedPoint _ ∈ (⊤ : (Spec _).Opens) from trivial)
    have h_base : g _ (specMap (MvPowerSeries.rescale (fun _ : X ↦ c)) ≫ M.complexPoint) =
        MvPowerSeries.rescale (fun _ : X ↦ c) (g _ M.complexPoint) :=
      hg (CommRingCat.ofHom (MvPowerSeries.rescale (fun _ : X ↦ c))) M.complexPoint hcp'
    rw [h_base]
    have h_along : alongLine v (MvPowerSeries.rescale (fun _ : X ↦ c) (g _ M.complexPoint)) =
        alongLine (c • v) (g _ M.complexPoint) := by
      have hv : HasSubst (fun x : X ↦ linearSeries (fun _ : Unit ↦ v x)) :=
        hasSubst_of_constantCoeff_zero fun _ ↦ by simp [linearSeries]
      rw [alongLine_eq_subst, alongLine_eq_subst, rescale_eq_subst,
        subst_comp_subst_apply (HasSubst.smul_X _) hv]
      congr 1
      funext x
      rw [Pi.smul_apply', subst_smul hv, subst_X hv]
      simp only [linearSeries, Finset.smul_sum, smul_smul, Pi.smul_apply, smul_eq_mul]
    rw [h_along, M.reads g hg h0 hcp' (c • v)]
    congr 1
    funext z
    congr 2
    funext x
    simp [mul_comm, mul_left_comm]
  integralPoint := M.integralPoint
  param y := MvPowerSeries.rescale (fun _ : X ↦ ιₚ c) (M.param y)
  centered y := by rw [constantCoeff_rescale_eq, M.centered y]
  law := M.law
  addition y := by
    rw [pull_rescale_comm, M.addition y]
    have h_block : HasSubst (block M.param) :=
      hasSubst_of_constantCoeff_zero fun v ↦ by simp [block, origin_pull, M.centered]
    have h_res_subst : MvPowerSeries.rescale (fun _ : Fin 2 × X ↦ ιₚ c)
        ((seriesToCp (M.law y)).subst (block M.param)) =
        (seriesToCp (M.law y)).subst (fun v ↦ MvPowerSeries.rescale (fun _ : Fin 2 × X ↦ ιₚ c) (block M.param v)) := by
      rw [rescale_eq_subst, subst_comp_subst_apply h_block (HasSubst.smul_X _)]
      congr 1
      funext v
      exact (rescale_eq_subst _ _).symm
    rw [h_res_subst]
    congr 1
    funext ⟨b, y'⟩
    simp only [block]
    exact (pull_rescale_comm _ _ _).symm
  tangent i y := by
    have h_eq : constantCoeff (pderiv i (MvPowerSeries.rescale (fun _ : X ↦ ιₚ c) (M.param y))) =
        ιₚ c * constantCoeff (pderiv i (M.param y)) := by
      rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply,
        coeff_pderiv, coeff_pderiv, coeff_rescale, zero_add,
        Finsupp.prod_single_index (h := fun _ m ↦ ιₚ c ^ m) (pow_zero _), pow_one, mul_assoc]
    rw [h_eq, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (M.tangent i y)
  compare := by
    have h1 : (MvPowerSeries.map (σ := X) ιₚ).comp (MvPowerSeries.rescale (fun _ : X ↦ c)) =
        (MvPowerSeries.rescale (fun _ : X ↦ ιₚ c)).comp (MvPowerSeries.map (σ := X) ιₚ) := by
      ext f α
      simp [MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_map, Finsupp.prod, map_prod]
    have h2 : coordinatePullback (fun y ↦ MvPowerSeries.rescale (fun _ : X ↦ ιₚ c) (M.param y))
          (fun y ↦ by rw [constantCoeff_rescale_eq, M.centered y]) =
        (MvPowerSeries.rescale (fun _ : X ↦ ιₚ c)).comp (coordinatePullback M.param M.centered) := by
      refine RingHom.ext fun f ↦ ?_
      simp only [coordinatePullback, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        substAlgHom_apply]
      rw [rescale_eq_subst,
        subst_comp_subst_apply (hasSubst_of_constantCoeff_zero M.centered) (HasSubst.smul_X _)]
      congr 1
      funext y
      exact rescale_eq_subst _ _
    rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h1,
      CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, M.compare,
      ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← h2]

theorem CenteredAtIdentity.rescaleUnit {O : Type} [CommRing O] {A : Over (Spec ⟨O⟩)}
    [IsAbelianScheme A] {e : (X → ℂ) → (Spec (CommRingCat.of ℂ) ⟶ A.left)} {t : X → ℂ}
    {M : MatchedFormalPoint e t p Y} (hc : CenteredAtIdentity M.complexPoint)
    (c : ℂ) (hc_norm : ‖ιₚ c‖ ≤ 1) :
    CenteredAtIdentity (M.rescaleUnit c hc_norm).complexPoint := by
  change M.complexPoint ((specMap (MvPowerSeries.rescale (fun _ : X ↦ c)))
    (IsLocalRing.closedPoint (MvPowerSeries X ℂ))) ∈ _
  rw [specMap_rescale_closedPoint]
  exact hc

end RescaleMatchedFormalPoint

end MarkedFrame

namespace Parameters

open MarkedFrame Variety Space

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : Parameters k}
  {s p : ℕ} [Fact p.Prime] [PadicPlace p]

/-- **Single-scheme primitive presentation for native marked jet integrality:**
eliminates all 8 square-scheme & `q⁻¹`-rescaling hypotheses
`(T, [IsAbelianScheme T], V₂, x, y, hx, hy, (q : ℂ)⁻¹)` from
`MarkedPhysicalEndpoint.norm_jet_rescale_of_primitive_presentation`, requiring only a single
integral CM abelian scheme `A` with uniformisation `U`, tame projective line `N`, matched formal
point `M₁` on `A`, and an unrescaled (`q`-independent!) matched formal point `M₂` on `A ⊗ A`. -/
theorem norm_jet_rescale_of_single_scheme_presentation
    {A : Over (Spec (CommRingCat.of (embValRing (p := p))))} [IsAbelianScheme A]
    [ModuleObj (𝓞 (P.E s)) A] {U : Uniformisation A (P.Φ s × Unit → ℂ)}
    {κ ι Y Y₂ : Type} {L : LineBundle A.left κ} [Finite ι] [Fintype Y] [Fintype Y₂] {q : ℕ}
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
    (hc : CenteredAtIdentity M₁.complexPoint) (hi : CenteredAtIdentity M₁.integralPoint)
    (M₂ : MatchedFormalPoint (atGeneric (U.square hemb).expMap) (fun j ↦ M.s_upper j.2.1) p Y₂)
    (hc₂ : @CenteredAtIdentity _ _ (A ⊗ A) (IsAbelianScheme.prod (A := A) (B := A)) _ _ _ M₂.complexPoint)
    (hi₂ : @CenteredAtIdentity _ _ (A ⊗ A) (IsAbelianScheme.prod (A := A) (B := A)) _ _ _ M₂.integralPoint)
    {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} {V : Space (P.E s) n ε} [V.IsStd]
    {δ : 𝓞 P.F} (hδ : δ ≠ 0)
    {f : 𝒮 V} (hf : f ∈ standardData (p := p) V (algebraMap (𝓞 P.F) (𝓞 (P.E s)) δ))
    (Q : MvPolynomial (P.Φ s × n) embValRing) :
    ‖jet ℂ_[p] (Q.map (ιₚ.comp embValRing.subtype))
      (rescale (fun _ : P.Φ s × n ↦ (P.markedDiscrClearer : ℂ_[p]))
        ((V.jetSeriesPi (fun τ ↦ Φ τ (star (algebraMap P.F (P.E s) (δ : P.F))) *
          M.s_upper τ) f).map ιₚ))‖ ≤ 1 := by
  let : IsAbelianScheme (A ⊗ A) := IsAbelianScheme.prod (A := A) (B := A)
  have hq_inv : ‖ιₚ ((q : ℂ)⁻¹)‖ ≤ 1 := by
    rw [map_inv₀, map_natCast, norm_inv, hq.norm_natCast_eq_one ℂ_[p], inv_one]
  exact norm_jet_rescale_of_primitive_presentation M hVac H hΛ hq hemb hpull hpar hχ he hclass
    M₁ hc hi (M₂.rescaleUnit (q : ℂ)⁻¹ hq_inv) (hc₂.rescaleUnit (q : ℂ)⁻¹ hq_inv) hi₂
    (fst A A) (snd A A) (U.square_expMap_fst hemb) (U.square_expMap_snd hemb) hδ hf Q

/-- A single `δ`-independent pointed integral CM abelian scheme presentation at `(s, p, ιₚ)`
supplying `P.HasStandardDataIntegrality` at `P.markedDiscrClearer` for every nonzero level
`δ : 𝓞 P.F` and every rank `n`. -/
def _root_.ERH.ThetaModel.HasSingleSchemePresentation (M : ERH.ThetaModel P s)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] : Prop :=
  ∃ (A : Over (Spec (CommRingCat.of (embValRing (p := p)))))
    (_ : IsAbelianScheme A) (_ : ModuleObj (𝓞 (P.E s)) A)
    (U : Uniformisation A (P.Φ s × Unit → ℂ))
    (κ ι Y Y₂ : Type) (L : LineBundle A.left κ) (_ : Finite ι) (_ : Fintype Y) (_ : Fintype Y₂)
    (q : ℕ) (N : LineBundle A.left ι) (θ : (P.Φ s × Unit → ℂ) → ι → ℂ)
    (χ : (P.Φ s × Unit → ℂ) → ℂ)
    (_ : HasThetaCoords U.lattice (atGeneric U.expMap) N
      (pullForm (q • ContinuousLinearMap.id ℂ _) (fockForm _)) χ θ)
    (_ : U.lattice = realLattice (P.E s) Unit) (_ : p.Coprime q)
    (hemb : N.IsProjEmbedding A.hom)
    (_ : N.picClass = (L.pull (q • 𝟙 A).left).picClass)
    (_ : L.picClass.ParallelogramLaw)
    (_ : ∀ γ ∈ idealLattice (P.E s) Unit,
      χ (realImage γ) = (stdLattice.semichar (finiteImage (q • γ)))⁻¹)
    (_ : ∀ (b : 𝓞 (P.E s)) z, U.expMap (cmActionFock (P.E s) Unit b z) = b • U.expMap z)
    (_ : ∀ {B : Over (Spec (CommRingCat.of (embValRing (p := p))))} (b : 𝓞 (P.E s)) (x y : B ⟶ A),
      L.picClass.pairing (b • x) y = L.picClass.pairing x (star b • y))
    (M₁ : MatchedFormalPoint (atGeneric U.expMap) (fun j ↦ M.s_upper j.1) p Y)
    (_ : CenteredAtIdentity M₁.complexPoint) (_ : CenteredAtIdentity M₁.integralPoint)
    (M₂ : MatchedFormalPoint (atGeneric (U.square hemb).expMap) (fun j ↦ M.s_upper j.2.1) p Y₂),
    @CenteredAtIdentity _ _ (A ⊗ A) (IsAbelianScheme.prod (A := A) (B := A)) _ _ _ M₂.complexPoint ∧
      @CenteredAtIdentity _ _ (A ⊗ A) (IsAbelianScheme.prod (A := A) (B := A)) _ _ _ M₂.integralPoint

/-- One `δ`-independent single-scheme presentation per `(s, p, ιₚ)` discharges
`P.HasStandardDataIntegrality (ERH.ThetaModel.sourceProfile M)` at `P.markedDiscrClearer`
for every nonzero level `δ : 𝓞 P.F` and every rank `n`. -/
theorem _root_.ERH.ThetaModel.hasStandardDataIntegrality_of_singleSchemePresentations
    (M : ∀ s : ℕ, ERH.ThetaModel P s) (hVac : P.HasIntegralVacuum)
    (hpres : ∀ (s p : ℕ) [Fact p.Prime] [PadicPlace p], (M s).HasSingleSchemePresentation p) :
    P.HasStandardDataIntegrality (ERH.ThetaModel.sourceProfile M) := by
  refine ⟨fun {s n _ _ ε V _ p _ _ δ} hδ {f} hf Q ↦ ?_⟩
  obtain ⟨A, _, _, U, κ, ι, Y, Y₂, L, _, _, _, q, N, θ, χ, H, hΛ, hq, hemb, hpull, hpar, hχ, he,
    hclass, M₁, hc, hi, M₂, hc₂, hi₂⟩ := hpres s p
  exact norm_jet_rescale_of_single_scheme_presentation (M s) hVac H hΛ hq hemb hpull hpar hχ he
    hclass M₁ hc hi M₂ hc₂ hi₂ hδ hf Q

end Parameters

end New
