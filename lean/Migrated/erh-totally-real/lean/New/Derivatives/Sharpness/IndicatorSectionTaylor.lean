import New.Derivatives.Sharpness.PhysicalIndicatorSpan
import New.Derivatives.Vacuum.MarkedSectionTaylor

/-!
# Reading the integral section matrix on the marked formal point

The finite restrictions of one integral point identify its values on every
section with the expansions used to construct the section matrix. The
complex reading then gives the Weil jet for a diagonal CM pullback.
-/

noncomputable section

namespace New.LevelPrimeJetImage

open CategoryTheory AlgebraicGeometry IntegralSectionJets JetModuleCriterion MarkedFrame
open NumberField Variety MvPowerSeries

variable {R S X I : Type} [CommRing R] [CommRing S] [Fintype X]
    {A : Over (Spec (CommRingCat.of R))}

/-- The value at a formal point equals the section expansion whenever its
finite restrictions are the given base-changed tower. This is one comparison
of scheme points for the whole linear system. -/
theorem sectionExpansion_map_eq_formalValue (L : LineBundle A.left I) (i : I)
    (t : (d : ℕ) → Over.mk (specMap (algebraMap R (JetRing X R d))) ⟶ A)
    (ht : ∀ d, LandsIn (t d).left (L.opens i)) (φ : R →+* S)
    (x : Spec (CommRingCat.of (MvPowerSeries X S)) ⟶ A.left) (hx : LandsIn x (L.opens i))
    (specialize : ∀ d, specMap (seriesOnJet d) ≫ x = specMap (changeBase φ d) ≫ (t d).left)
    (s : L.H0 R) :
    (sectionExpansion L i t s).map φ = s.val i _ x := by
  ext a
  let d := a.degree
  have reg := s.prop.1.1 i
  have h₁ := reg (CommRingCat.ofHom (seriesOnJet d)) x hx
  have h₂ := reg (CommRingCat.ofHom (changeBase φ d)) (t d).left (ht d)
  have eqn : seriesOnJet d (s.val i _ x) = changeBase φ d (sectionOnJet L i (t d) s) :=
    h₁.symm.trans ((congrArg (s.val i _) (specialize d)).trans h₂)
  have hc := congrArg (IntegralSectionJets.coeff (σ := X) a (le_refl d)) eqn
  rw [coeff_changeBase] at hc
  have hread := congrFun (jetRingCoeffs_seriesOnJet d (s.val i _ x)) ⟨a, le_rfl⟩
  exact (MvPowerSeries.coeff_map φ _ _).trans (hc.symm.trans hread)

/-- The complex and integral readings needed for section evaluation. Their
agreement is an equality of scheme morphisms on the prescribed parameters. -/
structure MarkedSectionPoints {X : Type} [Fintype X] {S : Scheme.{0}}
    (e : (X → ℂ) → (Spec (CommRingCat.of ℂ) ⟶ S)) (t : X → ℂ) {p : ℕ} [Fact p.Prime]
    [PadicPlace p] {T : X → MvPowerSeries X ℂ_[p]} (centered : ∀ i, constantCoeff (T i) = 0) where
  complexPoint : Spec (CommRingCat.of (MvPowerSeries X ℂ)) ⟶ S
  reads : ReadsMarkedGerms e t complexPoint
  integralPoint : Spec (CommRingCat.of (MvPowerSeries X (valRingCp p))) ⟶ S
  compare : specMap (MvPowerSeries.map (σ := X) ιₚ) ≫ complexPoint =
    specMap (coordinatePullback T centered) ≫ integralPoint

variable {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
    {O κ : Type} [CommRing O] [ValuativeArc O] [Algebra O ℂ_[p]]
    {A : Over (Spec (CommRingCat.of O))} [IsAbelianScheme A]
    (U : Uniformisation A (InfinitePlace E × n → ℂ))
    {L : LineBundle A.left κ} {χ : (InfinitePlace E × n → ℂ) → ℂ}
    {θ : (InfinitePlace E × n → ℂ) → κ → ℂ} {B : ThetaTori.LatticeForm U.lattice}

/-- The actual Weil jet in the finite section matrix. The geometric
comparison of marked points and the equality of theta functions on the
generic fibre work in all orders, including for sections vanishing at zero. -/
theorem markedJet_eq_sectionMatrix (W : Space E n 1) {v : 𝒮 W} (hv : v ∈ W.finitePart)
    (b t : InfinitePlace E → ℂ) (H : HasThetaCoords U.lattice (atGeneric U.expMap) L B χ θ)
    (s : L.H0 O) (i : κ) (hi : θ 0 i ≠ 0)
    {T : InfinitePlace E × n → MvPowerSeries (InfinitePlace E × n) ℂ_[p]}
    {centered : ∀ i, constantCoeff (T i) = 0}
    (M : MarkedSectionPoints (atGeneric U.expMap) (fun z ↦ t z.1) centered)
    (hc : LandsIn M.complexPoint (L.opens i)) (hr : LandsIn M.integralPoint (L.opens i))
    (tower : (d : ℕ) → Over.mk (specMap (algebraMap O (JetRing (InfinitePlace E × n) O d))) ⟶ A)
    (ht : ∀ d, LandsIn (tower d).left (L.opens i))
    (φ : O →+* valRingCp p) (scalars : ∀ a, algebraMap (valRingCp p) ℂ_[p] (φ a) = algebraMap O ℂ_[p] a)
    (specialize : ∀ d, specMap (seriesOnJet d) ≫ M.integralPoint =
      specMap (changeBase φ d) ≫ (tower d).left)
    (F : MvPowerSeries (InfinitePlace E × n) ℂ)
    (hF : ∀ w, alongLine w F = taylorAtZero (fun c : ℂ ↦ θ (c • ((fun z ↦ t z.1) * w)) i))
    (hsec : thetaEval H s = fun z ↦ Space.entireTheta v (fun y ↦ b y.1 * z y))
    (r : ℂ) (d : ℕ) :
    jetTrunc d ((r • W.jetSeriesPi (fun τ ↦ b τ * t τ) v).map ιₚ) =
      jetFrameMap (R := O) d ((ιₚ r : ℂ_[p]) • F.map ιₚ) centered
        (sectionExpansion L i tower s) := by
  have hjet := jetSeriesPi_eq_frame_mul_section_diagonal U W hv b t H s i hi M.complexPoint hc
    M.reads F hF ((thetaEval_eq_iff H s _).mp hsec i)
  have hval := sectionExpansion_map_eq_formalValue L i tower ht φ M.integralPoint hr specialize s
  have reg := s.prop.1.1 i
  have hcmp := (reg (CommRingCat.ofHom (MvPowerSeries.map (σ := InfinitePlace E × n) ιₚ))
    M.complexPoint hc).symm.trans ((congrArg (s.val i _) M.compare).trans
      (reg (CommRingCat.ofHom (coordinatePullback T centered)) M.integralPoint hr))
  rw [← hval] at hcmp
  change (s.val i _ M.complexPoint).map ιₚ =
    coordinatePullback T centered ((sectionExpansion L i tower s).map φ) at hcmp
  have sub (g : MvPowerSeries (InfinitePlace E × n) (valRingCp p)) :
      coordinatePullback T centered g = (seriesToCp g).subst T := by
    simp [coordinatePullback]
  rw [sub, seriesToCp, MvPowerSeries.map_map,
    show (valRingCp p).subtype.comp φ = algebraMap O ℂ_[p] from RingHom.ext scalars] at hcmp
  change _ = jetTrunc d (((ιₚ r : ℂ_[p]) • F.map ιₚ) *
    ((sectionExpansion L i tower s).map (algebraMap O ℂ_[p])).subst T)
  apply congrArg (jetTrunc d)
  rw [hjet, MvPowerSeries.smul_eq_C_mul, map_mul, map_mul, MvPowerSeries.map_C, hcmp,
    MvPowerSeries.smul_eq_C_mul, mul_assoc]

end New.LevelPrimeJetImage
