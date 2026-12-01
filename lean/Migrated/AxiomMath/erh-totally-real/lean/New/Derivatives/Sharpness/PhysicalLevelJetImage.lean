import New.Derivatives.Sharpness.DescendedWeightBasis
import New.Derivatives.Sharpness.SpecialFiberQuotientJets

/-!
# Exact finite jets of sections in the split level chart

The marked infinitesimal point and the Fourier sections determine the integral
columns. Descent of the line in the Picard group compares their reductions to
the sections of the quotient. The same tower reads the generic columns in any
specified frame.
-/

noncomputable section

namespace New.LevelPrimeJetImage

open AlgebraicGeometry CategoryTheory IntegralSectionJets JetModuleCriterion Module Variety
open IsLocalRing (ResidueField residue)

variable (R σ P C B : Type) [Fintype σ] [DecidableEq σ] [CommRing R] [IsLocalRing R] [CommGroup P] [Fintype P]
  [CommGroup C] [Fintype C] [Fintype B] (n D : ℕ)

/-- The level line, its reduced weight basis and the quotient on a single
jet tower. The geometric inputs involve sections and changes of line bundle. -/
structure LevelSectionChart where
  A : Over (Spec (CommRingCat.of R))
  fiber : Over (Spec (CommRingCat.of (ResidueField R)))
  Q : Over (Spec (CommRingCat.of (ResidueField R)))
  inclusion : fiber.left ⟶ A.left
  cart : IsPullback inclusion fiber.hom A.hom (specMap (residue R))
  q : fiber ⟶ Q
  I : Type
  J : Type
  L : LineBundle A.left I
  M : LineBundle Q.left J
  i : I
  j : J
  tower : (d : ℕ) → Over.mk (specMap (algebraMap R (JetRing σ R d))) ⟶ A
  step : ∀ d, specMap (Ideal.Quotient.factorPowSucc (MvPolynomial.idealOfVars σ R) (d+1)) ≫
    (tower (d+1)).left = (tower d).left
  atLevel : LandsIn (tower 0).left (L.opens i)
  atQuotient : LandsIn (quotientJetTower inclusion cart q tower 0).left (M.opens j)
  weight : ((P × C) × B) → L.H0 R
  basis : Basis ((P × C) × B) (ResidueField R) ((L.pull inclusion).H0 (ResidueField R))
  reduction : ∀ w, basis w = pullSections (residue R) cart.w rfl (weight w)
  descent : (L.pull inclusion).picClass = ((M.pow n).pull q.left).picClass
  fiberAdd : AddObj fiber
  constants : HasConstFunctions fiber.hom
  deck : P → (fiber ⟶ fiber)
  deck_one : deck 1 = 𝟙 fiber
  deck_mul : ∀ a b, deck (a*b) = deck a ≫ deck b
  overQuotient : ∀ a, deck a ≫ q = q
  action : P →* Module.End (ResidueField R) ((L.pull inclusion).H0 (ResidueField R))
  lift : ∀ a, IsSectionLift (L.pull inclusion) (L.pull inclusion) (deck a).left (action a)
  perm : ∀ h a x v, action h (basis ((a,x),v)) = basis ((h*a,x),v)
  cubeUnit : (M.pow 3).H0 (ResidueField R)
  cube : σ → (M.pow 3).H0 (ResidueField R)
  rest : (M.pow (n-3*D)).H0 (ResidueField R)
  cubeCoords :
    let t := quotientJetTower inclusion cart q tower
    let expand := fun m ↦ sectionExpansion (M.pow m) (fun _ ↦ j) t
    let v₀ := expand 3 cubeUnit
    let v := fun z ↦ expand 3 (cube z)
    MvPowerSeries.constantCoeff v₀ ≠ 0 ∧ (∀ z, MvPowerSeries.constantCoeff (v z) = 0) ∧
      IsUnit (Matrix.of fun z y ↦ MvPowerSeries.coeff (Finsupp.single y 1) (v z * v₀⁻¹)).det ∧
      MvPowerSeries.constantCoeff (expand _ rest) ≠ 0

variable {R σ P C B n D}
  [DecidableEq B] [DecidableEq C]
  {Ξₚ Ξ : Type} [Nonempty Ξₚ] [Fintype Ξ]
  (G : LevelSectionChart R σ P C B n D)
  {p : ℕ} [Fact p.Prime] [CharP (ResidueField R) p]

/-- The integral matrix has a unit minor, and the jets of its cleared sections
in the given generic frame span precisely the scalar multiple of that frame
lattice after extension of scalars. -/
theorem LevelSectionChart.exactImage {S K : Type} [CommRing S] [CommRing K] [Algebra R K]
    [Algebra S K] (φ : R →+* S) (hφ : ∀ r, algebraMap S K (φ r) = algebraMap R K r)
    (hn : 3*D ≤ n) (hP : ∀ a : P, ∃ m : ℕ, a^(p^m) = 1) (hC : ¬ p ∣ Fintype.card C)
    (u : Rˣ) (χₚ : Ξₚ → P →* Rˣ) (χ : Ξ → C →* Rˣ)
    (orth : ∀ x y : C, ∑ ξ : Ξ, (χ ξ x : R) * (((χ ξ y)⁻¹ : Rˣ) : R) =
      if x = y then (Fintype.card C : R) else 0)
    (f : MvPowerSeries σ K) {T : σ → MvPowerSeries σ K}
    (hT : ∀ z, MvPowerSeries.constantCoeff (T z) = 0) (c : K) :
    let read := (jetFrameMap (R := R) D f hT).comp (sectionExpansion G.L G.i G.tower)
    let Ijet := fun t ↦ c • read (clearedWeightSection G.L G.weight u χₚ χ t)
    let U := physicalJetMatrix G.L G.i (G.tower D) G.weight u χₚ χ
    ∃ col : JetIdx σ D → ((Ξₚ × Ξ) × B), IsUnit (U.submatrix id col).det ∧
      Submodule.span S (Set.range Ijet) =
        (jetFrameLattice (R := S) D f hT).map ((LinearMap.lsmul K _ c).restrictScalars S) := by
  classical
  intro read Ijet U
  let _ := G.fiberAdd
  obtain ⟨b, E, frame, hframe, hb, perm⟩ := exists_descendedWeightBasis
    (G.L.pull G.inclusion) (G.M.pow n) G.q G.deck G.deck_one G.deck_mul G.overQuotient
    G.constants p hP G.descent G.basis G.action G.lift G.perm
  have inside := landsIn_jetTower (fun j ↦ (G.tower j).left) G.step _ G.atLevel
  let t := quotientJetTower G.inclusion G.cart G.q G.tower
  have trans := quotientJetTower_step G.inclusion G.cart G.q G.tower G.step
  have insideQ := landsIn_jetTower (fun j ↦ (t j).left) trans _ G.atQuotient
  let expand := fun m ↦ sectionExpansion (G.M.pow m) (fun _ ↦ G.j) t
  let v₀ := expand 3 G.cubeUnit
  let v := v₀⁻¹
  obtain ⟨h₀, hs, hJ, hh⟩ := G.cubeCoords
  have hv : v₀*v = 1 := MvPowerSeries.mul_inv_cancel _ h₀
  obtain ⟨inv, hi, hinv⟩ := exists_left_subst_of_unit_linearPart (fun z ↦ expand 3 (G.cube z) * v)
    (fun z ↦ by rw [map_mul, show MvPowerSeries.constantCoeff (expand 3 (G.cube z)) = 0 from hs z,
                 zero_mul]) hJ
  have quot := physicalJetMatrix_hev_quot G.inclusion G.cart G.L G.i G.weight G.q G.tower G.step
    G.M G.j hn (inside D) G.atQuotient b E.toLinearMap frame hframe
    (fun w ↦ (hb w).trans (G.reduction w)) G.deck G.overQuotient perm
    G.cubeUnit G.cube G.rest h₀ hs ⟨v, inv, hv, hi, hinv⟩ hh
  have hU (l) : Ijet l = c • ∑ a : JetIdx σ D, U a l • jetFrameBasis D f T a := by
    apply congrArg (c • ·)
    change jetFrameMap D f hT (sectionExpansion G.L G.i G.tower (clearedWeightSection G.L G.weight u χₚ χ l)) = _
    rw [jetFrameMap_eq_sum_basis]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    exact congrArg (fun r : R ↦ r • jetFrameBasis D f T a)
      (congrFun (jetTrunc_sectionExpansion G.L G.i G.tower inside G.step D _) a)
  obtain ⟨col, hu, _, him, _⟩ := levelPrime_smallJet_exact_general φ hφ hn hP hC u χₚ χ orth
    (quotientGerms G.M G.j t) (quotientGerms_one G.M G.j t insideQ trans)
    (quotientGerms_mul G.M G.j t insideQ trans)
    ⟨G.cubeUnit, rfl⟩ h₀ (fun z ↦ ⟨G.cube z, rfl⟩) hs hv hi hinv ⟨G.rest, rfl⟩ hh
    hT c Ijet U hU (specialFiberJetEval G.L G.i (G.tower D) G.weight)
    (physicalJetMatrix_hev_ind G.L G.i (G.tower D) G.weight u χₚ χ (inside D)) quot
  exact ⟨col, hu, him⟩

end New.LevelPrimeJetImage
