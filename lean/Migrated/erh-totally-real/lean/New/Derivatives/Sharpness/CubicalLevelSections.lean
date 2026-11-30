import New.Derivatives.Sharpness.PhysicalLevelJetImage
import New.Derivatives.Vacuum.SpecialFibreThetaAction

/-! # Finite level sections on the integral cubical host -/

noncomputable section

namespace ERH.VacuumDescent.CubicalFibreModel

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField New

variable {K : Type} [Field K] (σ : K →+* ℂ)
  (host : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K))))
  (p : ℕ) [Fact p.Prime] [PadicPlace p]

/-- Integral cubical host over the valuation ring of the selected complex embedding. -/
abbrev placeModel := (Over.pullback (integralBase σ p)).obj host.group

/-- The local line of the prescribed physical tensor degree. -/
abbrev placeLine (N : ℕ) := (host.line.pow N).pull (pullback.fst host.group.hom (integralBase σ p))

/-- View the cubical model's geometric special fibre over its valuation-ring model. -/
def fibreToPlace : (specialFibre σ host p).left ⟶ (placeModel σ host p).left :=
  pullback.lift (fibreMap σ host p)
    ((specialFibre σ host p).hom ≫ specMap (IsLocalRing.residue embValRing))
    (by simpa [fibreMap, specialFibre, residueBase] using
      pullback.condition (f := host.group.hom) (g := residueBase σ p))

theorem fibreToPlace_isPullback :
    IsPullback (fibreToPlace σ host p) (specialFibre σ host p).hom
      (placeModel σ host p).hom (specMap (IsLocalRing.residue embValRing)) := by
  apply IsPullback.of_right (h₁₂ := pullback.fst host.group.hom (integralBase σ p))
    (h₂₂ := integralBase σ p)
  · simpa [fibreToPlace, fibreMap, residueBase, specialFibre] using
      IsPullback.of_hasPullback host.group.hom (residueBase σ p)
  · exact pullback.lift_snd _ _ _
  · exact IsPullback.of_hasPullback _ _

theorem placeLine_specialFibre (N : ℕ) :
    (placeLine σ host p N).pull (fibreToPlace σ host p) = fibrePower σ host p N := by
  rw [placeLine, ← LineBundle.pull_comp, fibreToPlace, pullback.lift_fst]
  exact LineBundle.pull_pi ..

/-- Characteristic of the geometric residue field at the chosen embedding. -/
theorem charP_placeResidue : CharP (IsLocalRing.ResidueField (embValRing (p := p))) p := by
  apply (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2
  rw [← map_natCast (IsLocalRing.residue embValRing), IsLocalRing.residue_eq_zero_iff,
    Valuation.mem_maximalIdeal_iff]
  change ‖ιₚ (p : ℂ)‖ < 1
  simpa using norm_p_lt_one

end ERH.VacuumDescent.CubicalFibreModel

namespace New.LevelPrimeJetImage

open CategoryTheory AlgebraicGeometry IntegralSectionJets JetModuleCriterion Module
open IsLocalRing (ResidueField residue)

/-- Evaluation of the cube on the first infinitesimal neighbourhood, and a square
section nonzero at the origin, suffice for every residual power at least two. -/
theorem quotientSections_of_firstJet {σ κ : Type} [Fintype σ] [DecidableEq σ] [Field κ]
    {Q : Over (Spec (CommRingCat.of κ))} {ι : Type} (M : LineBundle Q.left ι) (i : ι)
    (t : (d : ℕ) → Over.mk (specMap (algebraMap κ (JetRing σ κ d))) ⟶ Q)
    (inside : ∀ d, LandsIn (t d).left (M.opens i))
    (step : ∀ d, specMap (Ideal.Quotient.factorPowSucc (MvPolynomial.idealOfVars σ κ) (d+1)) ≫
      (t (d+1)).left = (t d).left)
    (cube : Function.Surjective (sectionOnJet (M.pow 3) (fun _ ↦ i) (t 1)))
    (square : (M.pow 2).H0 κ)
    (nonzero : MvPowerSeries.constantCoeff (sectionExpansion (M.pow 2) (fun _ ↦ i) t square) ≠ 0)
    {r : ℕ} (hr : 2 ≤ r) :
    let expand := fun m ↦ sectionExpansion (M.pow m) (fun _ ↦ i) t
    ∃ (s₀ : (M.pow 3).H0 κ) (s : σ → (M.pow 3).H0 κ) (sᵣ : (M.pow r).H0 κ), MvPowerSeries.constantCoeff (expand 3 s₀) ≠ 0 ∧
      (∀ j, MvPowerSeries.constantCoeff (expand 3 (s j)) = 0) ∧
      IsUnit (Matrix.of fun a b : σ ↦ MvPowerSeries.coeff (Finsupp.single b 1)
        (expand 3 (s a) * (expand 3 s₀)⁻¹)).det ∧
      MvPowerSeries.constantCoeff (expand r sᵣ) ≠ 0 := by
  classical
  intro expand
  have within (d) : LandsIn (t d).left ((M.pow 3).opens fun _ ↦ i) :=
    (landsIn_iInf _).2 fun _ ↦ inside d
  have realize (v : MvPowerSeries σ κ) :
      ∃ s, jetTrunc 1 (expand 3 s) = jetTrunc 1 v := by
    obtain ⟨s, hs⟩ := cube (seriesOnJet 1 v)
    exact ⟨s, (jetTrunc_sectionExpansion _ _ t within step 1 s).trans
      ((congrArg _ hs).trans (jetRingCoeffs_seriesOnJet 1 v))⟩
  obtain ⟨s₀, h₀⟩ := realize 1
  choose s hs using fun j : σ ↦ realize (MvPowerSeries.X j)
  have c₀ : MvPowerSeries.constantCoeff (expand 3 s₀) = 1 := by
    simpa [MvPowerSeries.coeff_zero_eq_constantCoeff] using congrFun h₀ ⟨0, by simp⟩
  have cj (j) : MvPowerSeries.constantCoeff (expand 3 (s j)) = 0 := by
    simpa [MvPowerSeries.coeff_zero_eq_constantCoeff] using congrFun (hs j) ⟨0, by simp⟩
  let u := (expand 3 s₀)⁻¹
  have hu : expand 3 s₀ * u = 1 := MvPowerSeries.mul_inv_cancel _ (c₀ ▸ one_ne_zero)
  have ujet : jetTrunc 1 u = jetTrunc 1 1 := by
    calc
      _ = jetTrunc 1 (u * 1) := by rw [mul_one]
      _ = jetTrunc 1 (u * expand 3 s₀) :=
        jetTrunc_mul_eq_of_coeff_eq 1 _ _ _ fun a ha ↦ (congrFun h₀ ⟨a, ha⟩).symm
      _ = _ := by rw [mul_comm, hu]
  let T := fun j ↦ expand 3 (s j) * u
  have Tjet (j) : jetTrunc 1 (T j) = jetTrunc 1 (MvPowerSeries.X j) := by
    calc
      _ = jetTrunc 1 (expand 3 (s j) * 1) :=
        jetTrunc_mul_eq_of_coeff_eq 1 _ _ _ fun a ha ↦ congrFun ujet ⟨a, ha⟩
      _ = _ := by rw [mul_one, hs]
  have hJ : (Matrix.of fun a b : σ ↦ MvPowerSeries.coeff (Finsupp.single b 1) (T a)) = 1 := by
    ext a b
    rw [Matrix.of_apply, Matrix.one_apply]
    have val := congrFun (Tjet a) ⟨Finsupp.single b 1, by simp⟩
    simpa [MvPowerSeries.coeff_X, Finsupp.single_left_inj (one_ne_zero : (1:ℕ) ≠ 0), eq_comm] using val
  let Good (m : ℕ) := ∃ v ∈ quotientGerms M i t m, MvPowerSeries.constantCoeff v ≠ 0
  have sq : Good 2 := ⟨_, ⟨square, rfl⟩, nonzero⟩
  have cb : Good 3 := ⟨_, ⟨s₀, rfl⟩, c₀ ▸ one_ne_zero⟩
  have addTwo {m} (hm : Good m) : Good (m + 2) := by
    obtain ⟨v, hv, hnv⟩ := hm
    obtain ⟨w, hw, hnw⟩ := sq
    exact ⟨v*w, quotientGerms_mul M i t inside step hv hw, by simpa using mul_ne_zero hnv hnw⟩
  have good (m : ℕ) : Good (m+2) := by
    induction m using Nat.twoStepInduction with
    | zero => exact sq
    | one => exact cb
    | more m ih _ => exact addTwo ih
  obtain ⟨_, ⟨sᵣ, rfl⟩, hᵣ⟩ := Nat.sub_add_cancel hr ▸ good (r-2)
  exact ⟨s₀, s, sᵣ, c₀ ▸ one_ne_zero, cj, by rw [hJ]; simp, hᵣ⟩

open CategoryTheory.Limits
open scoped MonoidalCategory

/-- A nonzero section of the quotient line generates its square at the augmented
origin. The value is transported to the actual chart of the jet tower. -/
private theorem squareSection_at_augmented_origin {σ k : Type} [Fintype σ] [Field k] [IsAlgClosed k]
    {Q : Over (Spec (CommRingCat.of k))} [IsAbelianScheme Q] {J : Type}
    (M : LineBundle Q.left J) (i : J)
    (t : (d : ℕ) → Over.mk (specMap (algebraMap k (JetRing σ k d))) ⟶ Q)
    (atLine : LandsIn (t 0).left (M.opens i))
    (origin : specMap (augment σ k 0) ≫ (t 0).left = (0 : 𝟙_ _ ⟶ Q).left)
    (law : M.picClass.ParallelogramLaw) (s : M.H0 k)
    {x : Spec (CommRingCat.of k) ⟶ Q.left} {j : J} (hx : LandsIn x (M.opens j))
    (hs : s.val j _ x ≠ 0) :
    ∃ w : (M.pow 2).H0 k, MvPowerSeries.constantCoeff
      (sectionExpansion (M.pow 2) (fun _ ↦ i) t w) ≠ 0 := by
  obtain ⟨j', hj', w, hw⟩ :=
    ERH.VacuumDescent.CubicalFibreModel.exists_powerSection_ne_zero_at_origin M law s.prop.1 hx hs
      (by decide : (1 : ℕ) ≠ 0)
  let N := M.pow 2
  let I : Fin 2 → J := fun _ ↦ i
  have hi : LandsIn (t 0).left (N.opens I) := (landsIn_iInf _).2 fun _ ↦ atLine
  have hi₀ : LandsIn (0 : 𝟙_ _ ⟶ Q).left (N.opens I) := origin ▸ hi.comp _
  have val : w.val I _ (0 : 𝟙_ _ ⟶ Q).left ≠ 0 := by
    intro hz
    exact hw (by rw [w.prop.1.2 j' I _ _ hj' hi₀, hz, mul_zero])
  refine ⟨w, ?_⟩
  have coeff0 (v : JetRing σ k 0) : IntegralSectionJets.coeff (0 : σ →₀ ℕ) (d := 0) (by simp) v =
      augment σ k 0 v := by
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective v
    rfl
  have eval := w.prop.1.1 I (CommRingCat.ofHom (augment σ k 0)) (t 0).left hi
  change IntegralSectionJets.coeff (0 : σ →₀ ℕ) (d := 0) (by simp) (w.val I _ (t 0).left) ≠ 0
  rw [coeff0]
  change w.val I _ (specMap (augment σ k 0) ≫ (t 0).left) = augment σ k 0 (w.val I _ (t 0).left) at eval
  rwa [← eval, origin]

open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel NumberField

/-- The selected section chart on the valuation-ring base change of the cubical host.
The degree-pp' line comes from that host. Only the p-th power descends along the
quotient. The cube's first jets and one nonzero value of the quotient line supply
the sections in every required degree. -/
noncomputable def LevelSectionChart.ofCubicalFibre {K σ P C B : Type} [Field K]
    [Fintype σ] [DecidableEq σ] [CommGroup P] [Fintype P] [CommGroup C] [Fintype C] [Fintype B]
    (emb : K →+* ℂ) (host : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K))))
    (p n d : ℕ) [Fact p.Prime] [PadicPlace p] (hn : 3*d+2 ≤ n) :
    let R := ↥(embValRing (p := p))
    let κ := ResidueField R
    let A := placeModel emb host p
    let A₀ := specialFibre emb host p
    let L : LineBundle A.left (Fin (n*p) → host.chart) := placeLine emb host p (n*p)
    let j₀ : A₀.left ⟶ A.left := fibreToPlace emb host p
    let sq := fibreToPlace_isPullback emb host p
    (Q : Over (Spec (CommRingCat.of κ))) → [IsAbelianScheme Q] → (q : A₀ ⟶ Q) →
    {J : Type} → (M : LineBundle Q.left J) → (i : Fin (n*p) → host.chart) → (j : J) →
    (tower : (e : ℕ) → Over.mk (specMap (algebraMap R (JetRing σ R e))) ⟶ A) →
    (∀ e, specMap (Ideal.Quotient.factorPowSucc (MvPolynomial.idealOfVars σ R) (e+1)) ≫
      (tower (e+1)).left = (tower e).left) →
    LandsIn (tower 0).left (L.opens i) →
    let t := quotientJetTower j₀ sq q tower
    LandsIn (t 0).left (M.opens j) → specMap (augment σ κ 0) ≫ (t 0).left = (0 : 𝟙_ _ ⟶ Q).left →
    (fibrePower emb host p p).picClass = (M.pull q.left).picClass →
    (w : ((P × C) × B) → L.H0 R) →
    (b : Basis ((P × C) × B) κ ((L.pull j₀).H0 κ)) →
    (∀ y, b y = Variety.pullSections (residue R) sq.w rfl (w y)) →
    (g : P → (A₀ ⟶ A₀)) → g 1 = 𝟙 A₀ → (∀ a b, g (a*b) = g a ≫ g b) → (∀ a, g a ≫ q = q) →
    (act : P →* Module.End κ ((L.pull j₀).H0 κ)) →
    (∀ a, Variety.IsSectionLift (L.pull j₀) (L.pull j₀) (g a).left (act a)) →
    (∀ h a x v, act h (b ((a,x),v)) = b ((h*a,x),v)) →
    Function.Surjective (sectionOnJet (M.pow 3) (fun _ ↦ j) (t 1)) →
    M.picClass.ParallelogramLaw → (s : M.H0 κ) →
    {x : Spec (CommRingCat.of κ) ⟶ Q.left} → {j' : J} → LandsIn x (M.opens j') → s.val j' _ x ≠ 0 →
    LevelSectionChart R σ P C B n d := by
  classical
  intro R κ A A₀ L j₀ sq Q _ q J M i j tower step hL t hM origin descend w b red g g1 gm hq act lift move
    cube law s x j' hx hs
  letI : IsAlgClosed κ := ((Variety.IsAbsIntegrallyClosed.of_isIntegrallyClosedIn ℂ).of_surjective
    (IsLocalRing.residue_surjective (R := R))).isAlgClosed
  have constants : HasConstFunctions A₀.hom := Variety.hasConstFunctions_of_isPullback (A := A₀)
    (IsPullback.id_horiz A₀.hom)
  have hc : (L.pull j₀).picClass = ((M.pow n).pull q.left).picClass := by
    change ((placeLine emb host p (n*p)).pull (fibreToPlace emb host p)).picClass = _
    rw [placeLine_specialFibre, fibrePower, LineBundle.picClass_pow, mul_smul]
    change n • (p • (host.line.pull (fibreMap emb host p)).picClass) = _
    rw [← LineBundle.picClass_pow, show ((host.line.pull (fibreMap emb host p)).pow p).picClass =
      (M.pull q.left).picClass from descend, ← Pic.pull_picClass, ← map_nsmul,
      ← LineBundle.picClass_pow, Pic.pull_picClass]
  have trans := quotientJetTower_step j₀ sq q tower step
  have inside := landsIn_jetTower (fun e ↦ (t e).left) trans _ hM
  let ws := squareSection_at_augmented_origin M j t hM origin law s hx hs
  let cs := quotientSections_of_firstJet M j t inside trans cube ws.choose ws.choose_spec
    (r := n - 3*d) (by omega)
  exact {
    A := A, fiber := A₀, Q := Q, inclusion := j₀, cart := sq, q := q
    I := Fin (n*p) → host.chart, J := J, L := L, M := M, i := i, j := j, tower := tower, step := step
    atLevel := hL, atQuotient := hM, weight := w, basis := b, reduction := red
    descent := hc, fiberAdd := inferInstance, constants := constants
    deck := g, deck_one := g1, deck_mul := gm, overQuotient := hq
    action := act, lift := lift, perm := move
    cubeUnit := cs.choose, cube := cs.choose_spec.choose, rest := cs.choose_spec.choose_spec.choose
    cubeCoords := cs.choose_spec.choose_spec.choose_spec }

end New.LevelPrimeJetImage
