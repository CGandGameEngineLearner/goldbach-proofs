import Lib.Shimura.ArcExtension
import New.Derivatives.Vacuum.CubicalFibreUniformisation
import New.Derivatives.Vacuum.DivisionPairingSpecialization
import New.Derivatives.Vacuum.PowerSectionRank

/-! # The signed generic-fibre commutator on the physical valuation-ring model -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField New Module
open scoped MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory

namespace ERH.VacuumDescent.CubicalFibreModel

variable {K E : Type} [Field K] [Field E] [CMType E] [WeilData E]
    {σ : K →+* ℂ} {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    {p : ℕ} [Fact p.Prime] [PadicPlace p]

local notation "Oᵥ" => embValRing (p := p)
local notation "V₁" => InfinitePlace E × Unit → ℂ

private abbrev genericMap (p : ℕ) [Fact p.Prime] [PadicPlace p] :=
  ValuativeArc.genericPt (O := embValRing (p := p))

private theorem genericMap_integralBase : genericMap p ≫ integralBase σ p = complexBase σ :=
  (Spec.map_comp _ _).symm

private def arcBaseIso (σ : K →+* ℂ) (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    (Over.map (integralBase σ p)).obj (Over.mk (genericMap p)) ≅ Over.mk (complexBase σ) :=
  Over.isoMk (Iso.refl _) (by simpa using (@genericMap_integralBase K _ σ p _ _).symm)

private def arcPointEquiv :
    (Over.mk (genericMap p) ⟶ arcGroup σ M p) ≃+ (Over.mk (complexBase σ) ⟶ M.group) where
  toFun x := (arcBaseIso σ p).inv ≫ (Variety.isGroupBaseChange_counit (O := ℤ) (A := M.group)
    (integralBase σ p)).pointEquiv x
  invFun x := (Variety.isGroupBaseChange_counit (O := ℤ) (A := M.group)
    (integralBase σ p)).pointEquiv.symm ((arcBaseIso σ p).hom ≫ x)
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by simp [comp_add]

private theorem arcPointEquiv_left (x : Over.mk (genericMap p) ⟶ arcGroup σ M p) :
    (arcPointEquiv x).left = x.left ≫ arcProjection σ M p := by
  simp [arcPointEquiv, arcBaseIso, IsGroupBaseChange.pointEquiv_apply]

/-- The signed exponential as a complex point of the valuation-ring model. -/
def SignedCharts.arcExp (C : SignedCharts σ M E) :
    V₁ →+ (Over.mk (ValuativeArc.genericPt (O := embValRing (p := p))) ⟶ arcGroup σ M p) :=
  arcPointEquiv.symm.toAddMonoidHom.comp C.expMap

/-- The marked exponential projects to its specified point on the original model. -/
theorem SignedCharts.arcExp_projection (C : SignedCharts σ M E) (z : V₁) :
    (C.arcExp (p := p) z).left ≫ arcProjection σ M p = C.point z := by
  rw [← arcPointEquiv_left]
  exact congrArg Over.Hom.left (arcPointEquiv.apply_symm_apply (C.expMap z))

private theorem SignedCharts.arcExp_division (C : SignedCharts σ M E)
    {S : M.chart → PointFn M.X} (hS : M.line.IsSection S) {N : ℕ}
    (t : (C.torsionCharts hS).DivisionPoint p N) :
    toUnit (Over.mk (genericMap p)) ≫ t.arcSection = C.arcExp (realImage t.label) := by
  apply arcPointEquiv.injective
  apply Over.OverMorphism.ext
  rw [arcPointEquiv_left, arcPointEquiv_left, SignedCharts.arcExp_projection, Over.comp_left, Category.assoc]
  rw [TorsionCharts.DivisionPoint.arcSection_projection]
  exact t.generic

private theorem SignedCharts.arcExp_translation (C : SignedCharts σ M E)
    {S : M.chart → PointFn M.X} (hS : M.line.IsSection S) {N : ℕ}
    (t : (C.torsionCharts hS).DivisionPoint p N) (z : V₁) :
    (C.arcExp z).left ≫ (New.translation t.arcSection).left =
      (C.arcExp (p := p) (z + realImage t.label)).left := by
  have eq := C.arcExp_division hS t
  rw [← Over.comp_left, New.translation, comp_add, Category.comp_id, ← Category.assoc, comp_toUnit, eq, map_add]

private theorem SignedCharts.arcExp_separating (C : SignedCharts σ M E) (h : Function.Surjective C.expMap) :
    IsSeparatingFamily (fun z ↦ (C.arcExp (p := p) z).left) := by
  let A := arcGroup σ M p
  let e : (𝟙_ _ ⟶ A) ≃ (Over.mk (genericMap p) ⟶ A) := Equiv.ofBijective _
    (bijective_restrict_genericPt (A := A))
  let a (z : V₁) := e.symm (C.arcExp z)
  have ha : Function.Surjective a := e.symm.surjective.comp (arcPointEquiv.symm.surjective.comp h)
  have eq (z : V₁) : atGeneric a z = (C.arcExp z).left := congrArg Over.Hom.left (e.apply_symm_apply _)
  simpa only [← eq] using Variety.isSeparatingFamily_atGeneric_of_surjective ha

private theorem SignedCharts.arcExp_holomorphic (C : SignedCharts σ M E)
    {A : Over (Spec (CommRingCat.of ℂ))} [AddObj A] [ModuleObj ℤ A]
    {π : (Over.map (complexBase σ)).obj A ⟶ M.group}
    (H : IsGroupBaseChange (R := ℤ) (complexBase σ) π) (u : Uniformisation A V₁)
    (hu : C.expMap = (complexPointEquiv H).toAddMonoidHom.comp u.expMap) (z : V₁) :
    HolomorphicAt (fun w ↦ (C.arcExp (p := p) w).left) z := by
  let f : A.left ⟶ (arcGroup σ M p).left := pullback.lift π.left (A.hom ≫ genericMap p) (by
    rw [Category.assoc, genericMap_integralBase]
    exact π.w)
  have eq : (fun w ↦ (C.arcExp (p := p) w).left) = fun w ↦ atGeneric u.expMap w ≫ f := by
    funext w
    apply pullback.hom_ext
    · change (C.arcExp w).left ≫ arcProjection σ M p = _
      rw [C.arcExp_projection, SignedCharts.point, hu]
      simp [f, complexPointEquiv_left]
    · change (C.arcExp w).left ≫ (arcGroup σ M p).hom = _
      rw [(C.arcExp w).w]
      simp [f]
  rw [eq]
  exact HasGermAt.comp_hom (u.holomorphicAt z) f


open Complex
private abbrev W (E : Type) [Field E] [CMType E] := fockForm (InfinitePlace E × Unit)

/-- The physical commutator exponent, computed in the Appell–Humbert trivialization. -/
private theorem exp_cross_division (N : ℕ) (x y : Unit → E) :
    exp ((N : ℂ) * (W E (realImage x) (realImage y) - W E (realImage y) (realImage x))) =
      ratPhase ((N : E) • x) y := by
  have hx : realImage ((N : E) • x) = N • realImage x := by
    ext i
    simp [realImage_apply, nsmul_eq_mul, mul_div_assoc]
  have h := isAppellHumbert_fockForm.sub_eq_riemannForm (realImage x) (realImage y)
  rw [ratPhase, ratRiemannForm, hx, map_nsmul, LinearMap.smul_apply]
  apply congrArg exp
  push_cast
  rw [h]
  ring

private def shiftFactor (N : ℕ) (x : Unit → E) (z : V₁) : ℂ :=
  exp (W E (realImage x) z + W E (realImage x) (realImage x) / 2) ^ N

private theorem shiftFactor_ne_zero (N : ℕ) (x : Unit → E) (z : V₁) : shiftFactor N x z ≠ 0 :=
  pow_ne_zero N (exp_ne_zero _)

private theorem shiftFactor_analytic (N : ℕ) (x : Unit → E) (z : V₁) :
    AnalyticAt ℂ (shiftFactor N x) z := by
  unfold shiftFactor
  fun_prop

/-- A division label kills the discrepancy between the two crossed exponential
factors for every physical period. -/
private theorem shiftFactor_period (N : ℕ) (x l : Unit → E)
    (hx : (N : E) • x ∈ idealLattice E Unit) (hl : l ∈ idealLattice E Unit) (z : V₁) :
    shiftFactor N x (z + realImage l) * ahMultiplier l z ^ N =
      shiftFactor N x z * ahMultiplier l (z + realImage x) ^ N := by
  have one := mem_idealLattice_iff_ratPhase.mp hx l hl
  have cross : exp (W E (realImage x) (realImage l)) ^ N = exp (W E (realImage l) (realImage x)) ^ N := by
    have h := (exp_cross_division N x l).trans one
    rwa [mul_sub, exp_sub, div_eq_iff (exp_ne_zero _), one_mul, exp_nat_mul, exp_nat_mul] at h
  simp only [shiftFactor, ahMultiplier, map_add, exp_add, mul_pow]
  rw [cross]
  ring

private theorem shiftFactor_cross (N : ℕ) (x y : Unit → E) (z : V₁) :
    shiftFactor N y z * shiftFactor N x (z + realImage y) =
      ratPhase ((N : E) • x) y * (shiftFactor N x z * shiftFactor N y (z + realImage x)) := by
  have cross : exp (W E (realImage x) (realImage y)) ^ N =
      ratPhase ((N : E) • x) y * exp (W E (realImage y) (realImage x)) ^ N := by
    have h := exp_cross_division N x y
    rwa [mul_sub, exp_sub, div_eq_iff (exp_ne_zero _), exp_nat_mul, exp_nat_mul] at h
  simp only [shiftFactor, map_add, exp_add, mul_pow]
  rw [cross]
  ring


private def SignedCharts.atChart (C : SignedCharts σ M E) (z : V₁) : M.chart :=
  (M.line.exists_landsIn (C.point z)).choose

private theorem SignedCharts.atChart_mem (C : SignedCharts σ M E) (z : V₁) :
    LandsIn (C.point z) (M.line.opens (C.atChart z)) := (M.line.exists_landsIn (C.point z)).choose_spec

private theorem SignedCharts.diagonal_lands (C : SignedCharts σ M E) (N : ℕ) {z : V₁} {i : M.chart}
    (hi : LandsIn (C.point z) (M.line.opens i)) :
    LandsIn (C.arcExp (p := p) z).left ((arcPower σ M p N).opens (fun _ ↦ i)) := by
  apply (landsIn_iInf _).mpr
  intro _
  exact landsIn_preimage.mpr (C.arcExp_projection z ▸ hi)

/-- Read any integral section of the powered line as a function on the same signed
cover, using a chart through each point. -/
private def SignedCharts.arcEval (C : SignedCharts σ M E) {N : ℕ} (s : (arcPower σ M p N).H0 Oᵥ)
    (z : V₁) : ℂ :=
  C.basis z (C.atChart z) ^ N * s.val (fun _ ↦ C.atChart z) _ (C.arcExp z).left

private theorem SignedCharts.arcEval_eq (C : SignedCharts σ M E) {N : ℕ}
    (s : (arcPower σ M p N).H0 Oᵥ) (z : V₁) (i : M.chart) (hi : LandsIn (C.point z) (M.line.opens i)) :
    C.arcEval s z = C.basis z i ^ N * s.val (fun _ ↦ i) _ (C.arcExp z).left := by
  let j := C.atChart z
  have hj := C.atChart_mem z
  have hs := s.prop.1.2 (fun _ ↦ j) (fun _ ↦ i) _ (C.arcExp z).left
    (C.diagonal_lands N hj) (C.diagonal_lands N hi)
  change C.basis z j ^ N * _ = _
  rw [hs]
  simp only [arcPower, New.LineBundle.pow, New.LineBundle.pi_transition, New.LineBundle.pull_transition,
    New.PointFn.pull, Finset.prod_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    C.arcExp_projection]
  rw [← mul_assoc, ← mul_pow, C.transition z j i hj hi]

private theorem SignedCharts.arcEval_injective (C : SignedCharts σ M E) (hsurj : Function.Surjective C.expMap)
    (N : ℕ) : Function.Injective (C.arcEval (p := p) (N := N)) := by
  intro s s' h
  apply Variety.H0_ext
  intro i hr hr' B x hx
  apply (C.arcExp_separating hsurj).pointFn_ext hr hr' _ B x hx
  intro z hi
  let j := C.atChart z
  have hj := C.diagonal_lands (p := p) N (C.atChart_mem z)
  have eq := mul_left_cancel₀ (pow_ne_zero N (C.nonzero _ _ (C.atChart_mem z))) (congrFun h z)
  rw [s.prop.1.2 i (fun _ ↦ j) _ _ hi hj, s'.prop.1.2 i (fun _ ↦ j) _ _ hi hj, eq]

private theorem SignedCharts.arcEval_smul (C : SignedCharts σ M E) {N : ℕ}
    (a : Oᵥ) (s : (arcPower σ M p N).H0 Oᵥ) (z : V₁) :
    C.arcEval (a • s) z = (a : ℂ) * C.arcEval s z := by
  simp only [SignedCharts.arcEval, Variety.H0_smul]
  rw [(C.arcExp z).w]
  simp [ValuativeArc.genericPt_eq, specMap, mul_left_comm]


/-- The analytic scalar of a translation frame, normalized by the signed shift
factor, is a holomorphic periodic function on the compact complex torus. -/
private theorem SignedCharts.normalized_translation_frame (C : SignedCharts σ M E)
    (hol : ∀ z, HolomorphicAt (fun w ↦ (C.arcExp (p := p) w).left) z)
    {N : ℕ} {S : M.chart → PointFn M.X} (hS : M.line.IsSection S)
    (t : (C.torsionCharts hS).DivisionPoint p N)
    {w : ((Fin N → M.chart) × (Fin N → M.chart)) → PointFn (arcGroup σ M p).left}
    (hw : ((arcPower σ M p N).mul ((arcPower σ M p N).pull (New.translation t.arcSection).left).inv).IsFrame w) :
    ∃ c : ℂ, ∀ (z : V₁) (i j : M.chart), LandsIn (C.point z) (M.line.opens i) →
      LandsIn (C.point (z + realImage t.label)) (M.line.opens j) →
      shiftFactor N t.label z * C.basis z i ^ N * w (fun _ ↦ i, fun _ ↦ j) _ (C.arcExp z).left =
        c * C.basis (z + realImage t.label) j ^ N := by
  let a := realImage t.label
  let φ := (New.translation t.arcSection).left
  let L := arcPower σ M p N
  let X (z : V₁) := (C.arcExp (p := p) z).left
  have lands (z : V₁) {i j : M.chart} (hi : LandsIn (C.point z) (M.line.opens i))
      (hj : LandsIn (C.point (z + a)) (M.line.opens j)) :
      LandsIn (X z) ((L.mul (L.pull φ).inv).opens (fun _ ↦ i, fun _ ↦ j)) := by
    exact landsIn_inf.mpr ⟨C.diagonal_lands N hi, landsIn_preimage.mpr
      (C.arcExp_translation hS t z ▸ C.diagonal_lands N hj)⟩
  let f (z : V₁) (i j : M.chart) := shiftFactor N t.label z * C.basis z i ^ N *
    w (fun _ ↦ i, fun _ ↦ j) _ (X z) / C.basis (z + a) j ^ N
  let G (z : V₁) := f z (C.atChart z) (C.atChart (z + a))
  have val (z : V₁) (i j : M.chart) (hi : LandsIn (C.point z) (M.line.opens i))
      (hj : LandsIn (C.point (z + a)) (M.line.opens j)) : G z = f z i j := by
    have h := hw.1.2 _ _ _ _ (lands z (C.atChart_mem _) (C.atChart_mem _)) (lands z hi hj)
    have hi' := C.transition z (C.atChart z) i (C.atChart_mem _) hi
    have hj' := C.transition (z + a) j (C.atChart (z + a)) hj (C.atChart_mem _)
    simp only [X, arcPower, New.LineBundle.mul_transition, New.LineBundle.inv_transition,
      New.LineBundle.pull_transition, New.LineBundle.pow, New.LineBundle.pi_transition,
      Finset.prod_apply, New.PointFn.pull, Pi.mul_apply, Pi.pow_apply, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, C.arcExp_translation hS t, C.arcExp_projection] at h
    change f z _ _ = f z i j
    dsimp only [f, X]
    apply (div_eq_div_iff (pow_ne_zero N (C.nonzero _ _ (C.atChart_mem _)))
      (pow_ne_zero N (C.nonzero _ _ hj))).mpr
    rw [h, ← hi', ← hj']
    ring
  have diff : Differentiable ℂ G := by
    intro z
    let i := C.atChart z
    let j := C.atChart (z + a)
    have h := lands z (C.atChart_mem z) (C.atChart_mem (z + a))
    obtain ⟨-, hw'⟩ := hol z (hw.1.1 (fun _ ↦ i, fun _ ↦ j)) h
    have shift : AnalyticAt ℂ (fun v : V₁ ↦ v + a) z := analyticAt_id.add analyticAt_const
    have aj : AnalyticAt ℂ ((fun v ↦ C.basis v j) ∘ (fun v : V₁ ↦ v + a)) z := by
      apply AnalyticAt.comp _ shift
      exact C.analytic _ _ (C.atChart_mem _)
    have hd : DifferentiableAt ℂ (fun v ↦ f v i j) z :=
      ((((shiftFactor_analytic N t.label z).mul ((C.analytic z i (C.atChart_mem _)).pow N)).mul hw').div
        (aj.pow N)
        (pow_ne_zero N (C.nonzero _ j (C.atChart_mem _)))).differentiableAt
    apply hd.congr_of_eventuallyEq
    have ni := (C.holomorphic z (PointFn.isRegularOn_ofSection 0) (C.atChart_mem z)).1
    have nj := (C.holomorphic (z + a) (PointFn.isRegularOn_ofSection 0) (C.atChart_mem (z + a))).1
    filter_upwards [ni, shift.continuousAt.tendsto.eventually nj] with v hv hv'
    exact val v i j hv hv'
  have per (l : Unit → E) (hl : l ∈ idealLattice E Unit) (z : V₁) : G (z + realImage l) = G z := by
    let i := C.atChart z
    let j := C.atChart (z + a)
    have pe (v : V₁) : X (v + realImage l) = X v := by simp [X, SignedCharts.arcExp, C.period l hl]
    have pc (v : V₁) : C.point (v + realImage l) = C.point v := by simp [SignedCharts.point, C.period l hl]
    have e : z + realImage l + a = z + a + realImage l := by abel
    have h1 := C.atChart_mem z
    have h2 := C.atChart_mem (z + a)
    rw [val _ i j (pc z ▸ h1) (by rw [e, pc]; exact h2), val z i j h1 h2]
    dsimp only [f]
    rw [e, pe, C.automorphy l hl z i h1, C.automorphy l hl (z+a) j h2, mul_pow, mul_pow]
    have hn (v) : ahMultiplier l v ≠ 0 := mul_ne_zero (inv_ne_zero (New.Space.semichar_ne_zero _)) (exp_ne_zero _)
    apply (div_eq_div_iff (mul_ne_zero (pow_ne_zero N (hn _)) (pow_ne_zero N (C.nonzero _ _ h2)))
      (pow_ne_zero N (C.nonzero _ _ h2))).mpr
    linear_combination C.basis z i ^ N * w (fun _ ↦ i, fun _ ↦ j) _ (X z) * C.basis (z + a) j ^ N *
      shiftFactor_period N t.label l t.period hl z
  have hmem : G ∈ RealComplexForm.thetaSpace (L := realLattice E Unit) 1 0 := by
    refine ⟨diff, fun l hl z ↦ ?_⟩
    obtain ⟨b, hb, rfl⟩ := mem_realLattice.mp hl
    simpa using per b hb z
  have hdata : IsAppellHumbert (L := realLattice E Unit) 0 1 := by simp [isAppellHumbert_iff]
  refine ⟨G 0, fun z i j hi hj ↦ ?_⟩
  have constant : G z = G 0 := by simpa using hdata.apply_smul_of_nonpos hmem z (by simp) 1
  exact (div_eq_iff (pow_ne_zero N (C.nonzero _ _ hj))).mp ((val z i j hi hj).symm.trans constant)


private theorem SignedCharts.translation_scalar (C : SignedCharts σ M E)
    (hol : ∀ z, HolomorphicAt (fun w ↦ (C.arcExp (p := p) w).left) z)
    {N : ℕ} {S : M.chart → PointFn M.X} (hS : M.line.IsSection S)
    (t : (C.torsionCharts hS).DivisionPoint p N) {T : End Oᵥ ((arcPower σ M p N).H0 Oᵥ)}
    (hT : Variety.IsTranslationLift (arcPower σ M p N) t.arcSection T) :
    ∃ c : ℂ, ∀ s z, C.arcEval (T s) z = c * C.arcEval s (z + realImage t.label) / shiftFactor N t.label z := by
  obtain ⟨w, hw, hTs⟩ := hT
  obtain ⟨c, hc⟩ := C.normalized_translation_frame hol hS t hw
  refine ⟨c, fun s z ↦ (eq_div_iff (shiftFactor_ne_zero N t.label z)).mpr ?_⟩
  let i := C.atChart z
  let j := C.atChart (z + realImage t.label)
  have hi := C.atChart_mem z
  have hj := C.atChart_mem (z + realImage t.label)
  have h := hTs s (fun _ ↦ i) (fun _ ↦ j) _ (C.arcExp z).left (C.diagonal_lands N hi)
    (C.arcExp_translation hS t z ▸ C.diagonal_lands N hj)
  rw [C.arcExp_translation hS t z] at h
  rw [C.arcEval_eq _ z i hi, C.arcEval_eq s _ j hj, h]
  linear_combination s.val (fun _ ↦ j) _ (C.arcExp (z + realImage t.label)).left * hc z i j hi hj

/-- On the actual powered line, translations by the signed division labels have
the signed Weil commutator. The lattice, holomorphic charts and dense complex
uniformisation determine its sign; this holds before reduction on every section. -/
private theorem SignedCharts.arc_commutator (C : SignedCharts σ M E) (hsurj : Function.Surjective C.expMap)
    (hol : ∀ z, HolomorphicAt (fun w ↦ (C.arcExp (p := p) w).left) z)
    {N : ℕ} {S : M.chart → PointFn M.X} (hS : M.line.IsSection S)
    (t u : (C.torsionCharts hS).DivisionPoint p N) {T U : End Oᵥ ((arcPower σ M p N).H0 Oᵥ)}
    (hT : Variety.IsTranslationLift (arcPower σ M p N) t.arcSection T)
    (hU : Variety.IsTranslationLift (arcPower σ M p N) u.arcSection U) (s : (arcPower σ M p N).H0 Oᵥ) :
    T (U s) = integralRatPhase ((N : E) • t.label) u.label • U (T s) := by
  obtain ⟨c, hc⟩ := C.translation_scalar hol hS t hT
  obtain ⟨d, hd⟩ := C.translation_scalar hol hS u hU
  apply C.arcEval_injective hsurj N
  funext z
  rw [C.arcEval_smul, hc, hd, hd, hc, add_right_comm z (realImage t.label) (realImage u.label)]
  change _ = ratPhase ((N : E) • t.label) u.label * _
  field_simp [shiftFactor_ne_zero]
  linear_combination c * d * C.arcEval s (z + realImage u.label + realImage t.label) *
    shiftFactor_cross N t.label u.label z

/-- The Weil commutator on the marked characteristic-zero fibre lifts to the
valuation-ring model on every integral section of the powered line. -/
theorem SignedCharts.integral_commutator_of_markedUniformisation
    (C : SignedCharts σ M E) {S : M.chart → PointFn M.X} (hS : M.line.IsSection S)
    {A : Over (Spec (CommRingCat.of ℂ))} [AddObj A] [ModuleObj ℤ A]
    {π : (Over.map (complexBase σ)).obj A ⟶ M.group}
    (H : IsGroupBaseChange (R := ℤ) (complexBase σ) π) (u : Uniformisation A V₁)
    (hu : C.expMap = (complexPointEquiv H).toAddMonoidHom.comp u.expMap)
    {N : ℕ} (a b : (C.torsionCharts hS).DivisionPoint p N) {T U : End Oᵥ ((arcPower σ M p N).H0 Oᵥ)}
    (hT : Variety.IsTranslationLift (arcPower σ M p N) a.arcSection T)
    (hU : Variety.IsTranslationLift (arcPower σ M p N) b.arcSection U) (s : (arcPower σ M p N).H0 Oᵥ) :
    T (U s) = integralRatPhase ((N : E) • a.label) b.label • U (T s) := by
  have surj : Function.Surjective C.expMap := hu ▸ (complexPointEquiv H).surjective.comp u.surjective
  exact C.arc_commutator surj (C.arcExp_holomorphic H u hu) hS a b hT hU s

/-- The special-fibre section-space bound for the Nth power of a principal
polarization in dimension g. Riemann–Roch and vanishing give equality for an ample
principal line on an abelian variety. See Mumford, *Abelian Varieties*, §§13, 16. -/
def PrincipalPowerDimension (σ : K →+* ℂ) (M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K))))
    (E : Type) [Field E] [CMType E] (p N : ℕ) [Fact p.Prime] [PadicPlace p] : Prop :=
  let κ := IsLocalRing.ResidueField (embValRing (p := p))
  FiniteDimensional κ ((fibrePower σ M p N).H0 κ) ∧
    finrank κ ((fibrePower σ M p N).H0 κ) ≤ N ^ Fintype.card (InfinitePlace E × Unit)

open New.WeilData New.Space New.ThetaTori ComplexConjugate

private def signedDiagonal (E : Type) [Field E] [CMType E] [WeilData E] :
    (InfinitePlace E × Unit → ℂ) →L[ℂ] (InfinitePlace E × Unit → ℂ) :=
  .pi fun x ↦ conj (Φ x.1 (traceOne : E)) • .proj x

private abbrev thetaMultiplier (E : Type) [Field E] [CMType E] [WeilData E] :=
  canonicalMultiplier (W E) (signedDiagonal E)

/-- Complex theta functions of level N for the signed half-ideal characteristic. -/
abbrev signedThetaPowerSpace (E : Type) [Field E] [CMType E] [WeilData E] (N : ℕ) :=
  RealComplexForm.thetaSpace (L := realLattice E Unit) (thetaMultiplier E ^ N) (N • W E)

private theorem SignedCharts.arcEval_mem (C : SignedCharts σ M E)
    (hol : ∀ z, HolomorphicAt (fun w ↦ (C.arcExp (p := p) w).left) z)
    {N : ℕ} (s : (arcPower σ M p N).H0 Oᵥ) :
    C.arcEval s ∈ RealComplexForm.thetaSpace (L := realLattice E Unit) (thetaMultiplier E ^ N) (N • W E) := by
  constructor
  · intro z
    let i := C.atChart z
    have hi := C.atChart_mem z
    obtain ⟨_, hv⟩ := hol z (s.prop.1.1 _) (C.diagonal_lands N hi)
    have hn := (C.holomorphic z (PointFn.isRegularOn_ofSection 0) hi).1
    exact (((C.analytic z i hi).pow N).mul hv).differentiableAt.congr_of_eventuallyEq
      (hn.mono fun v h ↦ C.arcEval_eq s v i h)
  · intro l hl z
    obtain ⟨a, ha, rfl⟩ := mem_realLattice.mp hl
    let i := C.atChart z
    have hi := C.atChart_mem z
    have pt : C.point (z + realImage a) = C.point z := by simp [SignedCharts.point, C.period a ha]
    have arc : C.arcExp (p := p) (z + realImage a) = C.arcExp z := by simp [SignedCharts.arcExp, C.period a ha]
    rw [C.arcEval_eq s _ i (pt ▸ hi), C.arcEval_eq s z i hi, arc, C.automorphy a ha z i hi]
    have diag (v : V₁) (x : InfinitePlace E × Unit) :
        signedDiagonal E v x = conj (Φ x.1 (traceOne : E)) * v x := rfl
    have sm (x y : V₁) : (N • W E) x y = N • (W E x y) := rfl
    simp only [sm, thetaMultiplier, Pi.pow_apply, W, canonicalMultiplier_realImage diag, ahMultiplier,
      mul_pow, nsmul_eq_mul]
    rw [← Complex.exp_nat_mul]
    ring_nf

private def SignedCharts.arcTheta (C : SignedCharts σ M E)
    (hol : ∀ z, HolomorphicAt (fun w ↦ (C.arcExp (p := p) w).left) z) (N : ℕ) :
    (arcPower σ M p N).H0 Oᵥ →ₗ[Oᵥ]
      (RealComplexForm.thetaSpace (L := realLattice E Unit) (thetaMultiplier E ^ N) (N • W E)) where
  toFun s := ⟨_, C.arcEval_mem hol s⟩
  map_add' s t := by
    apply Subtype.ext
    funext z
    simp [SignedCharts.arcEval, mul_add]
  map_smul' a s := by
    apply Subtype.ext
    funext z
    exact C.arcEval_smul a s z

/-- The subspace of special-fibre sections that lift to the integral powered line
has dimension at most N^g, even without cohomology and base change. -/
theorem SignedCharts.dimension_specializePower_range (C : SignedCharts σ M E)
    {A : Over (Spec (CommRingCat.of ℂ))} [AddObj A] [ModuleObj ℤ A]
    {π : (Over.map (complexBase σ)).obj A ⟶ M.group}
    (H : IsGroupBaseChange (R := ℤ) (complexBase σ) π) (u : Uniformisation A V₁)
    (hu : C.expMap = (complexPointEquiv H).toAddMonoidHom.comp u.expMap) (N : ℕ) [NeZero N] :
    let κ := IsLocalRing.ResidueField Oᵥ
    let R := (specializePower (σ := σ) (M := M) (p := p) (N := N)).range
    FiniteDimensional κ R ∧ finrank κ R ≤ N ^ Fintype.card (InfinitePlace E × Unit) := by
  let j := C.arcTheta (p := p) (C.arcExp_holomorphic H u hu) N
  have hsurj : Function.Surjective C.expMap := hu ▸ (complexPointEquiv H).surjective.comp u.surjective
  have hj : Function.Injective j := fun _ _ eq ↦ C.arcEval_injective hsurj N (congrArg Subtype.val eq)
  have ah : IsAppellHumbert (L := realLattice E Unit) (W E) (thetaMultiplier E) :=
    isAppellHumbert_realLattice (fun _ _ ↦ rfl)
  let : IsPosRiemann (N • W E) := isPosRiemann_fockForm.nsmul (NeZero.ne N)
  let := (ah.nsmul N).finite_thetaSpace
  let r := specializePower (σ := σ) (M := M) (p := p) (N := N)
  have hr := finrank_of_surjective_specialization Oᵥ j hj r.rangeRestrict r.surjective_rangeRestrict
  exact ⟨hr.1, hr.2.trans_eq (finrank_thetaPower N ah)⟩

/-- Lifting sections of the powered line across the special fibre suffices for the
principal dimension bound. The generic bound is computed on its own signed uniformisation. -/
theorem SignedCharts.principalPowerDimension_of_lifting (C : SignedCharts σ M E)
    {A : Over (Spec (CommRingCat.of ℂ))} [AddObj A] [ModuleObj ℤ A]
    {π : (Over.map (complexBase σ)).obj A ⟶ M.group}
    (H : IsGroupBaseChange (R := ℤ) (complexBase σ) π) (u : Uniformisation A V₁)
    (hu : C.expMap = (complexPointEquiv H).toAddMonoidHom.comp u.expMap) (N : ℕ) [NeZero N]
    (lift : Function.Surjective (specializePower (σ := σ) (M := M) (p := p) (N := N))) :
    PrincipalPowerDimension σ M E p N := by
  have hd := C.dimension_specializePower_range (p := p) H u hu N
  rw [LinearMap.range_eq_top.mpr lift] at hd
  have := hd.1
  let κ := IsLocalRing.ResidueField Oᵥ
  let e := Submodule.topEquiv (R := κ) (M := (fibrePower σ M p N).H0 κ)
  exact ⟨Module.Finite.equiv e, e.finrank_eq.symm.le.trans hd.2⟩

/-- Riemann–Roch's upper bound on the physical special fibre gives the square/cube
theta action on the signed chart of the given marked complex uniformisation. -/
theorem TorsionCharts.reducedThetaStructure_of_markedUniformisation
    (C : SignedCharts σ M E) {S : M.chart → PointFn M.X} (hS : M.line.IsSection S)
    {A : Over (Spec (CommRingCat.of ℂ))} [AddObj A] [ModuleObj ℤ A]
    {π : (Over.map (complexBase σ)).obj A ⟶ M.group}
    (H : IsGroupBaseChange (R := ℤ) (complexBase σ) π) (u : Uniformisation A V₁)
    (hu : C.expMap = (complexPointEquiv H).toAddMonoidHom.comp u.expMap)
    (par : Pic.ParallelogramLaw (A := M.group) M.line.picClass)
    (hv : reducedPowerSection (σ := σ) (p := p) (N := 1) hS ≠ 0)
    (dim : PrincipalPowerDimension σ M E p (if p = 2 then 3 else 2)) :
    Nonempty ((C.torsionCharts hS).ReducedThetaStructure p (if p = 2 then 3 else 2)) := by
  have := dim.1
  apply reducedThetaStructure_of_weilPairing C hS par hv
  apply (C.torsionCharts hS).principalWeilComparison_of_arcSection hS par (by split <;> decide) hv dim.2
  intro a b T U hT hU
  exact C.integral_commutator_of_markedUniformisation hS H u hu a b hT hU _


open scoped Pointwise in
/-- The rank and translation representation on the reductions of integral
power sections of the marked line. -/
def SignedCharts.HasLiftableDivisionBasis (C : SignedCharts σ M E) {S : M.chart → PointFn M.X}
    (hS : M.line.IsSection S) (p N : ℕ) [Fact p.Prime] [PadicPlace p] (hN : 2 ≤ N) : Prop :=
  let R := (specializePower (σ := σ) (M := M) (p := p) (N := N)).range
  let κ := IsLocalRing.ResidueField (embValRing (p := p))
  FiniteDimensional κ R ∧ finrank κ R = N ^ Fintype.card (InfinitePlace E × Unit) ∧
  let η := C.divisionClassReduction (p := p) hS (by omega : N ≠ 0)
  Function.Injective η ∧ ∃ B : Basis (DivisionClasses E N) κ (End κ R),
    ∀ q, ∃ T : End κ ((fibrePower σ M p N).H0 κ),
      Variety.IsTranslationLift (fibrePower σ M p N) (η q) T ∧ ∀ v : R, (B q v).val = T v.val

open scoped Pointwise in
/-- At every level prime to the residue characteristic the liftable part of the
powered theta sections has rank exactly N^g. Its endomorphism basis consists
of translations by pairwise distinct reductions of the physical division labels. -/
theorem SignedCharts.exists_liftableDivisionBasis (C : SignedCharts σ M E)
    {S : M.chart → PointFn M.X} (hS : M.line.IsSection S)
    (par : Pic.ParallelogramLaw (A := M.group) M.line.picClass)
    {A : Over (Spec (CommRingCat.of ℂ))} [AddObj A] [ModuleObj ℤ A]
    {π : (Over.map (complexBase σ)).obj A ⟶ M.group}
    (H : IsGroupBaseChange (R := ℤ) (complexBase σ) π) (u : Uniformisation A V₁)
    (hu : C.expMap = (complexPointEquiv H).toAddMonoidHom.comp u.expMap)
    {N : ℕ} (hN : 2 ≤ N) (hp : p.Coprime N)
    (hv : reducedPowerSection (σ := σ) (M := M) (p := p) (N := 1) hS ≠ 0) :
    C.HasLiftableDivisionBasis hS p N hN := by
  classical
  let hn : N ≠ 0 := by omega
  let : NeZero N := ⟨hn⟩
  let D := C.torsionCharts hS
  let κ := IsLocalRing.ResidueField Oᵥ
  let r := specializePower (σ := σ) (M := M) (p := p) (N := N)
  obtain ⟨hfin, hsize⟩ := C.dimension_specializePower_range (p := p) H u hu N
  let : FiniteDimensional κ r.range := hfin
  have hint : (↑(N : E) : 𝔸f E) ∈ Ô E := by simp
  have norm : (N : E) * star (N : E) = (↑(N ^ 2) : E) := by simp [sq]
  obtain ⟨I, _, y, hy⟩ := exists_isRepresentativeSystem_inv_smul (n := Unit) hint (pow_ne_zero 2 hn) norm
  obtain ⟨J, _, z, hz⟩ := exists_isRepresentativeSystem_star_smul (n := Unit) hint (pow_ne_zero 2 hn) norm
  have card := (card_representatives_idealLattice hy hz hint (pow_ne_zero 2 hn) norm).1
  have hc : (Fintype.card I : κ) ≠ 0 := by
    rw [card, Nat.cast_pow, Nat.cast_pow]
    exact pow_ne_zero _ (pow_ne_zero 2 (natCast_ne_zero_residue hp))
  have size : finrank κ r.range ^ 2 ≤ Fintype.card I := by
    rw [card, ← pow_mul, Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left hsize 2
  let grid (i : I) := D.divisionPoint p (y i) ((mem_inv_smul_idealLattice (Nat.cast_ne_zero.mpr hn)).1 (hy.mem i))
  choose T hT using fun j ↦ (grid j).exists_translationLift par
  let restrict (j : I) : End κ r.range :=
    (T j).restrict (fun v hv ↦ (grid j).maps_specializePower_range par (hT j) ⟨v, hv⟩)
  let U (j : I) := LinearEquiv.ofInjectiveEndo (restrict j)
    (fun _ _ eq ↦ Subtype.ext ((hT j).injective (congrArg Subtype.val eq)))
  have pair := D.commutator_of_arcSection hS par hN hv (fun a b T U hT hU ↦
    C.integral_commutator_of_markedUniformisation hS H u hu a b hT hU _)
  let χ := fun i j ↦ residueRatPhase (p := p) ((N : E) • y i) (y j)
  have comm (i j : I) (v : r.range) : U i (U j v) = χ i j • U j (U i v) :=
    Subtype.ext (pair (grid i) (grid j) _ _ (hT i) (hT j) v.val)
  obtain ⟨x, a, ha, hval⟩ := (fibre_tests_of_nonzero_reduction hS par hN hv).1
  let v : r.range := ⟨reducedPowerSection hS, ⟨arcPowerSection hS, specializePower_section hS⟩⟩
  have hne : v ≠ 0 := fun e ↦ reducedPowerSection_ne_zero (N := N) hS ha hval (congrArg Subtype.val e)
  have distinguish := residueRatPhase_grid_injective hy hn hc
  obtain ⟨B, hB⟩ := exists_operatorBasis_of_commutator U U χ distinguish comm size hne
  have dim : finrank κ r.range = N ^ Fintype.card (InfinitePlace E × Unit) := by
    apply (Nat.pow_left_inj (by decide : (2 : ℕ) ≠ 0)).mp
    have h := Module.finrank_eq_card_basis B
    simpa only [finrank_linearMap, ← sq, card, ← pow_mul, Nat.mul_comm 2] using h
  have reduced_inj : Function.Injective (fun i ↦ (grid i).reduction) := by
    intro i j eq
    apply distinguish
    funext l
    change (grid i).reduction = (grid j).reduction at eq
    have hj : Variety.IsTranslationLift (fibrePower σ M p N) (grid j).reduction (T i) := eq ▸ hT i
    have first := pair (grid i) (grid l) _ _ (hT i) (hT l) v.val
    have second := pair (grid j) (grid l) _ _ hj (hT l) v.val
    have nz : T l (T i v.val) ≠ 0 :=
      (map_ne_zero_iff _ (hT l).injective).2 ((map_ne_zero_iff _ (hT i).injective).2
        (fun eq ↦ hne (Subtype.ext eq)))
    obtain ⟨f, hf⟩ := Projective.exists_dual_eq_one (IsLocalRing.ResidueField (embValRing (p := p))) nz
    have label (m : I) : (grid m).label = y m := rfl
    simpa only [map_smul, hf, smul_eq_mul, mul_one, label] using congrArg f (first.symm.trans second)
  let rep (i : I) : DivisionLattice E N := ⟨y i, (grid i).period⟩
  let q (i : I) : DivisionClasses E N := rep i
  let e : I ≃ DivisionClasses E N := Equiv.ofBijective q ⟨
    fun _ _ eq ↦ hy.eq_of_sub_mem (IsRepresentativeSystem.mk_eq_mk_iff_sub_mem.mp eq), by
      intro x
      obtain ⟨i, hi, _⟩ := hy.existsUnique x.out.val ((mem_inv_smul_idealLattice
        (Nat.cast_ne_zero.mpr hn)).2 x.out.property)
      exact ⟨i, (IsRepresentativeSystem.mk_eq_mk_iff_sub_mem.mpr hi).symm.trans x.out_eq'⟩⟩
  have point i : C.divisionClassReduction (p := p) hS hn (e i) = (grid i).reduction := rfl
  refine ⟨hfin, dim, ?_, B.reindex e, ?_⟩
  · intro x z he
    obtain ⟨i, rfl⟩ := e.surjective x
    obtain ⟨j, rfl⟩ := e.surjective z
    exact congrArg e (reduced_inj ((point i).symm.trans (he.trans (point j))))
  · intro x
    obtain ⟨i, rfl⟩ := e.surjective x
    refine ⟨T i, (point i).symm ▸ hT i, fun w ↦ ?_⟩
    rw [Basis.reindex_apply, e.symm_apply_apply, hB]
    rfl

/-- A basis of the entire integral power-section module, its reduction to
the liftable sections, and its complex readings in the original signed frame. -/
def SignedCharts.HasIntegralPowerBasis (C : SignedCharts σ M E) (p N : ℕ) [Fact p.Prime] [PadicPlace p] : Prop :=
  let κ := IsLocalRing.ResidueField (embValRing (p := p))
  let J := Fin (N ^ Fintype.card (InfinitePlace E × Unit))
  let r := specializePower (σ := σ) (M := M) (p := p) (N := N)
  ∃ (B : Basis J (embValRing (p := p)) ((arcPower σ M p N).H0 (embValRing (p := p))))
    (b : Basis J κ r.range) (A : Basis J ℂ (signedThetaPowerSpace E N)),
    (∀ i, (b i).val = r (B i)) ∧
    ∀ z, ∃ x : Over.mk (ValuativeArc.genericPt (O := embValRing (p := p))) ⟶ arcGroup σ M p,
      x.left ≫ arcProjection σ M p = C.point z ∧
      ∀ i t, LandsIn (C.point z) (M.line.opens t) →
        (A i).val z = C.basis z t ^ N * (B i).val (fun _ ↦ t) (.of ℂ) x.left

/-- The exact rank of the liftable space identifies the integral theta
lattice inside the full complex theta space over the chosen valuation ring. -/
theorem SignedCharts.integralPowerBasis_of_divisionBasis (C : SignedCharts σ M E)
    {S : M.chart → PointFn M.X} (hS : M.line.IsSection S)
    {A : Over (Spec (CommRingCat.of ℂ))} [AddObj A] [ModuleObj ℤ A]
    {π : (Over.map (complexBase σ)).obj A ⟶ M.group}
    (H : IsGroupBaseChange (R := ℤ) (complexBase σ) π) (u : Uniformisation A V₁)
    (hu : C.expMap = (complexPointEquiv H).toAddMonoidHom.comp u.expMap)
    {N : ℕ} {hN : 2 ≤ N} (basis : C.HasLiftableDivisionBasis hS p N hN) :
    C.HasIntegralPowerBasis p N := by
  classical
  let κ := IsLocalRing.ResidueField Oᵥ
  let r := specializePower (σ := σ) (M := M) (p := p) (N := N)
  obtain ⟨finite, dim, _, _⟩ := basis
  let : FiniteDimensional κ r.range := finite
  let b := (Module.finBasis κ r.range).reindex (finCongr dim)
  let : NeZero N := ⟨by omega⟩
  let : Nonempty (Fin (N ^ Fintype.card (InfinitePlace E × Unit))) := ⟨⟨0, pow_pos (by omega) _⟩⟩
  let j := C.arcTheta (p := p) (C.arcExp_holomorphic H u hu) N
  have onto : Function.Surjective C.expMap := hu ▸ (complexPointEquiv H).surjective.comp u.surjective
  have inj : Function.Injective j := fun _ _ eq ↦ C.arcEval_injective onto N (congrArg Subtype.val eq)
  have ah : IsAppellHumbert (L := realLattice E Unit) (W E) (thetaMultiplier E) :=
    isAppellHumbert_realLattice (fun _ _ ↦ rfl)
  let : IsPosRiemann (N • W E) := isPosRiemann_fockForm.nsmul (NeZero.ne N)
  let := (ah.nsmul N).finite_thetaSpace
  choose v hv using fun i ↦ r.surjective_rangeRestrict (b i)
  obtain ⟨B, A, hB, hA⟩ := bases_of_full_rank_reduction Oᵥ j inj r.rangeRestrict b v hv
    ((Fintype.card_fin _).trans (finrank_thetaPower N ah).symm)
  refine ⟨B, b, A, fun i ↦ ?_, fun z ↦ ⟨C.arcExp z, C.arcExp_projection z, fun i t hit ↦ ?_⟩⟩
  · rw [hB]
    exact (congrArg Subtype.val (hv i)).symm
  · rw [hA, hB]
    exact C.arcEval_eq _ z t hit

open scoped Pointwise in
/-- On the original chart through each canonical division representative,
the values on the tame division grid separate the reductions of all integral
power sections. The same chart is used for every section. -/
theorem SignedCharts.divisionValues_injective (C : SignedCharts σ M E)
    {S : M.chart → PointFn M.X} (hS : M.line.IsSection S)
    {N : ℕ} {hN : 2 ≤ N} (basis : C.HasLiftableDivisionBasis hS p N hN)
    (origin : ∃ i, LandsIn (0 : 𝟙_ _ ⟶ specialFibre σ M p).left ((fibrePower σ M p N).opens i) ∧
      ∃ w : (arcPower σ M p N).H0 Oᵥ, originEvaluation i (specializePower w) ≠ 0) :
    let r := specializePower (σ := σ) (M := M) (p := p) (N := N)
    let grid := fun q : DivisionClasses E N ↦ (C.torsionCharts hS).divisionPoint p q.out.val q.out.property
    Function.Injective fun w : r.range ↦ fun q : DivisionClasses E N ↦
      w.val.val (fun _ ↦ (grid q).chart) (.of (IsLocalRing.ResidueField Oᵥ)) (grid q).reduction.left := by
  intro r grid v w same
  by_contra diff
  obtain ⟨_, _, _, B, operators⟩ := basis
  obtain ⟨i, hi, x, hx⟩ := origin
  let e := (originEvaluation (p := p) (σ := σ) (M := M) i).comp r.range.subtype
  obtain ⟨q, hq⟩ := exists_detected_of_operatorBasis B (sub_ne_zero.mpr diff)
    (e := e) (w := ⟨r x, ⟨x, rfl⟩⟩) hx
  obtain ⟨T, hT, act⟩ := operators q
  have red : (grid q).reduction = C.divisionClassReduction (p := p) hS (by omega : N ≠ 0) q :=
    (C.divisionClassReduction_apply hS _ q.out).symm.trans (congrArg _ q.out_eq')
  obtain ⟨u, hu⟩ := (grid q).eval_translation_section (red.symm ▸ hT) hi
  apply hq
  change originEvaluation i ((B q (v - w)).val) = 0
  rw [act, hu]
  change (u : IsLocalRing.ResidueField Oᵥ) *
    (v.val.val (fun _ ↦ (grid q).chart) _ (grid q).reduction.left -
      w.val.val (fun _ ↦ (grid q).chart) _ (grid q).reduction.left) = 0
  exact mul_eq_zero_of_right _ (sub_eq_zero.mpr (congrFun same q))

/-- At a division point the normalized analytic value of an integral section
is its coefficient in the integral chart through that point. -/
private theorem SignedCharts.arcEval_division (C : SignedCharts σ M E)
    {S : M.chart → PointFn M.X} (hS : M.line.IsSection S) {N : ℕ}
    (t : (C.torsionCharts hS).DivisionPoint p N) (x : (arcPower σ M p N).H0 Oᵥ) :
    C.arcEval x (realImage t.label) / C.basis (realImage t.label) t.chart ^ N =
      (x.val (fun _ ↦ t.chart) (.of Oᵥ) t.arcSection.left : ℂ) := by
  have hi : LandsIn (C.point (realImage t.label)) (M.line.opens t.chart) := by
    change LandsIn ((C.torsionCharts hS).point t.label) _
    rw [← t.generic]
    exact t.lands.comp _
  have land : LandsIn t.arcSection.left ((arcPower σ M p N).opens (fun _ ↦ t.chart)) :=
    (landsIn_iInf _).mpr fun _ ↦ landsIn_preimage.mpr (t.arcSection_projection ▸ t.lands)
  have point := C.arcExp_division hS t
  rw [C.arcEval_eq x _ _ hi, mul_div_cancel_left₀ _ (pow_ne_zero N (C.nonzero _ _ hi)), ← point]
  exact (x.prop.1.1 _ (CommRingCat.ofHom (embValRing (p := p)).subtype) t.arcSection.left land)

/-- A signed complex theta function comes from an integral section of the
powered line in its given frame. -/
def SignedCharts.IsIntegralThetaPower (C : SignedCharts σ M E) (p : ℕ) [Fact p.Prime] [PadicPlace p]
    {N : ℕ} (f : signedThetaPowerSpace E N) : Prop :=
  ∃ x : (arcPower σ M p N).H0 (embValRing (p := p)), ∀ z i, LandsIn (C.point z) (M.line.opens i) →
    f.val z = C.basis z i ^ N * x.val (fun _ ↦ i) (.of ℂ) (C.arcExp (p := p) z).left

open scoped Pointwise in
/-- The chart coefficients of a special-fibre section at the selected
division points, in the reductions of the original integral frames. -/
def SignedCharts.residueDivisionReadings (C : SignedCharts σ M E)
    {S : M.chart → PointFn M.X} (hS : M.line.IsSection S) (p N : ℕ) [Fact p.Prime] [PadicPlace p]
    {I : Type} (q : I → DivisionClasses E N) :
    let κ := IsLocalRing.ResidueField (embValRing (p := p))
    (fibrePower σ M p N).H0 κ →ₗ[κ] (I → κ) := by
  let κ := IsLocalRing.ResidueField (embValRing (p := p))
  let grid (i : I) := (C.torsionCharts hS).divisionPoint p (q i).out.val (q i).out.property
  exact
    { toFun := fun w q ↦ w.val (fun _ ↦ (grid q).chart) (.of κ) (grid q).reduction.left
      map_add' := fun _ _ ↦ rfl
      map_smul' := by
        intro a x
        funext q
        change (a • x).val _ _ _ = a * _
        rw [Variety.H0_smul, (grid q).reduction.w]
        have hid : Spec.preimage (𝟙 (Spec (.of κ))) = 𝟙 (CommRingCat.of κ) := by
          apply Spec.map_injective
          simp
        change (Spec.preimage (𝟙 (Spec (.of κ)))).hom a * _ = _
        rw [hid]
        rfl }

open scoped Pointwise in
/-- On one subset of the original division labels, chart evaluation
interpolates arbitrary local integral data and arbitrary complex data. The
same labels and frames identify the two section modules after scalar extension. -/
def SignedCharts.IsDivisionInterpolationAt (C : SignedCharts σ M E)
    {S : M.chart → PointFn M.X} (hS : M.line.IsSection S)
    (p N : ℕ) [Fact p.Prime] [PadicPlace p]
    (q : Fin (N ^ Fintype.card (InfinitePlace E × Unit)) ↪ DivisionClasses E N)
    (B : (arcPower σ M p N).H0 (embValRing (p := p)) ≃ₗ[embValRing (p := p)]
      (Fin (N ^ Fintype.card (InfinitePlace E × Unit)) → embValRing (p := p)))
    (A : signedThetaPowerSpace E N ≃ₗ[ℂ] (Fin (N ^ Fintype.card (InfinitePlace E × Unit)) → ℂ)) : Prop :=
  let O := embValRing (p := p)
  let I := Fin (N ^ Fintype.card (InfinitePlace E × Unit))
  (∀ i, let t := (C.torsionCharts hS).divisionPoint p (q i).out.val (q i).out.property
      (∀ x, B x i = x.val (fun _ ↦ t.chart) (.of O) t.arcSection.left) ∧
      ∀ f, A f i = f.val (realImage t.label) / C.basis (realImage t.label) t.chart ^ N) ∧
    (∀ f, C.IsIntegralThetaPower p f ↔ ∀ i, A f i ∈ O) ∧
    let r := specializePower (σ := σ) (M := M) (p := p) (N := N)
    let κ := IsLocalRing.ResidueField O
    let v := C.residueDivisionReadings hS p N q
    (∃ B : r.range ≃ₗ[κ] (I → κ), ∀ w, B w = v w.val) ∧
    (Function.Surjective r ↔ Function.Injective v)

open scoped Pointwise in
/-- Existence of one interpolation grid for the integral sections, their
reductions and the signed complex theta functions. -/
def SignedCharts.HasDivisionInterpolation (C : SignedCharts σ M E)
    {S : M.chart → PointFn M.X} (hS : M.line.IsSection S)
    (p N : ℕ) [Fact p.Prime] [PadicPlace p] : Prop :=
  ∃ q B A, C.IsDivisionInterpolationAt hS p N q B A

open scoped Pointwise in
/-- A full minor of the reduced division-point readings is invertible.
Lifting it gives interpolation in degree N over the entire valuation ring. -/
theorem SignedCharts.divisionInterpolation_of_markedUniformisation (C : SignedCharts σ M E)
    {S : M.chart → PointFn M.X} (hS : M.line.IsSection S)
    {A : Over (Spec (CommRingCat.of ℂ))} [AddObj A] [ModuleObj ℤ A]
    {π : (Over.map (complexBase σ)).obj A ⟶ M.group}
    (H : IsGroupBaseChange (R := ℤ) (complexBase σ) π) (u : Uniformisation A V₁)
    (hu : C.expMap = (complexPointEquiv H).toAddMonoidHom.comp u.expMap)
    {N : ℕ} {hN : 2 ≤ N} (basis : C.HasLiftableDivisionBasis hS p N hN)
    (origin : ∃ i, LandsIn (0 : 𝟙_ _ ⟶ specialFibre σ M p).left ((fibrePower σ M p N).opens i) ∧
      ∃ w : (arcPower σ M p N).H0 Oᵥ, originEvaluation i (specializePower w) ≠ 0)
    : C.HasDivisionInterpolation hS p N := by
  classical
  let κ := IsLocalRing.ResidueField Oᵥ
  let r := specializePower (σ := σ) (M := M) (p := p) (N := N)
  let grid (q : DivisionClasses E N) := (C.torsionCharts hS).divisionPoint p q.out.val q.out.property
  let d := N ^ Fintype.card (InfinitePlace E × Unit)
  let j : (arcPower σ M p N).H0 Oᵥ →ₗ[Oᵥ] signedThetaPowerSpace E N := C.arcTheta (p := p) (C.arcExp_holomorphic H u hu) N
  let e : signedThetaPowerSpace E N →ₗ[ℂ] (DivisionClasses E N → ℂ) :=
    { toFun := fun g q ↦ g.val (realImage (grid q).label) / C.basis (realImage (grid q).label) (grid q).chart ^ N
      map_add' := fun _ _ ↦ funext fun _ ↦ add_div ..
      map_smul' := fun _ _ ↦ funext fun _ ↦ mul_div_assoc .. }
  let l : (arcPower σ M p N).H0 Oᵥ →ₗ[Oᵥ] (DivisionClasses E N → Oᵥ) :=
    { toFun := fun x q ↦ x.val (fun _ ↦ (grid q).chart) (.of Oᵥ) (grid q).arcSection.left
      map_add' := fun _ _ ↦ rfl
      map_smul' := by
        intro a x
        funext q
        rw [Variety.H0_smul, (grid q).arcSection.w]
        simp [Over.tensorUnit_hom] }
  let red := (C.residueDivisionReadings hS p N id).comp r.range.subtype
  have inj : Function.Injective red := C.divisionValues_injective hS basis origin
  obtain ⟨finite, dim, _, _⟩ := basis
  let : FiniteDimensional κ r.range := finite
  let : Finite (DivisionClasses E N) := Nat.finite_of_card_ne_zero
    ((natCard_divisionClasses (E := E) (by omega : N ≠ 0)).trans_ne (pow_ne_zero _ (pow_ne_zero _ (by omega))))
  let b := (Module.finBasis κ r.range).reindex (finCongr dim)
  let : NeZero N := ⟨by omega⟩
  let : Nonempty (Fin (N ^ Fintype.card (InfinitePlace E × Unit))) := ⟨⟨0, pow_pos (by omega) _⟩⟩
  have ah : IsAppellHumbert (L := realLattice E Unit) (W E) (thetaMultiplier E) :=
    isAppellHumbert_realLattice (fun _ _ ↦ rfl)
  let : IsPosRiemann (N • W E) := isPosRiemann_fockForm.nsmul (NeZero.ne N)
  let := (ah.nsmul N).finite_thetaSpace
  choose v hv using fun i ↦ r.surjective_rangeRestrict (b i)
  have readings (i) : (fun q ↦ IsLocalRing.residue Oᵥ (l (v i) q)) = red (b i) := by
    rw [← hv]
    funext q
    exact ((grid q).specializePower_value (v i)).symm
  have indep : LinearIndependent κ (fun i q ↦ IsLocalRing.residue Oᵥ (l (v i) q)) := by
    rw [show (fun i q ↦ IsLocalRing.residue Oᵥ (l (v i) q)) = red ∘ b from funext readings]
    exact b.linearIndependent.map' red (LinearMap.ker_eq_bot.mpr inj)
  let D : Matrix (DivisionClasses E N) (Fin d) Oᵥ := Matrix.of fun q i ↦ l (v i) q
  obtain ⟨q, unit⟩ := exists_unit_evaluation_minor D indep
  have onto : Function.Surjective C.expMap := hu ▸ (complexPointEquiv H).surjective.comp u.surjective
  have injJ : Function.Injective j := fun _ _ eq ↦ C.arcEval_injective onto N (congrArg Subtype.val eq)
  obtain ⟨B, A, hB, hA⟩ := bases_of_full_rank_reduction Oᵥ j injJ r.rangeRestrict b v hv
    ((Fintype.card_fin _).trans (finrank_thetaPower N ah).symm)
  have uB : IsUnit (Matrix.of fun i t ↦ l (B t) (q i)).det := by
    simp_rw [hB]
    exact unit
  have uA : IsUnit (Matrix.of fun i t ↦ e (A t) (q i)).det := by
    have eq : (Matrix.of fun i t ↦ e (A t) (q i)) = (D.submatrix q id).map (embValRing (p := p)).subtype := by
      ext i t
      rw [Matrix.of_apply, hA]
      exact C.arcEval_division hS (grid (q i)) (v t)
    rw [eq]
    exact ((embValRing (p := p)).subtype.map_det (D.submatrix q id)) ▸ unit.map (embValRing (p := p)).subtype
  obtain ⟨B', hB'⟩ := equiv_of_unit_evaluation_minor B l q uB
  obtain ⟨A', hA'⟩ := equiv_of_unit_evaluation_minor A e q uA
  let ev := C.residueDivisionReadings hS p N q
  let restricted := ev.comp r.range.subtype
  have ontoRed : Function.Surjective restricted := by
    intro w
    choose a ha using fun i ↦ IsLocalRing.residue_surjective (R := Oᵥ) (w i)
    let x := B'.symm a
    refine ⟨⟨r x, x, rfl⟩, funext fun i ↦ ?_⟩
    change (r x).val (fun _ ↦ (grid (q i)).chart) _ (grid (q i)).reduction.left = w i
    rw [(grid (q i)).specializePower_value x]
    change IsLocalRing.residue Oᵥ (l x (q i)) = w i
    rw [← hB', show B' x = a from B'.apply_symm_apply a, ha]
  have equal : finrank κ r.range = finrank κ (Fin d → κ) := by rw [dim, Module.finrank_pi, Fintype.card_fin]
  have injRed := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank equal).2 ontoRed
  let E := LinearEquiv.ofBijective restricted ⟨injRed, ontoRed⟩
  have lift : Function.Surjective r ↔ Function.Injective ev := by
    constructor
    · intro all v w same
      obtain ⟨a, rfl⟩ := all v
      obtain ⟨b, rfl⟩ := all w
      exact congrArg Subtype.val (injRed (a₁ := r.rangeRestrict a) (a₂ := r.rangeRestrict b) same)
    · intro detect w
      obtain ⟨a,ha⟩ := ontoRed (ev w)
      obtain ⟨t, ht⟩ := a.property
      exact ⟨t, ht.trans (detect ha)⟩
  refine ⟨q, B', A', fun i ↦ ⟨fun x ↦ hB' x i, fun f ↦ hA' f i⟩, fun f ↦ ?_, ⟨E, fun _ ↦ rfl⟩, lift⟩
  have agree (x : (arcPower σ M p N).H0 Oᵥ) (i) : A' (j x) i = (B' x i : ℂ) := by
    rw [hA', hB']
    exact C.arcEval_division hS (grid (q i)) x
  constructor
  · rintro ⟨x, hx⟩ i
    have eq : j x = f := Subtype.ext (funext fun z ↦ (C.arcEval_eq x z _ (C.atChart_mem z)).trans
      (hx z _ (C.atChart_mem z)).symm)
    rw [← eq, agree]
    exact (B' x i).property
  · intro integral
    let x := B'.symm (fun i ↦ ⟨A' f i, integral i⟩)
    have eq : j x = f := A'.injective (funext fun i ↦ (agree x i).trans
      (congrArg (fun v : Fin d → Oᵥ ↦ (v i : ℂ)) (B'.apply_symm_apply _)))
    exact eq ▸ ⟨x, C.arcEval_eq x⟩

open scoped Pointwise in
/-- The finitely many chart readings on the tame division grid characterize
the integral lattice inside the full complex theta space. -/
theorem SignedCharts.integralThetaPower_iff_divisionValues (C : SignedCharts σ M E)
    {S : M.chart → PointFn M.X} (hS : M.line.IsSection S)
    {A : Over (Spec (CommRingCat.of ℂ))} [AddObj A] [ModuleObj ℤ A]
    {π : (Over.map (complexBase σ)).obj A ⟶ M.group}
    (H : IsGroupBaseChange (R := ℤ) (complexBase σ) π) (u : Uniformisation A V₁)
    (hu : C.expMap = (complexPointEquiv H).toAddMonoidHom.comp u.expMap)
    {N : ℕ} {hN : 2 ≤ N} (basis : C.HasLiftableDivisionBasis hS p N hN)
    (origin : ∃ i, LandsIn (0 : 𝟙_ _ ⟶ specialFibre σ M p).left ((fibrePower σ M p N).opens i) ∧
      ∃ w : (arcPower σ M p N).H0 Oᵥ, originEvaluation i (specializePower w) ≠ 0)
    (f : signedThetaPowerSpace E N) :
    C.IsIntegralThetaPower p f ↔ ∀ q : DivisionClasses E N,
      let t := (C.torsionCharts hS).divisionPoint p q.out.val q.out.property
      f.val (realImage t.label) / C.basis (realImage t.label) t.chart ^ N ∈ Oᵥ := by
  obtain ⟨q, _, A, values, lattice, _⟩ :=
    C.divisionInterpolation_of_markedUniformisation hS H u hu basis origin
  constructor
  · rintro ⟨x, hx⟩ a
    let t := (C.torsionCharts hS).divisionPoint p a.out.val a.out.property
    have eq : C.arcEval x = f.val := funext fun z ↦ (C.arcEval_eq x z _ (C.atChart_mem z)).trans
      (hx z _ (C.atChart_mem z)).symm
    change f.val (realImage t.label) / C.basis (realImage t.label) t.chart ^ N ∈ Oᵥ
    rw [← eq, C.arcEval_division hS t x]
    exact (x.val (fun _ ↦ t.chart) (.of Oᵥ) t.arcSection.left).property
  · intro all
    exact (lattice f).mpr fun i ↦ (values i).2 f ▸ all (q i)

open scoped Pointwise in
/-- A tame power has a projective presentation by the interpolation basis.
At its selected division sections the actual integral coordinates are the
coordinate vectors. -/
def SignedCharts.HasInterpolationCoordinates (C : SignedCharts σ M E)
    {S : M.chart → PointFn M.X} (hS : M.line.IsSection S)
    (p N : ℕ) [Fact p.Prime] [PadicPlace p] : Prop :=
  let O := embValRing (p := p)
  let I := Fin (N ^ Fintype.card (InfinitePlace E × Unit))
  let L := arcPower σ M p N
  ∃ (q : I ↪ DivisionClasses E N) (b : Basis I O (L.H0 O))
    (g : (arcGroup σ M p).left ⟶ ProjSpace I),
    L.picClass = ((ProjSpace.hyperplaneBundle I).pull g).picClass ∧
    (∀ i (R : CommRingCat) (x : Spec R ⟶ (arcGroup σ M p).left), LandsIn x (L.opens i) →
      ((ProjSpace.hyperplaneBundle I).pull g).IsHomogeneousCoords x (fun j ↦ (b j).val i R x)) ∧
    (∀ i j, let t := (C.torsionCharts hS).divisionPoint p (q i).out.val (q i).out.property
      (b j).val (fun _ ↦ t.chart) (.of O) t.arcSection.left = if j = i then 1 else 0) ∧
    ∃ A, C.IsDivisionInterpolationAt hS p N q b.equivFun A

open scoped Pointwise in
theorem SignedCharts.interpolationCoordinates_of_divisionInterpolation (C : SignedCharts σ M E)
    {S : M.chart → PointFn M.X} (hS : M.line.IsSection S) {N : ℕ} (hN : 2 ≤ N)
    (par : Pic.ParallelogramLaw (A := M.group) M.line.picClass)
    (hv : reducedPowerSection (σ := σ) (M := M) (p := p) (N := 1) hS ≠ 0)
    (interp : C.HasDivisionInterpolation hS p N) : C.HasInterpolationCoordinates hS p N := by
  classical
  let I := Fin (N ^ Fintype.card (InfinitePlace E × Unit))
  let L := arcPower σ M p N
  obtain ⟨q, u, A, same⟩ := interp
  have reads := same.1
  let b := Basis.ofEquivFun u
  obtain ⟨T, _, s, gen⟩ := exists_generators_arcPower hS par hN hv
  have generates (i) (k : Type) [Field k] (x : Spec (.of k) ⟶ (arcGroup σ M p).left)
      (hx : LandsIn x (L.opens i)) : ∃ j, (b j).val i _ x ≠ 0 := by
    obtain ⟨j, hj⟩ := gen i k x hx
    by_contra! all
    let Z : Submodule Oᵥ (L.H0 Oᵥ) :=
      { carrier := {v | v.val i (.of k) x = 0}
        zero_mem' := rfl
        add_mem' := fun {a b} ha hb ↦ by change a.val i _ x + b.val i _ x = 0; rw [ha, hb, add_zero]
        smul_mem' := fun a v h ↦ by change (a • v).val i _ x = 0; rw [Variety.H0_smul, h, mul_zero] }
    have le : Submodule.span Oᵥ (Set.range b) ≤ Z := Submodule.span_le.mpr (Set.range_subset_iff.mpr all)
    exact hj (le (b.mem_span (s j)))
  obtain ⟨f, cls, coords⟩ := L.exists_picClass_eq_pull_hyperplane (𝟙 _)
    (fun j ↦ (b j).property.1) (fun i k _ t h ↦ generates i k (t ≫ 𝟙 _) h)
  have hb : b.equivFun = u := Basis.equivFun_ofEquivFun u
  refine ⟨q, b, f, cls, coords, fun i j ↦ ?_, A, hb.symm ▸ same⟩
  dsimp only
  rw [← (reads i).1 (b j)]
  rw [← hb, b.equivFun_self]

open scoped Pointwise in
/-- An integral power section generating at the origin detects the unit on the signed
division grid. Only the space of liftable sections enters the dimension argument. -/
theorem SignedCharts.exists_unit_ratShift_of_liftable_origin (C : SignedCharts σ M E)
    {S : M.chart → PointFn M.X} (hS : M.line.IsSection S)
    (par : Pic.ParallelogramLaw (A := M.group) M.line.picClass)
    {A : Over (Spec (CommRingCat.of ℂ))} [AddObj A] [ModuleObj ℤ A]
    {π : (Over.map (complexBase σ)).obj A ⟶ M.group}
    (H : IsGroupBaseChange (R := ℤ) (complexBase σ) π) (u : Uniformisation A V₁)
    (hu : C.expMap = (complexPointEquiv H).toAddMonoidHom.comp u.expMap)
    {N : ℕ} (hN : 2 ≤ N) (hp : p.Coprime N)
    (hv : reducedPowerSection (σ := σ) (M := M) (p := p) (N := 1) hS ≠ 0)
    (origin : ∃ i, LandsIn (0 : 𝟙_ _ ⟶ specialFibre σ M p).left ((fibrePower σ M p N).opens i) ∧
      ∃ w : (arcPower σ M p N).H0 Oᵥ, originEvaluation i (specializePower w) ≠ 0) :
    ∃ γ : Unit → E, (N : E) • γ ∈ idealLattice E Unit ∧
      ‖ιₚ (ratShift γ (C.sectionFunction S) 0)‖ = 1 := by
  classical
  let r := specializePower (σ := σ) (M := M) (p := p) (N := N)
  let grid (q : DivisionClasses E N) := (C.torsionCharts hS).divisionPoint p q.out.val q.out.property
  obtain ⟨q, B, _, reading, _⟩ := C.divisionInterpolation_of_markedUniformisation
    hS H u hu (C.exists_liftableDivisionBasis hS par H u hu hN hp hv) origin
  obtain ⟨x, a, ha, hval⟩ := (fibre_tests_of_nonzero_reduction hS par hN hv).1
  let v := arcPowerSection (N := N) (σ := σ) (p := p) hS
  have hne : r v ≠ 0 := (specializePower_section hS).trans_ne (reducedPowerSection_ne_zero hS ha hval)
  let b := Basis.ofEquivFun B
  have nonzero : ∃ j, (grid (q j)).value ≠ 0 := by
    by_contra! zero
    have vanish (i) : IsLocalRing.residue Oᵥ (B v i) = 0 := by
      rw [(reading i).1 v, ← (grid (q i)).specializePower_value v, specializePower_section hS,
        (grid (q i)).reducedPowerSection_value hS, zero, zero_pow (by omega : N ≠ 0)]
    apply hne
    have eq := congrArg r (b.sum_equivFun v)
    simpa only [map_sum, map_smulₛₗ, Basis.equivFun_ofEquivFun, b, vanish, zero_smul, Finset.sum_const_zero] using eq.symm
  obtain ⟨i, hres⟩ := nonzero
  let j := q i
  have hn : N ≠ 0 := by omega
  exact ⟨_, (grid j).period, (grid j).norm_ratShift_eq_one_of_value_ne_zero hn hS hres⟩

/-- The signed integral section has a unit reading on the square division grid at an odd
prime, and on the cube division grid at two. Only liftable sections enter the rank bound. -/
theorem SignedCharts.exists_unit_ratShift_of_markedUniformisation (C : SignedCharts σ M E)
    {S : M.chart → PointFn M.X} (hS : M.line.IsSection S)
    (par : Pic.ParallelogramLaw (A := M.group) M.line.picClass)
    {A : Over (Spec (CommRingCat.of ℂ))} [AddObj A] [ModuleObj ℤ A]
    {π : (Over.map (complexBase σ)).obj A ⟶ M.group}
    (H : IsGroupBaseChange (R := ℤ) (complexBase σ) π) (u : Uniformisation A V₁)
    (hu : C.expMap = (complexPointEquiv H).toAddMonoidHom.comp u.expMap)
    (hv : reducedPowerSection (σ := σ) (M := M) (p := p) (N := 1) hS ≠ 0) :
    let N : ℕ := if p = 2 then 3 else 2
    ∃ γ : Unit → E, (N : E) • γ ∈ idealLattice E Unit ∧ ‖ιₚ (ratShift γ (C.sectionFunction S) 0)‖ = 1 := by
  intro N
  have hN : 2 ≤ N := by dsimp [N]; split <;> decide
  have hp : p.Coprime N := by
    by_cases h : p = 2
    · simpa [N, h] using (by decide : Nat.Coprime 2 3)
    · simpa [N, h] using (Nat.coprime_primes (Fact.out : p.Prime) Nat.prime_two).2 h
  exact C.exists_unit_ratShift_of_liftable_origin hS par H u hu hN hp hv
    (exists_liftable_origin_of_nonzero_reduction hS par hN hv)

end ERH.VacuumDescent.CubicalFibreModel
