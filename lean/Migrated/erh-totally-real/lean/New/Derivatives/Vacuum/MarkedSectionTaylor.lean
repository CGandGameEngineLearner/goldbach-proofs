import New.Derivatives.Vacuum.MarkedTranslationLift
import New.Derivatives.Vacuum.MarkedSectionGerms

/-! # Taylor series of the signed section in an integral formal chart

A complex formal point is compared with the Lie uniformisation on regular
functions alone. The section and its translating denominator may vary. The
readings along complex lines identify the actual multivariate Weil jet.
-/

noncomputable section
namespace New.MarkedFrame

open CategoryTheory AlgebraicGeometry NumberField MvPowerSeries Filter
open scoped Topology

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- Restriction to the line with direction v, with its formal parameter at zero. -/
def alongLine (v : X → ℂ) : MvPowerSeries X ℂ →+* PowerSeries ℂ :=
  (rename fun _ : X ↦ ()).toRingHom.comp (rescale v)

/-- Compatibility of one complex formal point with the marked uniformisation.
The test is on regular functions on the model and is independent of the line
bundle and of all torsion translates. -/
def ReadsMarkedGerms {S : Scheme.{0}} (e : (X → ℂ) → (Spec (CommRingCat.of ℂ) ⟶ S))
    (t : X → ℂ) (x : Spec (CommRingCat.of (MvPowerSeries X ℂ)) ⟶ S) : Prop :=
  ∀ {U : S.Opens} (g : PointFn S), g.IsRegularOn U → LandsIn (e 0) U → LandsIn x U →
    ∀ v : X → ℂ, alongLine v (g _ x) =
      taylorAtZero (fun z : ℂ ↦ g _ (e (z • (t * v))))

theorem alongLine_eq_subst (v : X → ℂ) (S : MvPowerSeries X ℂ) :
    alongLine v S = S.subst (fun i ↦ linearSeries fun _ : Unit ↦ v i) := by
  simp [alongLine, linearSeries, subst_comp_subst_apply, rename_eq_subst,
    rescale_eq_subst, subst_smul, subst_X, hasSubst_of_constantCoeff_zero]

/-- Equal analytic germs have the same derivative in every order at zero. -/
theorem taylorAtZero_eq_of_germ {g h : ℂ → ℂ} (heq : g =ᶠ[𝓝 0] h) :
    taylorAtZero g = taylorAtZero h := by
  obtain ⟨U,hU,hopen,h0⟩ := mem_nhds_iff.mp heq
  ext m
  rw [coeff_taylorAtZero, coeff_taylorAtZero]
  exact congrArg (· / (m.factorial : ℂ)) (Set.EqOn.iteratedDeriv_of_isOpen (s := U) hU hopen m h0)

variable {E n O κ : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
    [CommRing O] [ValuativeArc O] {A : Over (Spec ⟨O⟩)} [IsAbelianScheme A]
    (U : Uniformisation A (InfinitePlace E × n → ℂ))
    {L : LineBundle A.left κ} {χ : (InfinitePlace E × n → ℂ) → ℂ}
    {θ : (InfinitePlace E × n → ℂ) → κ → ℂ} {B : ThetaTori.LatticeForm U.lattice}

/-- On a chart of the integral section at a diagonal CM level, its actual marked jet is
the product of the analytic frame germ with the regular section coordinate
at the formal point. The section itself may vanish at the identity. -/
theorem jetSeriesPi_eq_frame_mul_section_diagonal (W : Space E n 1) {φ : 𝒮 W} (hφ : φ ∈ W.finitePart)
    (d : InfinitePlace E → ℂ) (t : InfinitePlace E → ℂ)
    (H : HasThetaCoords U.lattice (atGeneric U.expMap) L B χ θ)
    (s : L.H0 O) (i : κ) (hi : θ 0 i ≠ 0)
    (x : Spec (CommRingCat.of (MvPowerSeries (InfinitePlace E × n) ℂ)) ⟶ A.left)
    (hx : LandsIn x (L.opens i)) (hread : ReadsMarkedGerms (atGeneric U.expMap) (fun z ↦ t z.1) x)
    (F : MvPowerSeries (InfinitePlace E × n) ℂ)
    (hF : ∀ v, alongLine v F = taylorAtZero (fun c : ℂ ↦ θ (c • ((fun z ↦ t z.1) * v)) i))
    (hsec : ∀ z, θ z i ≠ 0 → s.val i _ (atGeneric U.expMap z) = Space.entireTheta φ (fun x ↦ d x.1 * z x) / θ z i) :
    W.jetSeriesPi (fun τ ↦ d τ * t τ) φ = F * s.val i _ x := by
  have h0 := ((H.hasFieldCoords 0).landsIn_iff_isUnit i).2 (isUnit_iff_ne_zero.mpr hi)
  apply mvPowerSeries_eq_of_forall_line
  intro v
  let w : InfinitePlace E × n → ℂ := (fun z ↦ t z.1) * v
  let path (c : ℂ) := c • w
  have hp : AnalyticAt ℂ path 0 := by dsimp [path]; fun_prop
  have hθ : AnalyticAt ℂ (fun c ↦ θ (path c) i) 0 :=
    ((differentiable_of_mem_thetaSpace (H.mem_thetaSpace i)).comp
      (show Differentiable ℂ path by dsimp [path]; fun_prop)).analyticAt 0
  have hs : AnalyticAt ℂ (fun c ↦ s.val i _ (atGeneric U.expMap (path c))) 0 := by
    have hg := ((U.holomorphicAt 0) (s.prop.1.1 i) h0).2
    exact hg.comp_of_eq hp (by simp [path])
  change alongLine v _ = alongLine v _
  rw [alongLine_eq_subst, ← Space.taylor_line_eq_subst_jetSeriesPi hφ, map_mul, hF,
    hread _ (s.prop.1.1 i) h0 hx]
  change _ = taylorAtZero (fun c ↦ θ (path c) i) * taylorAtZero (fun c ↦ s.val i _ (atGeneric U.expMap (path c)))
  rw [← taylorAtZero_mul hθ hs]
  apply taylorAtZero_eq_of_germ
  filter_upwards [hθ.continuousAt.eventually_ne (by simpa [path] using hi)] with c hc
  have heq := (div_eq_iff hc).mp (hsec (path c) hc).symm
  have hz : (fun z : InfinitePlace E × n ↦ d z.1 * t z.1 * (c * v z)) = fun z ↦ d z.1 * path c z := by
    funext z
    simp [path, w, Pi.mul_apply, mul_assoc, mul_left_comm]
  rw [hz, heq, mul_comm]

/-- On a chart of the integral section at level q, its actual marked jet is
the product of the analytic frame germ with the regular section coordinate
at the formal point. The section itself may vanish at the identity. -/
theorem jetSeriesPi_eq_frame_mul_section (W : Space E n 1) {φ : 𝒮 W} (hφ : φ ∈ W.finitePart)
    (q : ℕ) (t : InfinitePlace E → ℂ)
    (H : HasThetaCoords U.lattice (atGeneric U.expMap) L B χ θ)
    (s : L.H0 O) (i : κ) (hi : θ 0 i ≠ 0)
    (x : Spec (CommRingCat.of (MvPowerSeries (InfinitePlace E × n) ℂ)) ⟶ A.left)
    (hx : LandsIn x (L.opens i)) (hread : ReadsMarkedGerms (atGeneric U.expMap) (fun z ↦ t z.1) x)
    (F : MvPowerSeries (InfinitePlace E × n) ℂ)
    (hF : ∀ v, alongLine v F = taylorAtZero (fun c : ℂ ↦ θ (c • ((fun z ↦ t z.1) * v)) i))
    (hsec : ∀ z, θ z i ≠ 0 → s.val i _ (atGeneric U.expMap z) = Space.entireTheta φ (q • z) / θ z i) :
    W.jetSeriesPi (fun τ ↦ (q : ℂ) * t τ) φ = F * s.val i _ x := by
  apply jetSeriesPi_eq_frame_mul_section_diagonal U W hφ (fun _ ↦ (q : ℂ)) t H s i hi x hx hread F hF
  have hq (z : InfinitePlace E × n → ℂ) : q • z = fun x ↦ (q : ℂ) * z x :=
    funext fun x ↦ by simp [Pi.smul_apply, nsmul_eq_mul]
  simpa only [hq] using hsec

end New.MarkedFrame

namespace New.MarkedFrame

open CategoryTheory AlgebraicGeometry MvPowerSeries NumberField

variable {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {X Y : Type} [Fintype X] [Fintype Y] {S : Scheme.{0}}

/-- Two readings of a marked formal point, compared as morphisms. The
complex reading uses the Lie coordinates and the integral reading uses the
coordinates of the formal group law. -/
structure MatchedFormalPoint (e : (X → ℂ) → (Spec (CommRingCat.of ℂ) ⟶ S))
    (t : X → ℂ) (p : ℕ) [Fact p.Prime] [PadicPlace p] (Y : Type) [Fintype Y] where
  complexPoint : Spec (CommRingCat.of (MvPowerSeries X ℂ)) ⟶ S
  reads : ReadsMarkedGerms e t complexPoint
  integralPoint : Spec (CommRingCat.of (MvPowerSeries Y (valRingCp p))) ⟶ S
  param : Y → MvPowerSeries X ℂ_[p]
  centered : ∀ y, constantCoeff (param y) = 0
  law : Y → MvPowerSeries (Fin 2 × Y) (valRingCp p)
  addition : ∀ y, pull (fun (_ : Fin 2) (_ : X) ↦ (1 : ℂ_[p])) (param y) =
    (seriesToCp (law y)).subst (block param)
  tangent : ∀ i y, ‖constantCoeff (pderiv i (param y))‖ ≤ 1
  compare : specMap (MvPowerSeries.map (σ := X) ιₚ) ≫ complexPoint =
    specMap (coordinatePullback param centered) ≫ integralPoint

variable {e : (X → ℂ) → (Spec (CommRingCat.of ℂ) ⟶ S)} {a : X → ℂ}

/-- Regular functions read at the complex exponential have integral
marked derivatives if the two formal points agree after base change. -/
theorem MatchedFormalPoint.regular_mem (M : MatchedFormalPoint e a p Y)
    {V : S.Opens} {g : PointFn S} (hg : g.IsRegularOn V)
    (hc : LandsIn M.complexPoint V) (hi : LandsIn M.integralPoint V) :
    (MvPowerSeries.map ιₚ) (g _ M.complexPoint) ∈
      (SmoothChart.ofGroupLaw M.param M.centered M.law M.addition M.tangent).ring := by
  have hbase : g _ (specMap (MvPowerSeries.map (σ := X) ιₚ) ≫ M.complexPoint) =
      (MvPowerSeries.map ιₚ) (g _ M.complexPoint) :=
    hg (CommRingCat.ofHom (MvPowerSeries.map (σ := X) ιₚ)) M.complexPoint hc
  rw [← hbase, M.compare]
  exact SmoothChart.regular_value_mem _ _ _ _ _ _ hg hi

variable {E n O κ ι : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
    [CommRing O] [ValuativeArc O] {A : Over (Spec ⟨O⟩)} [IsAbelianScheme A]
    {U : Uniformisation A (InfinitePlace E × n → ℂ)} {L : LineBundle A.left κ}

open Variety in
/-- One coordinate on the cleared line, together with the unshifted integral
section. The comparison of this coordinate with the fixed marked frame is
by a local integral unit. The input is independent of the translating point. -/
structure ClearedThetaChart (W : Space E n 1) (φ : 𝒮 W) (U : Uniformisation A (InfinitePlace E × n → ℂ))
    (L : LineBundle A.left κ) (q : ℕ) (t : InfinitePlace E → ℂ)
    (f : (MvPowerSeries (InfinitePlace E × n) ℂ_[p])ˣ) (ι Y : Type) [Fintype Y] where
  line : LineBundle A.left ι
  char : (InfinitePlace E × n → ℂ) → ℂ
  theta : (InfinitePlace E × n → ℂ) → ι → ℂ
  coords : HasThetaCoords U.lattice (atGeneric U.expMap) line
    (pullForm (q • ContinuousLinearMap.id ℂ _) (fockForm _)) char theta
  pulled : line.picClass = (L.pull (q • 𝟙 A).left).picClass
  periodChar : ∀ l ∈ U.lattice, IsOfFinOrder (char l)
  baseSection : (fun z ↦ Space.entireTheta φ (q • z)) ∈ LinearMap.range (thetaEval coords)
  point : MatchedFormalPoint (atGeneric U.expMap) (fun z ↦ t z.1) p Y
  index : ι
  nonzero : theta 0 index ≠ 0
  complexOpen : LandsIn point.complexPoint (line.opens index)
  integralOpen : LandsIn point.integralPoint (line.opens index)
  series : MvPowerSeries (InfinitePlace E × n) ℂ
  readsFrame : ∀ v, alongLine v series =
    taylorAtZero (fun c : ℂ ↦ theta (c • ((fun z ↦ t z.1) * v)) index)
  frameUnit : (MvPowerSeries Y (valRingCp p))ˣ
  frame_eq : series.map ιₚ = rescale (fun _ ↦ (q : ℂ_[p])) (f : _) *
    coordinatePullback point.param point.centered frameUnit

/-- Every signed translate cleared by q factors through the same normalized
frame. The smooth factor is the pulled back integral coordinate of its actual
translated section times the local change of frame. -/
theorem ClearedThetaChart.factor_translate (W : Space E n 1) [W.IsStd] {φ : 𝒮 W}
    (hφ : φ ∈ W.finitePart) (hΛ : U.lattice = realLattice E n) (hpar : L.picClass.ParallelogramLaw)
    {q : ℕ} (hq : q ≠ 0) {t : InfinitePlace E → ℂ} {f : (MvPowerSeries (InfinitePlace E × n) ℂ_[p])ˣ}
    (C : ClearedThetaChart W φ U L q t f ι Y) (γ : n → E) (hγ : q • γ ∈ idealLattice E n) :
    ∃ H ∈ (SmoothChart.ofGroupLaw C.point.param C.point.centered C.point.law C.point.addition C.point.tangent).ring,
      (W.jetSeriesPi (fun τ ↦ (q : ℂ) * t τ) (W.finHeisenbergOp (finiteImage γ) φ)).map ιₚ =
        rescale (fun _ ↦ (q : ℂ_[p])) (f : _) * H := by
  obtain ⟨s,hs⟩ := Variety.exists_section_finHeisenbergOp_of_cleared_model W U hΛ q hq C.coords
    C.pulled hpar C.periodChar C.baseSection γ hγ
  have hj := jetSeriesPi_eq_frame_mul_section U W (W.finHeisenbergOp_mem_finitePart _ hφ)
    q t C.coords s C.index C.nonzero C.point.complexPoint C.complexOpen C.point.reads C.series C.readsFrame
    (hs C.index)
  refine ⟨_, Subring.mul_mem _
    (SmoothChart.ofGroupLaw_mem _ _ _ _ _ (C.frameUnit : MvPowerSeries Y (valRingCp p)))
    (C.point.regular_mem (s.prop.1.1 C.index) C.complexOpen C.integralOpen), ?_⟩
  rw [hj, map_mul, C.frame_eq, mul_assoc]

end New.MarkedFrame

namespace New.Parameters

open NumberField MarkedFrame MvPowerSeries CategoryTheory AlgebraicGeometry

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : Parameters k}
    {s p : ℕ} [Fact p.Prime] [PadicPlace p] {n : Type} [Fintype n] [DecidableEq n]
    (W : Space (P.E s) n 1) [W.IsStd]
    {O κ : Type} [CommRing O] [ValuativeArc O] {A : Over (Spec ⟨O⟩)} [IsAbelianScheme A]
    (U : Uniformisation A (P.Φ s × n → ℂ)) {L : LineBundle A.left κ}

/-- For a rational level N, cleared models at cofinally many prime-to-p
multiples of N suffice for every finite adelic translate. The presentation
can change with the level. Only the unshifted vacuum is supplied. -/
theorem hasSmoothMarkedTranslates_of_cleared_models
    (hΛ : U.lattice = realLattice (P.E s) n) (hpar : L.picClass.ParallelogramLaw)
    {N : ℕ} (hN : N ≠ 0) {t : P.Φ s → ℂ} {f : (MvPowerSeries (P.Φ s × n) ℂ_[p])ˣ}
    {ι Y : ℕ → Type} [∀ q, Fintype (Y q)]
    (hmodels : ∀ m, p.Coprime m → ∃ b, p.Coprime b ∧
      Nonempty (ClearedThetaChart W (intVacuum W) U L (b * m * N) t f (ι (b * m * N)) (Y (b * m * N)))) :
    HasSmoothMarkedTranslates W t (N : 𝓞 (P.E s)) f (SmoothChart.maximal p _) := by
  apply hasSmoothMarkedTranslates_of_rational
  intro γ m hm hγ
  obtain ⟨b,hb,⟨C⟩⟩ := hmodels m hm
  have hbm : p.Coprime (b * m) := hb.mul_right hm
  have hbm0 : b * m ≠ 0 := fun h ↦ (Fact.out : p.Prime).ne_one (by simpa [h] using hbm)
  have hγ' : (m * N) • γ ∈ idealLattice (P.E s) n := by
    apply mem_idealLattice.mpr
    intro i
    change finiteImage id (((m * N) • γ) i) ∈ Ô (P.E s)
    simpa [Pi.smul_apply, nsmul_eq_mul, Nat.cast_mul, mul_assoc] using hγ i
  have hcleared : (b * m * N) • γ ∈ idealLattice (P.E s) n := by
    rw [mul_assoc, mul_smul]
    exact (idealLattice _ _).nsmul_mem hγ' _
  obtain ⟨H,hH,heq⟩ := C.factor_translate W (W.finitePart.smul_mem _ W.vacElem_mem_finitePart)
    hΛ hpar (mul_ne_zero hbm0 hN) γ hcleared
  let u (_ : P.Φ s × n) : ℂ_[p] := (b * m : ℕ)
  apply SmoothChart.exists_factor_of_rescale _ u (fun _ ↦ hbm.norm_natCast_eq_one ℂ_[p]) hH
  have hs (τ) : ((b * m * N : ℕ) : ℂ) * t τ = ((b * m : ℕ) : ℂ) * ((N : ℂ) * t τ) := by
    simp [mul_assoc]
  simp_rw [hs] at heq
  rw [W.jetSeriesPi_mul_eq_rescale (fun _ ↦ ((b * m : ℕ) : ℂ)), map_rescale] at heq
  rw [rescale_rescale]
  simpa [intVacuum, u, Pi.mul_def, Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using heq

/-- **One-shot rank-one marked derivative integrality from cleared physical models and frame
comparisons (`erh-22` `#1670`):** composes `hasSmoothMarkedTranslates_of_cleared_models` with
`integralMarkedTranslateDerivatives_of_comparisons`, directly supplying the `h₁` hypothesis of
`SpanningForms.exists_span_short_lifts_eq_top_of_rankOne` for any per-place source profile `t`. -/
theorem integralMarkedTranslateDerivatives_of_cleared_models
    (hΛ : U.lattice = realLattice (P.E s) n) (hpar : L.picClass.ParallelogramLaw)
    {N : ℕ} (hN : N ≠ 0) {t : P.Φ s → ℂ} {χ : P.Φ s × n → P.E s →+* ℂ}
    {f : (MvPowerSeries (P.Φ s × n) ℂ_[p])ˣ}
    (G : Comparisons P s p χ f)
    {ι Y : ℕ → Type} [∀ q, Fintype (Y q)]
    (hmodels : ∀ m, p.Coprime m → ∃ b, p.Coprime b ∧
      Nonempty (ClearedThetaChart W (intVacuum W) U L (b * m * N) t f (ι (b * m * N)) (Y (b * m * N)))) :
    IntegralMarkedTranslateDerivatives (p := p) W t (N : 𝓞 (P.E s)) P.markedDiscrClearer :=
  integralMarkedTranslateDerivatives_of_comparisons W G (SmoothChart.maximal p _)
    (hasSmoothMarkedTranslates_of_cleared_models W U hΛ hpar hN hmodels)

end New.Parameters
