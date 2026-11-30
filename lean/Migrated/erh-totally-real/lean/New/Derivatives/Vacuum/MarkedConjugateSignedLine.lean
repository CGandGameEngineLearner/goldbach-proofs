import New.Derivatives.Vacuum.MarkedConjugateGraph

/-! # The signed line of the conjugate period presentation -/

noncomputable section

open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Variety New.Space New.Arakelov New.ThetaTori
open ERH.VacuumDescent.AppellHumbertLine Complex
open scoped Classical MonoidalCategory

namespace ERH.VacuumDescent.CubicalFibreModel

/-- The graph characteristic depends only on the trace-one operator modulo two
on the integral period lattice. -/
theorem canonicalMultiplier_cm_congr {E : Type} [Field E] [CMType E] [WeilData E]
    {a b : 𝓞 E} (h : (2 : 𝓞 E) ∣ a-b) {l : InfinitePlace E × Unit → ℂ} (hl : l ∈ realLattice E Unit) :
    canonicalMultiplier (fockForm _) (cmActionFock E Unit a) l =
      canonicalMultiplier (fockForm _) (cmActionFock E Unit b) l := by
  obtain ⟨d,hd⟩ := h
  let F := cmActionFock E Unit
  let H := fockForm (InfinitePlace E × Unit)
  have herm := isHermitianAction_realLattice E Unit
  obtain ⟨n,hn⟩ := herm.riemannForm_integral _ (herm.map_mem d l hl) l hl
  have ha : a = b + (d+d) := by rw [two_mul] at hd; linear_combination hd
  have move : F a l = F b l + (F d l + F d l) := by rw [ha]; simp [F]
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  refine ⟨n, ?_⟩
  change (Real.pi : ℂ) * Complex.I * (H.riemannForm (F a l) l : ℝ) =
    _ + n * (2 * Real.pi * Complex.I)
  rw [move]
  simp only [map_add,LinearMap.add_apply,Complex.ofReal_add]
  change (H.riemannForm (F d l) l : ℝ) = n at hn
  rw [hn, Complex.ofReal_intCast]
  ring

/-- Equivariance on the integral projection gives equivariance of the
exponential in the actual geometric fibre. -/
theorem cm_on_fibre {K R V : Type} [Field K] [Ring R] [FinComplexSpace V] {ι : K →+* ℂ}
    {M : CubicalFibreModel (Spec (of (𝓞 K)))} [ModuleObj R M.group]
    (u : Uniformisation ((Over.pullback (complexBase ι)).obj M.group) V) (a : R) (A : V → V)
    (cm : ∀ z, markedExpMap (M := M) u (A z) = a • markedExpMap u z) (z : V) :
    u.expMap (A z) = a • u.expMap z := by
  let H := isGroupBaseChange_counit (A := M.group) (O := R) (complexBase ι)
  apply H.pointEquiv.injective
  apply (cancel_epi (complexBaseIso ι).hom).mp
  rw [map_smul,ModuleObj.comp_smul]
  exact cm z

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
  {P : Parameters k} {s : ℕ} {TM : ThetaModel P s} {S : MarkedPrincipalCMStage P s TM.K}
  {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left,U)} {η : TM.K →+* ℂ}
  {lift : ℂ ≃+* ℂ} {tangent : Matrix (P.Φ s) (P.Φ s) ℂ}
local notation "Eₛ" => P.E s
local notation "σ₀" => lift
local notation "Eη" => WithPlaceEmbedding Eₛ (@CMType.toPlaceEmbedding Eₛ _ (CMType.conjBy σ₀))

/-- The graph Picard law singles out the signed frame of the actual
conjugate line. The same calibrated periods are used to compute its
polarization on torsion and its multiplier on the integral lattice. -/
theorem MarkedPrincipalCMStage.Periods.WeilPresentation.signedCharts
    {T : S.Periods (TM := TM) w η lift tangent} (W : T.WeilPresentation)
    (powers : HasMarkedThetaPowers (E := Eₛ) S.principal S.uniformisation)
    (cal : ∀ x : Unit → 𝔸f Eₛ, specMap (σ₀).toRingHom ≫
      (markedTorsionPoint (M := S.principal.model S.parallelogram) S.uniformisation S.lattice (torsionClass x)).left =
      (T.idealTorsion (torsionClass x)).left) :
    letI := W.weil
    let u := T.uniformisation.ofLinearEquiv (T.fockCoordinates W.correction)
    ∃ C : SignedCharts η (S.principal.model S.parallelogram) Eη, C.expMap = markedExpMap u := by
  let := W.weil
  let M := S.principal.model S.parallelogram
  let a := traceOneStarInt Eₛ
  let B := cmActionFock Eη Unit (show 𝓞 Eη from a)
  let u := T.uniformisation.ofLinearEquiv (T.fockCoordinates W.correction)
  let H := fockForm (InfinitePlace Eη × Unit)
  let t := atGeneric (O := ℂ) u.expMap
  let L := S.principal.line.pull ((Over.mapPullbackAdj (complexBase η)).counit.app S.principal.group).left
  have lat := T.fockLattice W.correction W.ideal
  have par := parallelogramLaw_baseChange (isGroupBaseChange_counit (A := S.principal.group) (O := ℤ)
    (complexBase η)) S.parallelogram
  obtain ⟨χ,F,data,shift⟩ := exists_referenceFrame_of_fibrePairing u lat par (W.fibrePairing cal)
  let := S.action
  let : ModuleObj (𝓞 Eₛ) M.group := S.action
  have native := cm_on_fibre (M := M) S.uniformisation a _ (S.cm_marked a)
  have target := cm_on_fibre (M := M) u a B (T.fockCM W.correction a)
  obtain ⟨b,c,hb,hc,pic⟩ := conjugate_scalar_graph S.principal.line σ₀ T.onBase
    S.uniformisation u a _ B native target powers.1
  have herm := isHermitianAction_realLattice Eη Unit
  have adj (x y) : H (B x) y + H x (B y) = H x y := by
    have h := herm.adjoint (show 𝓞 Eη from a) x y
    have starA : star (show 𝓞 Eη from a) = 1 - (show 𝓞 Eη from a) := star_traceOneStarInt Eₛ
    rw [starA, map_sub, map_one] at h
    change H (B x) y = H x (y - B y) at h
    rw [h,map_sub]; abel
  obtain ⟨D, signed⟩ := exists_traceOne_graph_frame (L := L) (M := L) (t := t) H data B
    (herm.map_mem a) adj b c hb hc pic u.holomorphicAt (lat ▸ u.atGeneric_add_of_mem) F (by
      intro l hl
      refine ⟨χ l * exp (H l l / 2), mul_ne_zero (data.ne_zero hl) (exp_ne_zero _), fun z i hi ↦ ?_⟩
      rw [shift l hl z i hi, exp_add]; ring)
  obtain ⟨C,he,_⟩ := exists_signedCharts_of_frame M u lat D (by
    intro γ hγ z i hi
    have hl := mem_realLattice.mpr ⟨γ,hγ,rfl⟩
    have congr := canonicalMultiplier_cm_congr (E := Eη) W.traceModTwo hl
    have eqn := signed (realImage γ) hl z i hi
    dsimp only [B] at eqn
    rw [← congr,canonicalMultiplier_realImage (cmActionFock_traceOneStarInt Eη Unit)] at eqn
    exact eqn)
  exact ⟨C,he⟩

private theorem hasVacuumThetaDivisor_of_signedCharts
    {K E : Type} [Field K] [Field E] [CMType E] [WeilData E]
    {σ : K →+* ℂ} {M : CubicalFibreModel (Spec (of (𝓞 K)))}
    {S : M.chart → PointFn M.X}
    (C : SignedCharts σ M E) (hS : M.line.IsSection S) (hne : C.sectionFunction S ≠ 0) :
    HasVacuumThetaDivisor (E := E) (M := M) C.expMap S := by
  obtain ⟨d, ⟨hd, heq⟩, -⟩ := existsUnique_vacuumScalar_of_isThetaFunction hne
    (C.isThetaFunction hS)
  intro z
  obtain ⟨i, hi⟩ := M.line.exists_landsIn (C.point z)
  refine ⟨i, hi, fun w ↦ C.basis w i / d, fun w ↦ d / C.basis w i,
    (C.analytic z i hi).div_const, analyticAt_const.div (C.analytic z i hi) (C.nonzero z i hi), ?_⟩
  filter_upwards [(C.holomorphic z (hS.1 i) hi).1] with w hw
  have hval := (congrFun heq w).trans (C.sectionFunction_eq hS hw)
  change d * entireTheta (stdSpace E Unit).vacElem w = C.basis w i * S i _ (C.point w) at hval
  constructor
  · rw [div_mul_eq_mul_div, eq_div_iff hd, mul_comm]
    exact hval
  · rw [div_mul_eq_mul_div, eq_div_iff (C.nonzero w i hw), mul_comm]
    exact hval.symm

/-- The integral generator supplies a nonzero signed divisor on every
calibrated period presentation, with its specified lift and tangent matrix. -/
theorem MarkedPrincipalCMStage.Periods.WeilPresentation.signedDivisor
    {T : S.Periods (TM := TM) w η lift tangent} (W : T.WeilPresentation)
    (powers : HasMarkedThetaPowers (E := Eₛ) S.principal S.uniformisation)
    (cal : ∀ x : Unit → 𝔸f Eₛ, specMap lift.toRingHom ≫
      (markedTorsionPoint (M := S.principal.model S.parallelogram) S.uniformisation S.lattice (torsionClass x)).left =
        (T.idealTorsion (torsionClass x)).left) : W.HasSignedDivisor := by
  let := W.weil
  let u := T.uniformisation.ofLinearEquiv (T.fockCoordinates W.correction)
  obtain ⟨C,he⟩ := W.signedCharts powers cal
  change HasVacuumThetaDivisor (M := S.principal.model S.parallelogram)
    (E := WithPlaceEmbedding (P.E s) (CMType.conjBy lift).toPlaceEmbedding)
    (markedExpMap u) S.principal.section
  rw [← he]
  apply hasVacuumThetaDivisor_of_signedCharts C S.principal.isSection
  have surj := (markedExpMapOfBaseChange_spec (M := S.principal.model S.parallelogram)
    (isGroupBaseChange_counit (A := S.principal.group) (O := ℤ) (complexBase η)) u).2.2
  obtain ⟨z,i,hi,hv⟩ := S.principal.exists_nonzero_complex_reading C.expMap (he ▸ surj)
  intro h
  have hz : C.sectionFunction S.principal.section z = 0 := congrFun h z
  rw [C.sectionFunction_eq S.principal.isSection hi] at hz
  exact mul_ne_zero (C.nonzero z i hi) hv hz

/-- The section in the signed divisor is the chosen integral generator.
Surjectivity of this same exponential detects its nonzero complex reading. -/
theorem MarkedPrincipalCMStage.reciprocityWeil_signedDivisor (S : MarkedPrincipalCMStage P s TM.K)
    (powers : HasMarkedThetaPowers (E := Eₛ) S.principal S.uniformisation)
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left,U)}
    {m : 𝓞 Eₛ → Matrix (P.Φ s) (P.Φ s) (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (genericBase TM.K) U w m)
    (dual : ∀ x : P.Φ s → ℂ, S.geometricChart.chart.coordinateDeriv w (fun p ↦ TM.s_upper p.1 * x p.1) = x)
    (η : TM.K →+* ℂ) : (S.reciprocityWeil powers hw dual η).HasSignedDivisor := by
  exact (S.reciprocityWeil powers hw dual η).signedDivisor powers (S.reciprocityPeriods powers hw dual η).property

end ERH.VacuumDescent.CubicalFibreModel
