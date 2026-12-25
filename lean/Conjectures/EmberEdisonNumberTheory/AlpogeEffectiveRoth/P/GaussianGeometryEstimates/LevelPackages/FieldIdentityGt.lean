import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.LevelIdentity
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.ValuationIdentity
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.LevelConditionIff

open scoped NNReal BigOperators
noncomputable section

set_option maxRecDepth 100000
namespace ExplicitBounds.PrimeLevels
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : LevelLevelData d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem addLeLam (h : K.AddBoundPowBoundLevelLamLevelData) {ℓ N X₀ dstInProof : ℝ} (hN : 1 ≤ N)
    (hLe_97 : ℓ ≤ K.levelInProof_2) (hValuationIdentity_3 : 0 ≤ X₀)
    (hMulBound_39 : K.levelInProof_2 * X₀ ≤ (K.Q : ℝ) ^ 8 * K.levelLam * K.J / 2) (hValueNonneg_97 : 0 ≤ dstInProof)
    (hLamBound_9 : dstInProof ≤ N * (K.Q * K.levelLam)) :
    ℓ * (N * K.logFinrank_3 50 * X₀ + K.logFinrank_3 60 * (dstInProof + 2 * (N * K.logFinrank_3 50)) + 1) ≤
      N * ((K.logFinrank_3 9 - 2 * K.logFinrank_3 10) * K.levelLam * K.J) := by
  have hJImpl := h.valuePos_3
  have hlam := h.levelLamPos
  have inlInr : 0 ≤ N := zero_le_one.trans hN
  set P := N * (K.levelLam * K.J) with hP
  have hP0 : 0 ≤ P := by positivity
  have hPowEqPowIdentity_2 : (K.Q : ℝ) ^ 8 * K.logFinrank_3 50 = K.logFinrank_3 42 := h.logFinrankIdentity rfl
  have hPowEqPowIdentity : (K.Q : ℝ) ^ 31 * K.logFinrank_3 73 = K.logFinrank_3 42 := h.logFinrankIdentity rfl
  have eL : K.levelInProof_2 * K.logFinrank_3 60 = K.logFinrank_3 73 * K.J := K.logFinrankIdentity_2 60
  have hLamEqZeroLe := (h.logFinrankPos 50).le
  have relIndexInProof_2 := (h.logFinrankPos 60).le
  have b₁ : ℓ * (N * K.logFinrank_3 50 * X₀) ≤ K.logFinrank_3 42 * P / 2 := by
    have hX : ℓ * X₀ ≤ (K.Q : ℝ) ^ 8 * K.levelLam * K.J / 2 :=
      (mul_le_mul_of_nonneg_right hLe_97 hValuationIdentity_3).trans hMulBound_39
    calc ℓ * (N * K.logFinrank_3 50 * X₀) = N * K.logFinrank_3 50 * (ℓ * X₀) := by ring
      _ ≤ N * K.logFinrank_3 50 * ((K.Q : ℝ) ^ 8 * K.levelLam * K.J / 2) :=
        mul_le_mul_of_nonneg_left hX (mul_nonneg inlInr hLamEqZeroLe)
      _ = K.logFinrank_3 42 * P / 2 := by rw [← hPowEqPowIdentity_2]; ring
  have b₂ : ℓ * (K.logFinrank_3 60 * (dstInProof + 2 * (N * K.logFinrank_3 50))) ≤ K.logFinrank_3 42 * P := by
    have hLogFinrankIdentity_7 : K.logFinrank_3 50 ≤ K.levelLam := K.logFinrankEqLevelLam_2 ▸ h.logFinrankBound_2 (by norm_num)
    have hQ2Impl : (K.Q : ℝ) + 2 ≤ (K.Q : ℝ) ^ 31 := by
      have := h.powBoundInProof_37 (i := 1) (j := 31) (by norm_num)
      linarith [h.leTransOnePosLe_2, pow_one (K.Q : ℝ)]
    calc ℓ * (K.logFinrank_3 60 * (dstInProof + 2 * (N * K.logFinrank_3 50)))
        ≤ K.levelInProof_2 * (K.logFinrank_3 60 * (N * (K.Q * K.levelLam) + 2 * (N * K.levelLam))) :=
          mul_le_mul hLe_97 (mul_le_mul_of_nonneg_left (by nlinarith) relIndexInProof_2)
            (mul_nonneg relIndexInProof_2 (add_nonneg hValueNonneg_97 (mul_nonneg zero_le_two (mul_nonneg inlInr hLamEqZeroLe))))
            h.valuePos_36.le
      _ = K.logFinrank_3 73 * ((K.Q : ℝ) + 2) * P := by
          linear_combination (K.Q + 2) * (N * K.levelLam) * eL
      _ ≤ K.logFinrank_3 73 * (K.Q : ℝ) ^ 31 * P :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ2Impl (h.logFinrankPos 73).le) hP0
      _ = K.logFinrank_3 42 * P := by rw [← hPowEqPowIdentity]; ring
  have b₃ : ℓ ≤ K.logFinrank_3 42 * P := by
    have fieldRangeInProof_3 : K.levelInProof_2 ≤ K.J := div_le_self hJImpl.le (h.powBoundInProof_51 13)
    have h1 : 1 ≤ K.logFinrank_3 42 * N * K.levelLam :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (h.oneLeLogFinrank (by norm_num)) hN) h.oneLeLevelLam
    calc ℓ ≤ K.J := hLe_97.trans fieldRangeInProof_3
      _ ≤ K.logFinrank_3 42 * N * K.levelLam * K.J := le_mul_of_one_le_left hJImpl.le h1
      _ = K.logFinrank_3 42 * P := by ring
  have hm : 2 * K.logFinrank_3 10 + 3 * K.logFinrank_3 42 ≤ K.logFinrank_3 9 := by
    have c₁ := h.logFinrankBound (i := 9) (j := 10) (by norm_num)
    have c₂ := h.logFinrankBound (i := 41) (j := 42) (by norm_num)
    have c₃ := h.logFinrankBound_2 (i := 9) (j := 41) (by norm_num)
    linarith [h.logFinrankPos 10, h.logFinrankPos 42]
  have hMStrictBound_2 := mul_le_mul_of_nonneg_right hm hP0
  have hLamEqMulNonneg := mul_nonneg (h.logFinrankPos 42).le hP0
  clear_value P
  subst hP
  linarith

omit [Fintype ι] [DecidableEq ι] in
private theorem locGt_3 {σ : Type} [Finite σ] (Z : σ → submoduleInProof_63) (hZImpl : ∀ α, Loc (Z α))
    (f : (σ → ℤ) → ℤ) : Loc fun ω => f fun α => Z α ω :=
  have := Fintype.ofFinite σ
  (ResidueGeometry.Loc.productSubmodules hZImpl).comp f

omit [Fintype ι] [DecidableEq ι] in
private theorem finrankIdentityIdentity_14 (z : ι → ℤ) (E : matrixInProof_2 dep → submoduleInProof_63) (α : matrixInProof_2 dep) (ω : MixedSampleSpace) :
    G.finrankIdentity dep z E α ω = G.finrankIdentity dep z (fun α' => E α' ω) α := by
  rcases α with ⟨β, _ | _⟩ <;> rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem depIdentity_6 (z : ι → ℤ) (E : matrixInProof_2 dep → submoduleInProof_63) :
    G.finrankIdentity dep z E = fun α ω => G.finrankIdentity dep z (fun α' => E α' ω) α :=
  funext₂ (finrankIdentityIdentity_14 z E)

omit [Fintype ι] [DecidableEq ι] in
private theorem submoduleEqFinrankIdentity (g : subgroupEquiv) (z : ι → ℤ) (E : matrixInProof_2 dep → submoduleInProof_63) :
    submoduleInProof_91 g (G.finrankIdentity dep z E) = G.finrankIdentity dep z (submoduleInProof_91 g E) := by
  funext α
  rcases α with ⟨β, _ | _⟩ <;> rfl

namespace ValuationCondition_4
variable {R : DepSubmoduleDisjointSpanDepData K dep τ} {q : Nat.Primes} {m : ℕ}

theorem fieldIdentityDep (h : K.AddBoundPowBoundLevelLamLevelData) (hs : DepCardDepData K dep τ) (hg : ValuationCondition_4 R q m) :
    DepMatrixCondition_5 K q (R.iffLinearIndependentSubmodule q m) R.fieldIdentity (depInProof_35 K dep ∘ matrixDep_6 K dep τ) := by
  intro N s t y hN hst hy
  have differentiableOnEqExp := Real.log_natCast_nonneg (q : ℕ)
  have hℓ : 0 ≤ (m : ℝ) * Real.log (q : ℕ) := mul_nonneg m.cast_nonneg differentiableOnEqExp
  have hLe_97 : (m : ℝ) * Real.log (q : ℕ) ≤ K.levelInProof_2 := hg.hi.trans (by linarith [h.powLeLog.1])
  obtain ⟨a, hDep_11, hDst_2, hDep_12, hDst_3⟩ :=
    levelIdentity h hs N s t (m * Real.log (q : ℕ)) hst hg.lo
  have hya : K.LevelCondition R.Z a y (N * K.logFinrank_3 50) 10 (K.Q ^ 10) :=
    hy.renameToRingHom h (injectiveDep hs) hDep_11 hDst_2
  have hfam := (K.levelInProof_3 h (Z' := R.Z) 1 R.hElimGt (fun x => (depBound_10 h x).2)
    (cardBound_13 h hs).1).2.1
  have hc : K.Q ^ 10 + 1 ≤ K.Q ^ 59 := by
    have := h.powBoundInProof_56 (i := 10) (j := 59) (by norm_num)
    have := h.oneLePow_3 10
    omega
  have hip := (abs_le.1 (hya.distLevel h hfam R.depInProof_9 le_rfl (by norm_num) hc).2.1).1
  have hDistLeIdeal := ((A.pl q).matrixEqDist y ((m : ℝ≥0) • R.y₀)).1
  rw [L2Filtration.eqOrNeFieldSimpEq, RadialMetricAction.matrixIdentity_2, NNReal.coe_natCast] at hDistLeIdeal
  have hErrBound := addLeLam h (Nat.one_le_cast.2 hN) hLe_97 (X₀ := SubalgebraDifferentiableOnCondition.extIffInProof K.level
      (depInProof_32 K dep τ) 0)
    (Real.sqrt_nonneg _) (levelLeLevelLam_2 h hs) (dstInProof := SubalgebraDifferentiableOnCondition.extIffInProof
        K.level a 0)
    (Real.sqrt_nonneg _) hDep_12
  have := mul_le_mul_of_nonneg_left hDistLeIdeal differentiableOnEqExp
  have := mul_le_mul_of_nonneg_left (neg_le_sub_iff_le_add.1 hip) hℓ
  unfold DepSubmoduleDisjointSpanDepData.iffLinearIndependentSubmodule
  linarith

theorem fieldIdentityGt (h : K.AddBoundPowBoundLevelLamLevelData) (hs : DepCardDepData K dep τ) (hg : ValuationCondition_4 R q m) :
    ExpConditionSubgroupEquivCondition K q (fun l => m * depInProof_29 K τ l) (R.iffLinearIndependentSubmodule q m) R.fieldIdentity := by
  obtain ⟨-, -, -, -, hzInProof_2, -, -, -, -, hHComp_2, hComp, -, -, -, -, -, -, -, -, -, -, -, -, liftCondition_216,
    dvdTrans_2, -, -, -, -, -⟩ := submoduleConditionLocMeasure
  rintro z ⟨y, hy, rfl⟩
  obtain ⟨continuousLinearMapProj_3, hDep_6, hDifferentiableOnStrictBound⟩ := hg.locCastNonneg h hs
  have hZImpl : ∀ α, Loc (R.Z α) := R.hElimGt.1
  have hπ := h.arithmeticOrder.1
  have iSupConstZero : InjectiveTopCondition (fun β : FamElimInrDepNilData dep => (.inr (β, false) : DepCarrierDepCarrier K dep))
      fun β => .inr (β, true) :=
    ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩
  have modelCondition_11 : ∀ β : FamElimInrDepNilData dep, |((y (G.FamElimInrDepNilData.submatrixIdentity β) : ℤ) : ℝ)| *
      Real.exp (depInProof_35 K dep (.inr (β, true)) + K.realInProof_15) ≤
        Real.exp (depInProof_35 K dep (.inr (β, false))) := by
    intro β
    calc |((y (G.FamElimInrDepNilData.submatrixIdentity β) : ℤ) : ℝ)| * Real.exp (K.realInProof_15 + K.realInProof_15)
        ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12) * Real.exp (K.realInProof_15 + K.realInProof_15) :=
          mul_le_mul_of_nonneg_right (hy _) (Real.exp_pos _).le
      _ = Real.exp (K.J / (K.Q : ℝ) ^ 12 + 2 * K.realInProof_15) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp K.realInProof_22 := Real.exp_le_exp.2 h.powLeLog.2.2.2.1
  obtain ⟨subalgebraEqTop, hIntegralLtIndicator⟩ := h.existsSubgroupEquivTopBot (fun β => y (G.FamElimInrDepNilData.submatrixIdentity β)) iSupConstZero
    hs.hCardBound_10 R.hElimGt modelCondition_11
  change ExplicitBoundsCondition _ (submoduleInProof_211 (depInProof_70 K dep y) R.Z) _ at hIntegralLtIndicator
  have hSubmoduleGtDep : ExplicitBoundsCondition (submoduleInProof_91 subalgebraEqTop (R.Z ∘ Sum.inl)) (R.Z ∘ Sum.inl) (K.π / 4) := by
    have := hzInProof_2 _ _ _ hIntegralLtIndicator fun (x : DepCarrier_2 K dep) v => v (.inl x)
    simp only [submoduleInProof_211, depEqInl_5] at this
    exact this
  have hWEqPolynomial : dist (subalgebraEqTop • R.iffLinearIndependentSubmodule q m) (R.iffLinearIndependentSubmodule q m) ≤ m * (3 * K.logFinrank_3 60) :=
    hg.distLeLogFinrank h hs subalgebraEqTop (hSubmoduleGtDep.trans (by linarith))
  refine ⟨continuousLinearMapProj_3⁻¹ * subalgebraEqTop * continuousLinearMapProj_3, ?_, ?_⟩
  ·
    set Λ := R.iffLinearIndependentSubmodule q m
    have hdist : dist ((continuousLinearMapProj_3⁻¹ * subalgebraEqTop * continuousLinearMapProj_3) • Λ) Λ ≤ 2 * dist (continuousLinearMapProj_3 • Λ) Λ + dist (subalgebraEqTop • Λ) Λ := by
      calc dist ((continuousLinearMapProj_3⁻¹ * subalgebraEqTop * continuousLinearMapProj_3) • Λ) Λ = dist (subalgebraEqTop • continuousLinearMapProj_3 • Λ) (continuousLinearMapProj_3 • Λ) := by
            rw [mul_smul, mul_smul, ← _root_.dist_smul continuousLinearMapProj_3, smul_inv_smul]
        _ ≤ dist (subalgebraEqTop • continuousLinearMapProj_3 • Λ) (subalgebraEqTop • Λ) + dist (subalgebraEqTop • Λ) Λ + dist Λ (continuousLinearMapProj_3 • Λ) :=
            dist_triangle4 _ _ _ _
        _ = 2 * dist (continuousLinearMapProj_3 • Λ) Λ + dist (subalgebraEqTop • Λ) Λ := by
            rw [_root_.dist_smul, dist_comm Λ]; ring
    have hLogBound_54 : (m : ℝ) * Real.log (q : ℕ) ≤ K.levelInProof_2 :=
      hg.hi.trans (by linarith [h.powLeLog.1])
    have e11 : K.levelInProof_2 * ((K.Q : ℝ) ^ 2 * K.levelLam) = K.logFinrank_3 11 * K.J := by
      have h1 := K.logFinrankIdentity_2 0
      have h2 : (K.Q : ℝ) ^ 2 * K.logFinrank_3 13 = K.logFinrank_3 11 := h.logFinrankIdentity rfl
      rw [K.logFinrankEqLevelLam_2] at h1
      linear_combination (K.Q : ℝ) ^ 2 * h1 + K.J * h2
    have hPowEqPowIdentity := K.logFinrankIdentity_2 60
    have hLamIdentity_6 : K.logFinrank_3 73 ≤ K.logFinrank_3 11 := h.logFinrankBound_2 (by norm_num)
    have h11Impl : 100 * K.logFinrank_3 11 ≤ K.logFinrank_3 10 := h.logFinrankBound (by norm_num)
    have hB : 0 ≤ 4 * ((K.Q : ℝ) ^ 2 * K.levelLam) + 3 * K.logFinrank_3 60 :=
      add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (h.powStrictBound_3 2).le h.levelLamPos.le))
        (mul_nonneg (by norm_num) (h.logFinrankPos 60).le)
    calc Real.log (q : ℕ) * dist ((continuousLinearMapProj_3⁻¹ * subalgebraEqTop * continuousLinearMapProj_3) • Λ) Λ
        ≤ Real.log (q : ℕ) * (2 * (m * (2 * (K.Q : ℝ) ^ 2 * K.levelLam)) +
            m * (3 * K.logFinrank_3 60)) :=
          mul_le_mul_of_nonneg_left (hdist.trans (by linarith)) (Real.log_natCast_nonneg _)
      _ = (m * Real.log (q : ℕ)) * (4 * ((K.Q : ℝ) ^ 2 * K.levelLam) + 3 * K.logFinrank_3 60) := by
          ring
      _ ≤ K.levelInProof_2 * (4 * ((K.Q : ℝ) ^ 2 * K.levelLam) + 3 * K.logFinrank_3 60) :=
          mul_le_mul_of_nonneg_right hLogBound_54 hB
      _ = (4 * K.logFinrank_3 11 + 3 * K.logFinrank_3 73) * K.J := by
          linear_combination 4 * e11 + 3 * hPowEqPowIdentity
      _ ≤ K.logFinrank_3 10 * K.J :=
          mul_le_mul_of_nonneg_right (by linarith [h.logFinrankPos 11]) h.valuePos_3.le
  ·
    set u : ℤ := ((q : ℕ) : ℤ) ^ m with hu
    have E1Impl : ExplicitBoundsCondition (submoduleInProof_91 continuousLinearMapProj_3 R.fieldIdentity)
        (fun α ω => univInProof K dep τ u (fun α' => R.Z α' ω) (matrixDep_6 K dep τ α)) (K.π / 4) :=
      hzInProof_2 _ _ _ hDep_6 fun α v => v (matrixDep_6 K dep τ α)
    have hLocIdentity_4 : ∀ α, Loc (submoduleInProof_91 continuousLinearMapProj_3 R.fieldIdentity α) := fun α => (hZImpl _).locInProof continuousLinearMapProj_3
    have hLocGt_3 : ∀ α, Loc ((fun α ω => univInProof K dep τ u (fun α' => R.Z α' ω)
        (matrixDep_6 K dep τ α) : matrixInProof_2 dep → submoduleInProof_63) α) :=
      fun α => locGt_3 R.Z hZImpl fun v => univInProof K dep τ u v (matrixDep_6 K dep τ α)
    have E2 := hHComp_2 _ _ _ subalgebraEqTop hLocIdentity_4 hLocGt_3 E1Impl
    have SubPairwiseCondition : ExplicitBoundsCondition (submoduleInProof_91 subalgebraEqTop
        fun α ω => univInProof K dep τ u (fun α' => R.Z α' ω) (matrixDep_6 K dep τ α))
        (fun α ω => univInProof K dep τ u (depInProof_70 K dep y fun α' => R.Z α' ω) (matrixDep_6 K dep τ α))
        (K.π / 4) :=
      hzInProof_2 _ _ _ hIntegralLtIndicator fun α v => univInProof K dep τ u v (matrixDep_6 K dep τ α)
    have FullCondition : (fun α (ω : MixedSampleSpace) => univInProof K dep τ u (depInProof_70 K dep y fun α' => R.Z α' ω)
          (matrixDep_6 K dep τ α)) =
        G.finrankIdentity dep (fun l => y l * ((q : ℕ) : ℤ) ^ (m * depInProof_29 K τ l))
          (fun α ω => univInProof K dep τ u (fun α' => R.Z α' ω) (matrixDep_6 K dep τ α)) := by
      funext α ω
      rw [finrankIdentityIdentity_14]
      simp only [pow_mul, ← hu]
      exact congrFun (univEqFinrankIdentity_3 hs u y fun α' => R.Z α' ω) α
    rw [FullCondition] at SubPairwiseCondition
    have E6 := hzInProof_2 _ _ _ (liftCondition_216 _ _ _ E1Impl) fun α v =>
      G.finrankIdentity dep (fun l => y l * ((q : ℕ) : ℤ) ^ (m * depInProof_29 K τ l)) v α
    rw [← depIdentity_6, ← depIdentity_6] at E6
    have T := dvdTrans_2 _ _ _ _ _ (dvdTrans_2 _ _ _ _ _ E2 SubPairwiseCondition) E6
    have hLocEqBy : ∀ α, Loc (submoduleInProof_91 subalgebraEqTop (submoduleInProof_91 continuousLinearMapProj_3 R.fieldIdentity) α) :=
        fun α => ((hZImpl _).locInProof continuousLinearMapProj_3).locInProof subalgebraEqTop
    have hLocGtRangeInclusion : ∀ α, Loc (G.finrankIdentity dep (fun l => y l * ((q : ℕ) : ℤ) ^ (m * depInProof_29 K τ l))
        (submoduleInProof_91 continuousLinearMapProj_3 R.fieldIdentity) α) := by
      intro α
      rw [depIdentity_6]
      exact locGt_3 (submoduleInProof_91 continuousLinearMapProj_3 R.fieldIdentity) hLocIdentity_4 fun v =>
        G.finrankIdentity dep (fun l => y l * ((q : ℕ) : ℤ) ^ (m * depInProof_29 K τ l)) v α
    have E7 := hHComp_2 _ _ _ continuousLinearMapProj_3⁻¹ hLocEqBy hLocGtRangeInclusion T
    have hInv : submoduleInProof_91 continuousLinearMapProj_3⁻¹ (submoduleInProof_91 continuousLinearMapProj_3 R.fieldIdentity) = R.fieldIdentity := by
      rw [← hComp, inv_mul_cancel]
      rfl
    have hH : submoduleInProof_91 (continuousLinearMapProj_3⁻¹ * subalgebraEqTop * continuousLinearMapProj_3) R.fieldIdentity = submoduleInProof_91 continuousLinearMapProj_3⁻¹ (submoduleInProof_91 subalgebraEqTop (submoduleInProof_91 continuousLinearMapProj_3
        R.fieldIdentity)) := by
      rw [hComp, hComp]
    rw [submoduleEqFinrankIdentity, hInv, ← hH] at E7
    exact E7.trans (by linarith)

end ValuationCondition_4

end ExplicitBounds.PrimeLevels
