module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.DistLePow
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.RationalPointApproximation.FamilyResidueBounds.FoundationsLemmas

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits.PrimesMassTheory

theorem powLeMatrix_10 {X : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {h u z : X} {k : ℕ} (hk : 0 < k) {r e δ : ℝ}
    (hh : RadialMetricAction.radius h ≤ k * r) (hz : RadialMetricAction.radius z = r) (matrixInProof : k * r ^ 2 - e ≤ RadialMetricAction.conePairing h z) (isOpenMemTarget : dist u h ≤ δ) :
    k * r ^ 2 - e - δ * r ≤ RadialMetricAction.conePairing u z ∧ dist ((k : ℝ≥0)⁻¹ • u) z ≤ δ / k + √(2 * e / k) := by
  have pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hr : 0 ≤ r := hz ▸ RadialMetricAction.valueNonneg z
  constructor
  · have evalBoundInProof := RadialMetricAction.matrixLeDist z h u
    rw [RadialMetricAction.matrixIdentity z h, RadialMetricAction.matrixIdentity z u, hz, dist_comm] at evalBoundInProof
    linarith [mul_le_mul_of_nonneg_left isOpenMemTarget hr]
  · refine (dist_triangle _ ((k : ℝ≥0)⁻¹ • h) _).trans (add_le_add ?_ (Real.le_sqrt_of_sq_le ?_))
    · rw [RadialMetricAction.distIdentity, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right isOpenMemTarget pos.le
    · have norm : (RadialMetricAction.radius h / k) ^ 2 ≤ r ^ 2 :=
        pow_le_pow_left₀ (div_nonneg (RadialMetricAction.valueNonneg h) pos.le) ((div_le_iff₀' pos).2 hh) 2
      have prod : r ^ 2 - e / k ≤ RadialMetricAction.conePairing h z / k := by
        rwa [le_div_iff₀ pos, sub_mul, div_mul_cancel₀ _ pos.ne', mul_comm]
      rw [RadialMetricAction.integrableOnEqIoi, RadialMetricAction.valuationIdentity_3, RadialMetricAction.matrixIdentity_4, hz, NNReal.coe_inv, NNReal.coe_natCast,
        inv_mul_eq_div, inv_mul_eq_div, mul_div_assoc]
      linarith

abbrev existsIdealMvPolynomial (N : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -N; 0, 1]

theorem mulIdentity_160 {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {k : ℕ} (D : BinaryForms.Data M k) {v : Fin k} {N : ℤ}
    (hg : D.g v = intMatrixCast K (existsIdealMvPolynomial N)) (s₁ s₂ : ℤ) : D.natDegreeNeEval v (s₁, s₂) = (s₁ - N * s₂ : ℤ) := by
  simp [BinaryForms.Data.natDegreeNeEval, hg, intMatrixCast, sub_eq_add_neg]

section Field
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGeometry.ResidueGaussianGeometry p} {n k : ℕ}

theorem zModIdentity_37 (hn : 0 < n) (x : ℤ) : zMod_32 (x : ZMod (p ^ n)) = (x : ZMod p) := by
  rw [zMod_32, ZMod.natCast_val, ZMod.cast_intCast (dvd_pow_self p hn.ne')]

omit [NeZero p] in
theorem injectiveGtZMod : Function.Injective (onePointAlgebraicClosure (p := p)) := fun _ _ h =>
  (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h)

theorem sqEqSqValueNonnegEq_2 {ζ : BotStepLinesCases W n} {κ κ₁ : ℝ} {l : ℝ≥0} (h : SubmoduleZModSmulOnePointData ζ κ κ₁ l) {σ : Type} [Fintype σ] [DecidableEq σ]
    {E E' : σ → MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal fun ω α => E α ω) (hEImpl : IsUniformLocal fun ω α => E' α ω) (a) :
    RadialMetricAction.radius (ζ E a) = RadialMetricAction.radius (ζ E' a) := by
  rw [← sq_eq_sq₀ (RadialMetricAction.valueNonneg _) (RadialMetricAction.valueNonneg _), ← RadialMetricAction.matrixEqPow, ← RadialMetricAction.matrixEqPow, h.gram E a a hE,
    h.gram E' a a hEImpl]

omit [NeZero p] in
theorem evalIdentityIdentity_33 (D : BinaryForms.Data W.M k) {N : Fin k → ℤ} (hg : ∀ v, D.g v = intMatrixCast _ (existsIdealMvPolynomial (N v)))
    (hN : Function.Injective fun v => (N v : ZMod p)) {s₁ s₂ : ℤ} (h₂ : (s₂ : ZMod p) ≠ 0) (off : D.subalgebraMvPolynomial (s₁, s₂)) :
    D.ringHomBound (s₁, s₂) = evalIdentity_7 p (fun v => onePointAlgebraicClosure (N v : ZMod p)) D.z (onePointAlgebraicClosure ((s₁ : ZMod p) / s₂)) := by
  have h₂' : (s₂ : AlgebraicClosure (ZMod p)) ≠ 0 := by
    rwa [← map_intCast (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))), map_ne_zero]
  have point : ((s₁, s₂) : AlgebraicClosure (ZMod p) × AlgebraicClosure (ZMod p)) =
      (s₂ : AlgebraicClosure (ZMod p)) • BinaryForms.homogeneousCoords (onePointAlgebraicClosure ((s₁ : ZMod p) / (s₂ : ZMod p))) := by
    simp [BinaryForms.homogeneousCoords, onePointAlgebraicClosure, mul_div_cancel₀ _ h₂']
  have mvPolynomialIffEval : ∀ v, ∃ c : AlgebraicClosure (ZMod p), D.g v 0 = c • BinaryForms.toZeroMatrix (onePointAlgebraicClosure (N v : ZMod p)) 0 := fun v =>
    ⟨1, by ext j; fin_cases j <;> simp [hg, BinaryForms.toZeroMatrix, onePointAlgebraicClosure, intMatrixCast]⟩
  have scalar := BinaryForms.natAbsIdentity_4 D D (.refl _) 0 (fun v => ⟨1, (one_smul _ _).symm⟩) (fun v => by simp)
    (fun w hw => absurd ⟨w, rfl⟩ hw) (BinaryForms.homogeneousCoords (onePointAlgebraicClosure ((s₁ : ZMod p) / s₂))) _ h₂'
  rw [evalIdentityEqSupportMonomial W.mass p (N := fun v => onePointAlgebraicClosure (N v : ZMod p)) (injectiveGtZMod.comp hN) fun v => ⟨_, D.int v⟩,
    supportMonomialDataEq W.mass D _ mvPolynomialIffEval (by simp [BinaryForms.homogeneousCoords, onePointAlgebraicClosure]), ← D.stepIdentityUnusedVariablesEq off, point, scalar]
  simp
end Field

theorem distRes {A : ArithmeticGaussianGeometry} {k : ℕ} (E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A k) {N : Fin k → ℤ} (hg : ∀ v, E.existsIsUnitFactorial v = existsIdealMvPolynomial (N v))
    (P : Nat.Primes) {s₁ s₂ : ℤ} {b : ℝ}
    (submoduleInProof_71 : ∀ E', E.ResCondition P E' → E'.subalgebraMvPolynomial (s₁, s₂) → dist (A.reduceFiltration P (E.ringHomBound (atTopElim (s₁, s₂)))) (E'.ringHomBound (s₁, s₂)) ^ 2 ≤ b)
    (hN : Function.Injective fun v => (N v : ZMod P)) (h₂ : (s₂ : ZMod P) ≠ 0)
    (h₁ : ∀ v, ((s₁ - N v * s₂ : ℤ) : ZMod P) ≠ 0) :
    dist (A.reduceFiltration P (E.ringHomBound (atTopElim (s₁, s₂)))) (evalIdentity_7 (K := AlgebraicClosure (ZMod P)) P (fun v => onePointAlgebraicClosure (N v : ZMod P))
      (fun v => A.reduceFiltration P (E.z v)) (onePointAlgebraicClosure ((s₁ : ZMod P) / s₂))) ^ 2 ≤ b := by
  have up : ∀ {x : ℤ}, (x : ZMod P) ≠ 0 → (x : AlgebraicClosureZMod P) ≠ 0 := fun hx e =>
    hx ((CharP.intCast_eq_zero_iff _ P _).2 ((CharP.intCast_eq_zero_iff (AlgebraicClosureZMod P) P _).1 e))
  obtain ⟨E', red⟩ := E.existsResInt P fun v w hvw dvd => hvw (hN (by
    simpa [hg, neg_add_eq_zero, eq_comm] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ P).2 dvd))
  have mvPolynomialIffEval : ∀ v, E'.g v = intMatrixCast _ (existsIdealMvPolynomial (N v)) := fun v => hg v ▸ red.1 v
  have off : E'.subalgebraMvPolynomial (s₁, s₂) :=
    ⟨fun e => up h₂ (congrArg Prod.snd e), fun v => (mulIdentity_160 E' (mvPolynomialIffEval v) s₁ s₂).trans_ne (up (h₁ v))⟩
  rw [← funext red.2.1, ← evalIdentityIdentity_33 (W := A.res P) E' mvPolynomialIffEval hN h₂ off]
  exact submoduleInProof_71 E' red off

end ArithmeticProofFramework.Ultralimits.PrimesMassTheory
