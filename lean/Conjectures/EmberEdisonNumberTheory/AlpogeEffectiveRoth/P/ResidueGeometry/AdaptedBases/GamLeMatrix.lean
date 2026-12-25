module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.FlatGram

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.IncludeFinTwoArrowEquivTheory
open RadialMetricAction ResidueGeometry
variable {p m : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W} {X Y : MixedSampleSpace → ZMod (p ^ (m + 1))}
  (hE : IsUniformLocal (pairVariables X Y))
include hE

theorem zModIdentity_189 {x x' y y' : PrimePowerFiltrationRule W (m + 1)} (hx : ∀ E, IsUniformLocal E → x E = x' E) (hy : ∀ E, IsUniformLocal E → y E = y' E) :
    onePointSubfield_7 x y X Y = onePointSubfield_7 x' y' X Y ∧ onePointSubfield_6 x y X Y = onePointSubfield_6 x' y' X Y ∧ ∀ s, zMod_38 x y X Y s = zMod_38 x' y' X Y s := by
  obtain ⟨hX, hY, -⟩ := indepIff.1 hE
  have hS := (indepIff.1 (addGt_2 hE)).1
  refine ⟨?_, ?_, fun s => ?_⟩
  · rw [onePointSubfield_7, onePointSubfield_7, hx X hX, hx Y hY, hy Y hY, hx _ hS]
  · rw [onePointSubfield_6, onePointSubfield_6, hx X hX, hx Y hY, hy Y hY, hx _ hS]
  · rw [zMod_38, zMod_38, hx X hX, hx Y hY, hy Y hY, hx _ (indepIff.1 (IsDenseHjTheory.addGt_4 hE _)).1]

variable [W.IsDense] (S : PrimePowerFiltrationSystem D) {η l : ℝ}

theorem onePointIdentity_17 (h : ResidueGeometry.IsAdmissibleWindow p η l) (hI : window η l ⊆ windowRange p) :
    submoduleInProof_34 p (onePointZMod_3 p) (onePointSubfield S (tendstoGtElimDistinct η l) X Y) = submoduleInProof_34 p (onePointZMod_3 p) (onePoint_3 S (tendstoGtElimDistinct η l) X Y) ∧
      ∀ s : ZMod p, dist (frobeniusLimit p (onePointZMod_3 p) (onePointSubfield S (tendstoGtElimDistinct η l) X Y) (onePointEmbedding p s)) (zMod_25 S (tendstoGtElimDistinct η l) X Y s) ^ 2 ≤
        2 * (η * l) ^ 2 * windowMass η := by
  obtain ⟨L⟩ := strictMonoEqUniv (D := D) h
  have top : ∀ E, IsUniformLocal E → S.G (tendstoGtElimDistinct η l) (m + 1) (m + 1) E = PrimePowerFiltrationRule.mul (lo η l).toNNReal (L.G (m + 1)) E :=
    fun E hE => by rw [S.powIdentity_10 (filterIndicatorBase hI) _ le_rfl hE, S.addIdentityFilterEq_2, S.link η l h hI L _ E hE]
  have low : ∀ E, IsUniformLocal E → S.G (tendstoGtElimDistinct η l) (m + 1) m E = PrimePowerFiltrationRule.mul (lo η l).toNNReal ((L.G m).up (m + 1)) E :=
    fun E hE => (S.powIdentity_10 (filterIndicatorBase hI) _ m.le_succ hE).trans
      (congrArg _ (S.link η l h hI L m _ (hE.comp (polynomialIdentityZMod m.le_succ))))
  obtain ⟨eA, eB, eVImpl⟩ := zModIdentity_189 hE top low
  simp only [onePointSubfield, onePoint_3, zMod_25, eA, eB, eVImpl]
  exact toNNRealZMod h L m hE

variable {ξ : MonotoneCharZeroCondition p W.M} (s : ZMod p)

theorem addLeMatrix_8 (h : ResidueGeometry.IsAdmissibleWindow p η l) (hI : window η l ⊆ windowRange p) {t : ℝ} (ht : 0 < t) (ht1Impl : t ≤ 1) (hη : η ≤ t ^ 2)
    (test : radius (submoduleInProof_34 p (onePointZMod_3 p) (onePointSubfield S (tendstoGtElimDistinct η l) X Y)) ^ 2 ≤ conePairing (submoduleInProof_34 p (onePointZMod_3 p) (onePointSubfield S (tendstoGtElimDistinct η l) X Y)) ξ) :
    (8 * m + 5 - (12 * radius ξ + 8) * t) * weightInner p (tendstoGtElimDistinct η l) (tendstoGtElimDistinct η l) ≤
      conePairing (ξ.ringHomBound (onePointEmbedding p s)) (zMod_25 S (tendstoGtElimDistinct η l) X Y s) := by
  have fib := test.trans (BinaryForms.submonoidEnd.matrixBound_5 _ _ (onePointEmbedding p s))
  rw [submoduleIdentity_7 p _ _ (onePointEmbedding p s), submoduleIdentity_2] at fib
  have isOpenMemTarget := (onePointIdentity_17 hE S h hI).2 s
  obtain ⟨e₁, e₂⟩ := powBoundInProof_115 h ht ht1Impl hη
  have key := powLeMatrix_6 fib le_rfl (y := zMod_25 S (tendstoGtElimDistinct η l) X Y s)
  rw [zModEqAdd S hE ((filterIndicatorBase hI).smul _), BinaryForms.submonoidEnd.matrixIdentityMatrixEq] at key
  have lin := mul_le_mul_of_nonneg_left ((Real.le_sqrt_of_sq_le isOpenMemTarget).trans e₁) (valueNonneg ξ)
  linarith

theorem gamLeMatrix_2 {U : Set ℝ} (hU : IsOpen U) (hI : U ⊆ windowRange p)
    (test : ∀ η l, ResidueGeometry.IsAdmissibleWindow p η l → window η l ⊆ U →
      radius (submoduleInProof_34 p (onePointZMod_3 p) (onePointSubfield S (tendstoGtElimDistinct η l) X Y)) ^ 2 ≤ conePairing (submoduleInProof_34 p (onePointZMod_3 p) (onePointSubfield S (tendstoGtElimDistinct η l) X Y)) ξ) :
    (8 * m + 5) * weightInner p (gam U) (gam U) ≤ conePairing (ξ.ringHomBound (onePointEmbedding p s)) (zMod_25 S (gam U) X Y s) := by
  have pf := filterGam hU.measurableSet hI
  have one : (1 : ℝ) ≤ 8 * m + 5 := by linarith [m.cast_nonneg (α := ℝ)]
  have hOneIdentity_16 := valueNonneg ξ
  rw [← zModEqAdd S hE pf s]
  refine powLeMatrix_9 (8 * m + 5 + (12 * radius ξ + 8)) fun t ht ht1Impl => ?_
  obtain ⟨η, Λ, hη, submoduleInProof_132, sub, isOpenMemTarget⟩ := gamStrictBound S.seven_le hU hI (pow_pos ht 2)
  have logLeFinrank_19 : ∀ l ∈ Λ, IsWindowRangeWeight p (tendstoGtElimDistinct η l) := fun l hl => (filterIndicatorBase ((sub l hl).trans hI)).smul _
  refine ⟨zMod_25 S (∑ l ∈ Λ, tendstoGtElimDistinct η l) X Y s, ?_, ?_⟩
  · refine le_trans (b := (8 * m + 5) * t) (abs_le_of_sq_le_sq' ?_ (by positivity)).2
      (mul_le_mul_of_nonneg_right (by linarith) ht.le)
    rw [dist_comm, distEqAdd_2 S hE pf (IsWindowRangeWeight.mprInProof logLeFinrank_19), mul_pow]
    exact mul_le_mul (le_self_pow₀ one two_ne_zero) isOpenMemTarget.le
      (MeasureTheory.integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)
  · have sum := (Finset.sum_le_sum fun l hl => addLeMatrix_8 hE S s (submoduleInProof_132.par l hl) ((sub l hl).trans hI) ht ht1Impl hη.le
      (test η l (submoduleInProof_132.par l hl) (sub l hl))).trans (matrixBound_35 S hE logLeFinrank_19 s _)
    rw [← Finset.mul_sum, ← sumIdentity_51 submoduleInProof_132 fun l hl => (sub l hl).trans hI] at sum
    rw [zModEqAdd S hE (IsWindowRangeWeight.mprInProof logLeFinrank_19), ← mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (MeasureTheory.integral_nonneg fun _ => by positivity)) sum
    have : 0 ≤ (12 * radius ξ + 8) * t := by positivity
    nlinarith [mul_le_mul_of_nonneg_left one this, mul_nonneg (sq_nonneg (8 * m + 5 : ℝ)) ht.le]

end ArithmeticProofFramework.PrimePowerModules.IncludeFinTwoArrowEquivTheory
