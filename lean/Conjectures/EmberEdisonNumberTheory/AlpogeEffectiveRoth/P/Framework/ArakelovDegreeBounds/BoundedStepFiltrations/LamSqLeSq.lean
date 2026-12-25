module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.AddMonoidAlgebraCondition

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.TranscendentalAevalCondition
open RadialMetricAction

theorem mulLePow_44 {a b Z S β m : ℝ} (hS : 0 ≤ S) (hSLeZ : S ≤ Z) (ha : |a - Z| ≤ β) (hb : |b - S| ≤ β)
    (hm : Z ^ 2 - S ^ 2 ≤ 2 * m) : b * (a - b) ≤ m + 2 * β * Z + 2 * β ^ 2 := by
  obtain ⟨u, rfl⟩ : ∃ u, b = S + u := ⟨b - S, by ring⟩
  obtain ⟨v, rfl⟩ : ∃ v, a = Z + v := ⟨a - Z, by ring⟩
  rw [add_sub_cancel_left, abs_le] at ha hb
  have hβ : 0 ≤ β := by linarith [ha.1, ha.2]
  have main : S * (Z - S) ≤ m := by nlinarith
  have h₁ : S * v ≤ S * β := mul_le_mul_of_nonneg_left ha.2 hS
  have h₂ : u * (Z - S) ≤ β * (Z - S) := mul_le_mul_of_nonneg_right hb.2 (sub_nonneg.2 hSLeZ)
  have h₃ : -u * S ≤ β * S := mul_le_mul_of_nonneg_right (by linarith [hb.1]) hS
  have h₄ : β * S ≤ β * Z := mul_le_mul_of_nonneg_left hSLeZ hβ
  have h₅ : u * v ≤ β ^ 2 := by nlinarith [sq_nonneg (u - v), sq_le_sq' ha.1 ha.2, sq_le_sq' hb.1 hb.2]
  nlinarith [sq_nonneg u, sq_nonneg β]

def existsIdealMvPolynomial (k : ℕ) (v : Fin k) : ℤ := -((v : ℕ) : ℤ)

theorem injectiveGtOnePoint (K : Type*) [Ring K] (p : ℕ) [CharP K p] {k : ℕ} (hk : k ≤ p) :
    Function.Injective fun v => (existsIdealMvPolynomial k v : K) := fun v w h => by
  simp only [existsIdealMvPolynomial, Int.cast_neg, Int.cast_natCast, neg_inj] at h
  exact Fin.ext (CharP.natCast_injOn_Iio K p (v.2.trans_le hk) (w.2.trans_le hk) h)

theorem onePointIdentity_8 (K : Type) [Field K] {k : ℕ} (v : Fin k) :
    intMatrixCast K !![1, ((v : ℕ) : ℤ); 0, 1] = BinaryForms.toZeroMatrix (((existsIdealMvPolynomial k v : ℤ) : K) : OnePoint K) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [BinaryForms.toZeroMatrix, intMatrixCast, existsIdealMvPolynomial]

def dataInProof {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {k : ℕ} (hk : Function.Injective fun v => (existsIdealMvPolynomial k v : K))
    (z : Fin k → M.F) (R : ℕ) (hz : ∀ v, BinaryForms.IsIntegerStepWithin (z v) R) : BinaryForms.Data M k where
  g v := intMatrixCast K !![1, ((v : ℕ) : ℤ); 0, 1]
  det v := by simp [intMatrixCast, Matrix.det_fin_two]
  pairwise_point_ne v w h e := h (hk (by simpa [intMatrixCast, existsIdealMvPolynomial, eq_comm] using e))
  z := z
  R _ := R
  int := hz

theorem dataInProof_3 {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {k : ℕ} (D : BinaryForms.Data M k)
    (hg : ∀ v, D.g v = intMatrixCast K !![1, ((v : ℕ) : ℤ); 0, 1]) {Q : ℤ} (hQ : ∀ v : Fin k, ((Q + (v : ℕ) : ℤ) : K) ≠ 0) :
    D.subalgebraMvPolynomial ((Q : K), ((1 : ℤ) : K)) :=
  ⟨fun e => by simpa using congrArg Prod.snd e, fun v => by simpa [BinaryForms.Data.natDegreeNeEval, hg, intMatrixCast] using hQ v⟩

variable {p : ℕ} [Fact p.Prime] [NeZero p] {submoduleInProof_29 : ResidueGaussianGeometry p} {n j k : ℕ} {lam η α : ℝ} (S : LamDenseIsDenseLamData submoduleInProof_29 n lam η)

theorem distBound_21 (hk : k ≤ p) (D : BinaryForms.Data submoduleInProof_29.M k) (hg : ∀ v, D.g v = intMatrixCast _ !![1, ((v : ℕ) : ℤ); 0, 1]) {Q : ℤ}
    (hQ : D.subalgebraMvPolynomial (Q, (1 : ℤ))) (x : Fin k → S.W.M.F) :
    dist (D.ringHomBound (Q, (1 : ℤ))) (S.evalEqZero_2 (hZImpl p (existsIdealMvPolynomial k) x Q)) ≤ ∑ v, dist (D.z v) (S.evalEqZero_2 (x v)) := by
  have hc := injectiveGtOnePoint (AlgebraicClosure (ZMod p)) p hk
  have e : D.ringHomBound (Q, (1 : ℤ)) = hZImpl p (existsIdealMvPolynomial k) D.z Q := by
    rw [rangeBoundOnePointEq p hc submoduleInProof_29.mass D (fun v => (hg v).trans (onePointIdentity_8 _ v)), ← D.stepIdentityUnusedVariablesEq hQ, Int.cast_one]
  rw [e, LamDenseIsDenseLamData.evalEqZero_2, ← appInProof p hc]
  exact distBound_19 p hc _ _ Q

def lab {W : ResidueGaussianGeometry p} (T : TowerConstantsImpl W n lam η) (j : ℕ) (α : ℝ) (E E' : MixedSampleSpace → ZMod (p ^ n)) : W.M.F :=
  toNNRealSubmodule_2 η lam • (T.ValuationMvPolynomialCondition j α E ⊞₂ T.G j E')

theorem distBound_48 {s : Sc} (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) {X Y : MixedSampleSpace → ℤ} (hX : Loc X) (hY : Loc Y)
    {z : submoduleInProof_29.M.F} {δ : ℝ} (h : ∀ E E', FilterPrimesPrimesCondition s E X → FilterPrimesPrimesCondition s E' Y → dist z (S.evalEqZero_2 (lab S.T j α E E')) ≤ δ) (g : mixedRenamingGroup)
    {E E' : MixedSampleSpace → ZMod (p ^ n)} (hE : FilterPrimesPrimesCondition s E (moveVar g X)) (hEImpl : FilterPrimesPrimesCondition s E' (moveVar g Y)) :
    dist (g • z) (S.evalEqZero_2 (lab S.T j α E E')) ≤ δ := by
  refine le_of_eq_of_le ?_ (h _ _ (locInProof_18 hE hX) (locInProof_18 hEImpl hY))
  rw [← dist_smul g⁻¹, inv_smul_smul, ← S.appMapTopEq, lab, lab, smul_comm, isometrySmulLipschitzWithEq, (icc_5 S.T hj hα).eqv _ _ hE.1,
    (S.T.eqvReflSubmoduleMatrix j hj.le).eqv _ _ hEImpl.1]

theorem toNNRealLePow_3 {W : ResidueGaussianGeometry p} (T : TowerConstantsImpl W n lam η) (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) (hw : 0 ≤ windowMass η)
    (hl : 0 ≤ lo η lam) {E E'} (hE : IsUniformLocal E) (hEImpl : IsUniformLocal E') :
    radius (lab T j α E E') ≤ 2 * lo η lam * √(n * windowMass η) := by
  rw [lab, valuationIdentity_3, toNNRealSubmodule_2, Real.coe_toNNReal _ hl]
  have := (spanLeCard _ _).trans (add_le_add (mulBoundInProof_12 T hj hα hw hE) (lamBound_19 T hj.le hw hEImpl))
  nlinarith

theorem hLeAdd {k l η β Z τ ν ω : ℝ} (hk : 1 ≤ k) (hl : 0 ≤ l) (hτ : 1 ≤ τ) (hν : 1 ≤ ν) (hω : 0 ≤ ω)
    (hη : η ≤ 1 / τ) (hβ₀ : 0 ≤ β) (hβ : β ≤ l * ω / (8 * ν * τ)) (dependsOnInProof_13 : 0 ≤ Z) (hZImpl : Z ≤ k * (2 * l * (ν * ω))) :
    k * l * ((1 + η) * l * ω ^ 2) + 2 * β * Z + 2 * β ^ 2 ≤ (1 + 3 / τ) * (k * l ^ 2 * ω ^ 2) := by
  have inlInProof_57 : 0 < τ := by linarith
  have h₁ : k * l * ((1 + η) * l * ω ^ 2) ≤ (1 + 1 / τ) * (k * l ^ 2 * ω ^ 2) :=
    calc _ = (1 + η) * (k * l ^ 2 * ω ^ 2) := by ring
      _ ≤ _ := by gcongr
  have h₂ : 2 * β * Z ≤ 1 / τ * (k * l ^ 2 * ω ^ 2) :=
    calc 2 * β * Z ≤ 2 * (l * ω / (8 * ν * τ)) * (k * (2 * l * (ν * ω))) := by gcongr
      _ = 1 / 2 * (1 / τ * (k * l ^ 2 * ω ^ 2)) := by field_simp; ring
      _ ≤ _ := by
        have : 0 ≤ 1 / τ * (k * l ^ 2 * ω ^ 2) := by positivity
        linarith
  have h₃ : 2 * β ^ 2 ≤ 1 / τ * (k * l ^ 2 * ω ^ 2) :=
    calc 2 * β ^ 2 ≤ 2 * (l * ω / (8 * ν * τ)) ^ 2 := by gcongr
      _ = 1 / τ * (1 / (32 * ν ^ 2 * τ) * l ^ 2 * ω ^ 2) := by field_simp; ring
      _ ≤ _ := by
        gcongr
        refine le_trans ?_ hk
        rw [div_le_one (by positivity)]
        nlinarith [one_le_pow₀ (n := 2) hν]
  have : (1 + 3 / τ) * (k * l ^ 2 * ω ^ 2) = (1 + 1 / τ) * (k * l ^ 2 * ω ^ 2) + 2 * (1 / τ * (k * l ^ 2 * ω ^ 2)) := by
    ring
  linarith

variable (hw : AddMonoidAlgebraCondition η lam) (hl : 2 ≤ lam) (hj : j < n) (hk : 5 ≤ k) (hkp : k ≤ p) (hα : 1 / 2 ≤ α) (hα' : α ≤ 1)
  {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal (pairVariables E₁ E₂)) (Q : ℤ)
include hw hj hk hkp hα hα' hE

theorem labLam {W : ResidueGaussianGeometry p} (T : TowerConstantsImpl W n lam η) :
    let x := fun v : Fin k => lab T j α (isHomogeneousMemAlgebraMap E₁ E₂ (existsIdealMvPolynomial k v)) E₂
    (∀ v, (k * radius (x v)) ^ 2 - radius (hZImpl p (existsIdealMvPolynomial k) x Q) ^ 2 ≤ 2 * k * lo η lam * (hiEnd η lam - lo η lam)) ∧
    dist (((k : ℝ≥0) * toNNRealSubmodule_2 η lam)⁻¹ • hZImpl p (existsIdealMvPolynomial k) x Q)
      (T.ValuationMvPolynomialCondition j (α - 1 / k) (isHomogeneousMemAlgebraMap E₁ E₂ Q) ⊞₂ T.ValuationMvPolynomialCondition j (1 / k) E₂) ≤ η * √(2 * windowMass η) / k := by
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  refine T.toNNRealDist j hj k (existsIdealMvPolynomial k) Q α E₁ E₂ (by omega) (injectiveGtOnePoint _ p hkp) (le_trans ?_ hα) hα' hE
  rw [div_le_iff₀ (by linarith)]
  linarith [hw.expBound_4, hw.small]

include hl
theorem distLeAdd_9 {h : submoduleInProof_29.M.F} {e : ℝ}
    (hh : dist h (S.evalEqZero_2 (hZImpl p (existsIdealMvPolynomial k) (fun v => lab S.T j α (isHomogeneousMemAlgebraMap E₁ E₂ (existsIdealMvPolynomial k v)) E₂) Q)) ≤ k * lo η lam * e) :
    dist (((k : ℝ≥0) * toNNRealSubmodule_2 η lam)⁻¹ • h) (S.evalEqZero_2 (S.T.ValuationMvPolynomialCondition j (α - 1 / k) (isHomogeneousMemAlgebraMap E₁ E₂ Q) ⊞₂ S.T.ValuationMvPolynomialCondition j (1 / k) E₂)) ≤
      e + 2 * η * √(windowMass η) / k := by
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hlo : 0 < lo η lam := by linarith [hw.mulBoundInProof_2]
  have h₁ := (labLam hw hj hk hkp hα hα' hE Q S.T).2
  rw [← S.distIdentity_8, S.isometryDistEqEq] at h₁
  refine (dist_triangle _ _ _).trans (add_le_add ?_ (h₁.trans ?_))
  · rw [RadialMetricAction.distIdentity, NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, toNNRealSubmodule_2, Real.coe_toNNReal _ hlo.le,
      inv_mul_le_iff₀ (by positivity)]
    exact hh
  · have : √(2 * windowMass η) ≤ 2 * √(windowMass η) := by
      rw [Real.sqrt_mul two_pos.le]
      gcongr
      exact Real.sqrt_le_iff.2 ⟨two_pos.le, by norm_num⟩
    have := hw.pos
    calc η * √(2 * windowMass η) / k ≤ η * (2 * √(windowMass η)) / k := by gcongr
      _ = _ := by ring

theorem sumLeLam {W : ResidueGaussianGeometry p} (T : TowerConstantsImpl W n lam η) {t β b : ℝ} {a : Fin k → ℝ} (ht : 1 ≤ t) (hη : η ≤ 1 / √t)
    (hβ : β ≤ lo η lam * √(windowMass η) / (8 * √n * √t))
    (ha : ∀ v, k * |a v - radius (lab T j α (isHomogeneousMemAlgebraMap E₁ E₂ (existsIdealMvPolynomial k v)) E₂)| ≤ β)
    (hb : |b - radius (hZImpl p (existsIdealMvPolynomial k) (fun v => lab T j α (isHomogeneousMemAlgebraMap E₁ E₂ (existsIdealMvPolynomial k v)) E₂) Q)| ≤ β) :
    b * (∑ v, a v - b) ≤ (1 + 3 / √t) * (k * lo η lam ^ 2 * windowMass η) := by
  set x := fun v : Fin k => lab T j α (isHomogeneousMemAlgebraMap E₁ E₂ (existsIdealMvPolynomial k v)) E₂ with hx
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hlo : 0 ≤ lo η lam := by linarith [hw.mulBoundInProof_2]
  have hw0 : 0 ≤ windowMass η := by linarith [hw.hLe_7, hw.pos]
  have dependsOnInProof_13 : 0 ≤ ∑ v, radius (x v) := Finset.sum_nonneg fun v _ => valueNonneg _
  obtain ⟨v₀, -, hv₀⟩ := Finset.exists_max_image Finset.univ (fun v => radius (x v)) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hZImpl : ∑ v, radius (x v) ≤ k * radius (x v₀) := by simpa using Finset.sum_le_card_nsmul _ _ _ hv₀
  have hm := (labLam hw hj hk hkp hα hα' hE Q T).1 v₀
  have hsum : |∑ v, a v - ∑ v, radius (x v)| ≤ β := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_mul_le_mul_left ?_ (show (0 : ℝ) < k by linarith))
    rw [Finset.mul_sum]
    simpa using Finset.sum_le_card_nsmul Finset.univ _ _ fun v _ => ha v
  refine (mulLePow_44 (m := k * lo η lam * ((1 + η) * lo η lam * √(windowMass η) ^ 2)) (valueNonneg _)
    (sumBound_9 p (injectiveGtOnePoint _ p hkp) x Q) hsum hb ?_).trans ?_
  · have := mul_le_mul_of_nonneg_left hw.len (show 0 ≤ 2 * k * lo η lam by positivity)
    rw [Real.sq_sqrt hw0]
    linarith [pow_le_pow_left₀ dependsOnInProof_13 hZImpl 2]
  · have hn : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have := hLeAdd (k := k)     (by linarith) hlo (Real.one_le_sqrt.2 ht) (Real.one_le_sqrt.2 hn)
      (Real.sqrt_nonneg (windowMass η)) hη ((abs_nonneg _).trans hb) hβ dependsOnInProof_13 (hZImpl.trans ?_)
    · rwa [Real.sq_sqrt hw0] at this ⊢
    · gcongr
      rw [← Real.sqrt_mul (Nat.cast_nonneg n)]
      exact toNNRealLePow_3 T hj ⟨by linarith, hα'⟩ hw0 hlo (shiftZMod hE _) (indepIff.1 hE).2.1

end ArithmeticProofFramework.ResidueGeometry.TranscendentalAevalCondition
