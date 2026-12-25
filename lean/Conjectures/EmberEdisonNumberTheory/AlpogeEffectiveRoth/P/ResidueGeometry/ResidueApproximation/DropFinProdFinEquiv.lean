import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ResidueApproximation.NameIsRat
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.UnipotentAveraging.InjectiveLePow
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.UnipotentAveraging.ExpMemC

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DenseGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction Finset

namespace CharZeroSupportMonomialCondition

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {k : ℕ}

theorem distLeAdd_36 [Infinite K] (D D' : BinaryForms.Data M k) (b : Fin k) (hg : ∀ a ≠ b, D.g a = D'.g a)
    (hz : ∀ a ≠ b, D.z a = D'.z a) {p : K × K} (hp : p ≠ 0) :
    dist (D.saturatedFiltration.fiber p) (D'.saturatedFiltration.fiber p) ≤ radius (D.z b) + radius (D'.z b) := by
  classical
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have := b.pos; omega⟩
  let drop : BinaryForms.Data M (j + 1) → BinaryForms.Data M (j + 1) := fun E =>
    { E with z := Function.update E.z b 0, R := Function.update E.R b 0,
             int := fun a => by
               by_cases h : a = b
               · subst h; simpa using ExpectSumCommExpectConstTheory.ceilNonpos
               · simpa [Function.update_of_ne h] using E.int a }
  let sumMemSubmodule_2 : BinaryForms.Data M j :=
    { g := D.g ∘ b.succAbove, det := fun v => D.det _,
      pairwise_point_ne := fun v w h => D.pairwise_point_ne (b.succAbove_right_injective.ne h),
      z := D.z ∘ b.succAbove, R := D.R ∘ b.succAbove, int := fun v => D.int _ }
  have isOpenMemTarget : ∀ E : BinaryForms.Data M (j + 1), dist (E.saturatedFiltration.fiber p) ((drop E).saturatedFiltration.fiber p) ≤ radius (E.z b) := fun E => by
    refine (BinaryForms.distBound_11 E (drop E) rfl p hp).trans_eq ?_
    rw [Finset.sum_eq_single b (fun a _ ha => by simp [drop, Function.update_of_ne ha]) (by simp)]
    simp [drop, radius]
  have left : ∀ E : BinaryForms.Data M (j + 1), (∀ a ≠ b, E.g a = D.g a) → (∀ a ≠ b, E.z a = D.z a) →
      (drop E).saturatedFiltration.fiber p = sumMemSubmodule_2.saturatedFiltration.fiber p := fun E hE hEImpl => by
    have := BinaryForms.natAbsIdentity_4 sumMemSubmodule_2 (drop E) b.succAboveEmb 0
      (fun v => ⟨1, by simp [drop, sumMemSubmodule_2, hE _ (b.succAbove_ne v)]⟩)
      (fun v => by simp [drop, sumMemSubmodule_2, hEImpl _ (b.succAbove_ne v)])
      (fun w hw => by
        obtain rfl : w = b := by simpa using hw
        simp [drop]) p 1 one_ne_zero
    simpa using this
  have e₁ := left D (fun _ _ => rfl) (fun _ _ => rfl)
  have e₂ := left D' (fun a ha => (hg a ha).symm) (fun a ha => (hz a ha).symm)
  have n₁ := isOpenMemTarget D
  have n₂ := isOpenMemTarget D'
  rw [e₁] at n₁
  rw [e₂] at n₂
  linarith [dist_triangle_right (D.saturatedFiltration.fiber p) (D'.saturatedFiltration.fiber p) (sumMemSubmodule_2.saturatedFiltration.fiber p)]


def existsIdealMvPolynomial {m' : ℕ} (σ : Fin k → Fin m') (a : Fin k) : ℕ := (finProdFinEquiv (a, σ a) : ℕ) + 1

theorem injectiveGtOnePoint {m' : ℕ} (σ : Fin k → Fin m') : Function.Injective (existsIdealMvPolynomial σ) := fun _ _ h =>
  (Prod.mk.inj (finProdFinEquiv.injective (Fin.ext (Nat.succ_injective h)))).1

theorem algebraMapMemI {m' : ℕ} (σ : Fin k → Fin m') (a : Fin k) : 1 ≤ existsIdealMvPolynomial σ a ∧ existsIdealMvPolynomial σ a ≤ k * m' :=
  ⟨Nat.le_add_left 1 _, (finProdFinEquiv (a, σ a)).2⟩

theorem updateEqFinProdFinEquiv {m' : ℕ} (σ : Fin k → Fin m') (b : Fin k) (i : Fin m') :
    existsIdealMvPolynomial (Function.update σ b i) b = (finProdFinEquiv (b, i) : ℕ) + 1 := by
  simp [existsIdealMvPolynomial]

theorem updateIdentity_14 {m' : ℕ} (σ : Fin k → Fin m') {a b : Fin k} (h : a ≠ b) (i : Fin m') :
    existsIdealMvPolynomial (Function.update σ b i) a = existsIdealMvPolynomial σ a := by
  simp [existsIdealMvPolynomial, Function.update_of_ne h]

variable [CharZero K]

def dataInProof (z : ℕ → M.F) {R : ℕ} (hz : ∀ s, BinaryForms.IsIntegerStepWithin (z s) R) (x : Fin k → ℕ) (hx : Function.Injective x) :
    BinaryForms.Data M k where
  g a := intMatrixCast K !![1, -(x a : ℤ); 0, 1]
  det a := by simp [Matrix.det_fin_two]
  pairwise_point_ne a b h := by simpa [intMatrixCast] using (hx.ne h).symm
  z a := z (x a)
  R _ := R
  int a := hz _

theorem dataLeMatrix (z : ℕ → M.F) {R : ℕ} (hz : ∀ s, BinaryForms.IsIntegerStepWithin (z s) R) (x : Fin k → ℕ)
    (hx : Function.Injective x) :
    (dataInProof z hz x hx).saturatedFiltration.limUnderCofinite (dataInProof z hz x hx).saturatedFiltration ≤
      ∑ a, conePairing (z (x a)) ((dataInProof z hz x hx).saturatedFiltration.fiber ((x a : K), 1)) := by
  rw [← BinaryForms.Data.onePointInftyEq, BinaryForms.Data.TotalDegreeTopCondition]
  have dg := ExpectSumCommExpectConstTheory.valueNonneg_59 (dataInProof z hz x hx).saturatedFiltration
  have powNeZero : ∀ a, (dataInProof z hz x hx).saturatedFiltration.matrixLimUnder ((dataInProof z hz x hx).g a) ((dataInProof z hz x hx).z a)
      ((dataInProof z hz x hx).R a) ≤ conePairing (z (x a)) ((dataInProof z hz x hx).saturatedFiltration.fiber ((x a : K), 1)) := fun a => by
    have := (BinaryForms.limUnderLeMatrix ((dataInProof z hz x hx).det a) (dataInProof z hz x hx).saturatedFiltration _ _
      ((dataInProof z hz x hx).int a)).2
    have e : (-(dataInProof z hz x hx).g a 0 1, (dataInProof z hz x hx).g a 0 0) = ((x a : K), 1) := by
      simp [dataInProof, intMatrixCast]
    rwa [e] at this
  linarith [Finset.sum_le_sum fun a (_ : a ∈ univ) => powNeZero a]

theorem powBoundInProof_382 {k G E r : ℝ} (hk : 0 < k) (h : G - k * E ≤ k * (2 * r ^ 2)) :
    r ^ 2 + k⁻¹ ^ 2 * G - 2 * k⁻¹ * E ≤ r ^ 2 - k⁻¹ ^ 2 * G + 4 * r ^ 2 * k⁻¹ := by
  have injectiveEqAlgebraMap := mul_le_mul_of_nonneg_left h (sq_nonneg k⁻¹)
  have e₁ : k⁻¹ ^ 2 * (G - k * E) = k⁻¹ ^ 2 * G - k⁻¹ * E := by field_simp
  have e₂ : k⁻¹ ^ 2 * (k * (2 * r ^ 2)) = 2 * r ^ 2 * k⁻¹ := by field_simp
  linarith

end CharZeroSupportMonomialCondition

open CharZeroSupportMonomialCondition in
theorem neZeroSupportMonomial : CharZeroSupportMonomialCondition := by
  intro K _ _ M k m' R z r hk hm hz hr
  classical
  have : NeZero m' := ⟨by omega⟩
  let D : (Fin k → Fin m') → BinaryForms.Data M k := fun σ => dataInProof z hz (existsIdealMvPolynomial σ) (injectiveGtOnePoint σ)
  let h : (Fin k → Fin m') → ℕ → M.F := fun σ x => (D σ).saturatedFiltration.fiber ((x : K), 1)
  let G : (Fin k → Fin m') → ℝ := fun σ => (D σ).saturatedFiltration.limUnderCofinite (D σ).saturatedFiltration
  let f : Fin k → (Fin k → Fin m') → ℝ := fun b σ => conePairing (z (existsIdealMvPolynomial σ b)) (h σ (existsIdealMvPolynomial σ b))
  let q : (Fin k → Fin m') → Fin k → Fin m' → ℝ := fun σ b i =>
    conePairing (z (existsIdealMvPolynomial (Function.update σ b i) b)) (h σ (existsIdealMvPolynomial (Function.update σ b i) b))
  have tendstoGtAtTop : 0 ≤ r := hr 0 ▸ dist_nonneg
  have deg : ∀ σ, G σ ≤ ∑ b, f b σ := fun σ => dataLeMatrix z hz (existsIdealMvPolynomial σ) (injectiveGtOnePoint σ)
  have move : ∀ σ b i, f b (Function.update σ b i) - q σ b i ≤ 2 * r ^ 2 := fun σ b i => by
    refine (matrixLeDist _ _ _).trans ?_
    have isOpenMemTarget : dist (h (Function.update σ b i) (existsIdealMvPolynomial (Function.update σ b i) b))
        (h σ (existsIdealMvPolynomial (Function.update σ b i) b)) ≤ r + r :=
      (distLeAdd_36 (D (Function.update σ b i)) (D σ) b
        (fun a ha => by simp [D, dataInProof, updateIdentity_14 σ ha])
        (fun a ha => by simp [D, dataInProof, updateIdentity_14 σ ha]) (ExpectSumCommExpectConstTheory.valueNeZero_4 (K := K) _)).trans_eq
        (congrArg₂ (· + ·) (hr _) (hr _))
    rw [hr]
    nlinarith
  have avg : ∀ σ, (k : ℝ) * (𝔼 s : Fin (k * m'), conePairing (z (s + 1)) (h σ (s + 1))) = ∑ b, 𝔼 i, q σ b i := fun σ => by
    rw [← Fintype.expect_equiv finProdFinEquiv (fun p => conePairing (z (finProdFinEquiv p + 1)) (h σ (finProdFinEquiv p + 1)))
      _ (fun _ => rfl), ← univ_product_univ, expect_product]
    have := Fintype.card_mul_expect fun b : Fin k => 𝔼 i, q σ b i
    rw [Fintype.card_fin] at this
    rw [← this]
    simp only [q, updateEqFinProdFinEquiv]
  have swap : 𝔼 σ, ∑ b, 𝔼 i, f b (Function.update σ b i) = 𝔼 σ, ∑ b, f b σ := by
    rw [expect_sum_comm, expect_sum_comm]
    exact sum_congr rfl fun b _ => ExpectSumCommExpectConstTheory.updateIdentity_4 (f b) b
  have bound : ∀ σ, ∑ b, 𝔼 i, f b (Function.update σ b i) - ∑ b, 𝔼 i, q σ b i ≤ k * (2 * r ^ 2) := fun σ => by
    rw [← sum_sub_distrib]
    calc _ ≤ ∑ _b : Fin k, 2 * r ^ 2 := sum_le_sum fun b _ => by
          rw [← expect_sub_distrib]
          exact expect_le univ_nonempty fun i _ => move σ b i
      _ = k * (2 * r ^ 2) := by simp
  have mean : 𝔼 σ, (G σ - k * 𝔼 s : Fin (k * m'), conePairing (z (s + 1)) (h σ (s + 1))) ≤ k * (2 * r ^ 2) := by
    have le : 𝔼 σ, (G σ - k * 𝔼 s : Fin (k * m'), conePairing (z (s + 1)) (h σ (s + 1))) ≤
        𝔼 σ, ((∑ b, f b σ - ∑ b, 𝔼 i, f b (Function.update σ b i)) +
          (∑ b, 𝔼 i, f b (Function.update σ b i) - ∑ b, 𝔼 i, q σ b i)) :=
      expect_le_expect fun σ _ => by rw [avg]; linarith [deg σ]
    have e : 𝔼 σ, (∑ b, f b σ - ∑ b, 𝔼 i, f b (Function.update σ b i)) = 0 := by
      rw [expect_sub_distrib, swap, sub_self]
    rw [expect_add_distrib, e, zero_add] at le
    exact le.trans (expect_le univ_nonempty fun σ _ => bound σ)
  obtain ⟨σ, -, hσ⟩ := exists_le_of_expect_le univ_nonempty mean
  refine ⟨existsIdealMvPolynomial σ, D σ, algebraMapMemI σ, fun a => rfl, fun a => rfl, fun a => rfl, ?_⟩
  have norm : ∀ x : ℕ, radius (h σ x) ^ 2 = G σ := fun x => ((D σ).saturatedFiltration.powIdentity_8 (ExpectSumCommExpectConstTheory.valueNeZero_4 _)).symm
  have term : ∀ s : Fin (k * m'), dist (z (s + 1)) ((k : ℝ≥0)⁻¹ • h σ (s + 1)) ^ 2 =
      r ^ 2 + (k : ℝ)⁻¹ ^ 2 * G σ - 2 * (k : ℝ)⁻¹ * conePairing (z (s + 1)) (h σ (s + 1)) := fun s => by
    rw [integrableOnEqIoi, valuationIdentity_3, matrixIdentity_2, hr, mul_pow, norm]
    push_cast
    ring
  have zero : radius ((k : ℝ≥0)⁻¹ • (D σ).saturatedFiltration.fiber (0, 1)) ^ 2 = (k : ℝ)⁻¹ ^ 2 * G σ := by
    rw [valuationIdentity_3, mul_pow, ← (D σ).saturatedFiltration.powIdentity_8 (ExpectSumCommExpectConstTheory.valueNeZero_4 _)]
    push_cast
    rfl
  have : NeZero (k * m') := ⟨Nat.mul_ne_zero hk.ne' hm.ne'⟩
  change 𝔼 s : Fin (k * m'), dist (z (s + 1)) ((k : ℝ≥0)⁻¹ • h σ (s + 1)) ^ 2 ≤ _
  rw [expect_congr rfl fun s _ => term s, zero, expect_sub_distrib, expect_add_distrib, ← mul_expect,
    ← mul_expect, Fintype.expect_const, Fintype.expect_const, div_eq_mul_inv]
  exact powBoundInProof_382 (by exact_mod_cast hk) hσ

end Arithmetic.E.DenseGeometryEstimates
