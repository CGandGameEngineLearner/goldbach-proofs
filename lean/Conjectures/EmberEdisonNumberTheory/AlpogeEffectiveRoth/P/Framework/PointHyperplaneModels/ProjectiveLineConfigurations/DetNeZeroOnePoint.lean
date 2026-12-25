module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.OneCoordSub
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.TendstoGtNatAbs

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.PerfectRingInfiniteTheory_2
open RadialMetricAction IsCompleteCAT0 BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {k k' : ℕ}

theorem mulDistinct_5 {v w : OnePoint K} (h : v ≠ w) :
    toZeroMatrix v 0 0 * toZeroMatrix w 0 1 ≠ toZeroMatrix v 0 1 * toZeroMatrix w 0 0 := by
  cases v <;> cases w <;> simp_all [toZeroMatrix, eq_comm]

def existsMvPolynomialIdeal (nd : Fin k ↪ OnePoint K) (y : Fin k → OneCoordFiltration M) (R : ℕ) : Data M k where
  g v := toZeroMatrix (nd v)
  det v := by rw [matrixEqOne_2]; exact one_ne_zero
  pairwise_point_ne _ _ h := mulDistinct_5 (nd.injective.ne h)
  z v := roundedTruncation R (y v)
  R _ := R
  int _ := rangeStepIdentity R _

theorem valueEqZero_181 (nd : Fin k ↪ OnePoint K) (y : Fin k → OneCoordFiltration M) (R : ℕ) (v : Fin k) :
    (existsMvPolynomialIdeal nd y R).natDegreeNeEval v (homogeneousCoords (nd v)) = 0 := (matrixIff_5 _ _).2 rfl

theorem existsCrossNeOrEq {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {p : K × K} (hp : p ≠ 0)
    (h : g 0 0 * p.1 + g 0 1 * p.2 = 0) (h' : g' 0 0 * p.1 + g' 0 1 * p.2 = 0) : ∃ c : K, g' 0 = c • g 0 := by
  have cross : g 0 0 * g' 0 1 = g 0 1 * g' 0 0 := by
    rcases ne_or_eq p.1 0 with h₁ | h₁
    · exact mul_right_cancel₀ h₁ (by linear_combination g' 0 1 * h - g 0 1 * h')
    · have h₂ : p.2 ≠ 0 := fun h₂ => hp (Prod.ext h₁ h₂)
      exact mul_right_cancel₀ h₂ (by linear_combination g 0 0 * h' - g' 0 0 * h)
  rw [Matrix.det_fin_two] at hg
  rcases ne_or_eq (g 0 0) 0 with h₀ | h₀
  · refine ⟨g' 0 0 / g 0 0, funext fun i => ?_⟩
    fin_cases i
    · simp [h₀]
    · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination cross
  · have h₁ : g 0 1 ≠ 0 := fun h₁ => hg (by simp [h₀, h₁])
    refine ⟨g' 0 1 / g 0 1, funext fun i => ?_⟩
    fin_cases i
    · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination -cross
    · simp [h₁]

theorem injectiveInProof_27 (D : Data M k) {nd : Fin k → OnePoint K} (hg : ∀ v, D.natDegreeNeEval v (homogeneousCoords (nd v)) = 0) :
    Function.Injective nd := fun v w e => by
  by_contra hNeInProof
  obtain ⟨c, hc⟩ := existsCrossNeOrEq (g' := D.g w) (D.det v) (valueNeZero_4 (nd v)) (hg v) (e ▸ hg w)
  refine D.pairwise_point_ne hNeInProof ?_
  simp only [hc, Pi.smul_apply, smul_eq_mul]
  ring

theorem zIdentityEqZero (R : ℕ) : roundedTruncation R (0 : M.F) = 0 := (IsIntegerStepWithin.aevalIff.mono R.zero_le).zIdentity

theorem zIdentityBound (R : ℕ) {x y : M.F} (h : x ≤ y) : roundedTruncation R x ≤ roundedTruncation R y :=
  fun _ => L2Filtration.exactsLeRflLe_3 _ h _

theorem appCone {M' : FiniteMassSubmoduleSystem.{0} K} (φ : M.toSubmoduleSystem.Hom M'.toSubmoduleSystem)
    (hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := M') (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A) (R : ℕ) (x : M.F) :
    FiniteMassSubmoduleSystem.mapFiltration φ hφ (roundedTruncation R x) = roundedTruncation R (FiniteMassSubmoduleSystem.mapFiltration φ hφ x) := by
  rw [roundedTruncation, roundedTruncation, ← FiniteMassSubmoduleSystem.coneIdentity_6]
  rfl

variable [Infinite K]

theorem detHgEq (D : Data M k) (D' : Data M k') (e : Fin k ↪ Fin k') {nd : Fin k → OnePoint K}
    (hg : ∀ v, D.natDegreeNeEval v (homogeneousCoords (nd v)) = 0) (hg' : ∀ v, D'.natDegreeNeEval (e v) (homogeneousCoords (nd v)) = 0) (hz : ∀ v, D'.z (e v) = D.z v)
    (h0 : ∀ w ∉ Set.range e, D'.z w = 0) (p : K × K) {c : K} (hc : c ≠ 0) : D'.saturatedFiltration.fiber (c • p) = D.saturatedFiltration.fiber p := by
  simpa using natAbsIdentity_4 D D' e 0 (fun v => existsCrossNeOrEq (D.det v) (valueNeZero_4 _) (hg v) (hg' v))
    (fun v => by simp [hz]) h0 p c hc

def dualNumber_5 (nd : Fin k ↪ OnePoint K) (y : Fin k → OneCoordFiltration M) (R : ℕ) (s : OnePoint K) : OneCoordFiltration M := (existsMvPolynomialIdeal nd y R).saturatedFiltration.fiber (homogeneousCoords s)

variable (nd : Fin k ↪ OnePoint K) (y y' : Fin k → OneCoordFiltration M) (R R' : ℕ) (s : OnePoint K)

theorem reflElimEq (D : Data M k) (hg : ∀ v, D.natDegreeNeEval v (homogeneousCoords (nd v)) = 0) (hz : ∀ v, D.z v = roundedTruncation R (y v)) :
    D.saturatedFiltration.fiber (homogeneousCoords s) = dualNumber_5 nd y R s := by
  simpa [dualNumber_5] using detHgEq (existsMvPolynomialIdeal nd y R) D (.refl _) (valueEqZero_181 nd y R) hg hz (fun w hw => (hw ⟨w, rfl⟩).elim)
    (homogeneousCoords s) one_ne_zero

theorem zIdentityOneNeZeroEq {aEqZero_2 : Fin k' ↪ OnePoint K} {y' : Fin k' → OneCoordFiltration M} (e : Fin k ↪ Fin k') (hn : ∀ v, aEqZero_2 (e v) = nd v)
    (hy : ∀ v, y' (e v) = y v) (h0 : ∀ w ∉ Set.range e, y' w = 0) : dualNumber_5 aEqZero_2 y' R s = dualNumber_5 nd y R s := by
  simpa [dualNumber_5] using detHgEq (existsMvPolynomialIdeal nd y R) (existsMvPolynomialIdeal aEqZero_2 y' R) e (valueEqZero_181 nd y R)
    (fun v => hn v ▸ valueEqZero_181 aEqZero_2 y' R (e v))
    (fun v => congrArg (roundedTruncation R) (hy v)) (fun w hw => (congrArg (roundedTruncation R) (h0 w hw)).trans (zIdentityEqZero R))
    (homogeneousCoords s) one_ne_zero

theorem distBound_121 : dist (dualNumber_5 nd y R s) (dualNumber_5 nd y' R' s) ≤ ∑ v, dist (roundedTruncation R (y v)) (roundedTruncation R' (y' v)) :=
  distBound_11 (existsMvPolynomialIdeal nd y R) (existsMvPolynomialIdeal nd y' R') rfl _ (valueNeZero_4 s)

theorem matrixBound_90 (u : OneCoordFiltration M) : ∑ v, conePairing (roundedTruncation R (y v)) u ≤ conePairing (dualNumber_5 nd y R s) u :=
  aIdentity (existsMvPolynomialIdeal nd y R) _ (valueNeZero_4 s) u

theorem zIdentityIdentity_2 : (dualNumber_5 nd y R s).firstMoment = ∑ v, (roundedTruncation R (y v)).firstMoment := (existsMvPolynomialIdeal nd y R).sumIdentity_3 (valueNeZero_4 s)

theorem stepIdentity_38 (s' : OnePoint K) (a : ℝ) : val ((dualNumber_5 nd y R s).step a) = val ((dualNumber_5 nd y R s').step a) :=
  (SaturatedFamily.tendstoNhdsUniqueEq _ (valueNeZero_4 s)).trans (SaturatedFamily.tendstoNhdsUniqueEq _ (valueNeZero_4 s')).symm

theorem stepBoundLe (h : ∀ v, y v ≤ y' v) : dualNumber_5 nd y R s ≤ dualNumber_5 nd y' R s := fun a =>
  SaturatedFamily.iSupMonoSubmoduleSystemLe (stepBoundInProof_12 (existsMvPolynomialIdeal nd y R) (existsMvPolynomialIdeal nd y' R) rfl (fun v => zIdentityBound R (h v)) a) _

theorem natAbsIdentity_14 (q : Fin k → ℤ) (h : ∀ v, roundedTruncation R' (y' v) = (roundedTruncation R (y v)).shift (q v)) :
    dualNumber_5 nd y' R' s = (dualNumber_5 nd y R s).shift (∑ v, q v : ℤ) := by
  simpa [dualNumber_5] using natAbsIdentity_4 (existsMvPolynomialIdeal nd y R) (existsMvPolynomialIdeal nd y' R') (.refl _) q (fun v => ⟨1, (one_smul _ _).symm⟩) h
    (fun w hw => (hw ⟨w, rfl⟩).elim) (homogeneousCoords s) 1 one_ne_zero

theorem appCone_4 {M' : FiniteMassSubmoduleSystem.{0} K} (φ : M.toSubmoduleSystem.Hom M'.toSubmoduleSystem)
    (hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := M') (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A) :
    dualNumber_5 nd (fun v => FiniteMassSubmoduleSystem.mapFiltration φ hφ (y v)) R s = FiniteMassSubmoduleSystem.mapFiltration φ hφ (dualNumber_5 nd y R s) :=
  appData φ hφ (existsMvPolynomialIdeal nd y R) (existsMvPolynomialIdeal nd _ R) rfl (fun v => (appCone φ hφ R (y v)).symm) _

theorem zIdentityIdentity_3 (nd : Fin 2 ↪ OnePoint K) (y : Fin 2 → OneCoordFiltration M) :
    dualNumber_5 nd y R s = roundedTruncation R (y 0) ⊞₂ roundedTruncation R (y 1) := sumIdentitySumUnivTwoEq (existsMvPolynomialIdeal nd y R) _ (valueNeZero_4 s)

theorem zIdentityIdentity_4 (nd : Fin 1 ↪ OnePoint K) (y : Fin 1 → OneCoordFiltration M) : dualNumber_5 nd y R s = roundedTruncation R (y 0) :=
  sumIdentitySumUnivOneEq (existsMvPolynomialIdeal nd y R) _ (valueNeZero_4 s)

theorem dualNumberEqZero (nd : Fin 0 ↪ OnePoint K) (y : Fin 0 → OneCoordFiltration M) : dualNumber_5 nd y R s = 0 :=
  valueEqZero_127 (existsMvPolynomialIdeal nd y R) _ (valueNeZero_4 s)

omit [Infinite K] in
def move (D : Data M k) (γ : GL (Fin 2) K) : Data M k where
  g v := D.g v * γ
  det v := by rw [Matrix.det_mul]; exact mul_ne_zero (D.det v) γ.det_ne_zero
  pairwise_point_ne v w h e := by
    have hγ := γ.det_ne_zero
    rw [Matrix.det_fin_two] at hγ
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at e
    exact D.pairwise_point_ne h (mul_right_cancel₀ hγ (by linear_combination e))
  z := D.z
  R := D.R
  int := D.int

theorem moveAddIdentityEq [DecidableEq K] (γ : GL (Fin 2) K) {aEqZero_2 : Fin k ↪ OnePoint K} (h : ∀ v, aEqZero_2 v = γ • nd v) :
    dualNumber_5 aEqZero_2 y R (γ • s) = dualNumber_5 nd y R s := by
  rw [← reflElimEq nd y R s (move (existsMvPolynomialIdeal aEqZero_2 y R) γ) (fun v => ?_) fun _ => rfl,
    addIdentity_63 (existsMvPolynomialIdeal aEqZero_2 y R) (move (existsMvPolynomialIdeal aEqZero_2 y R) γ) γ γ.det_ne_zero (fun _ => rfl) rfl]
  · obtain ⟨c, hc, e⟩ := depIdentityEq γ s
    rw [e]
    exact (detHgEq _ _ (.refl _) (valueEqZero_181 aEqZero_2 y R) (valueEqZero_181 aEqZero_2 y R) (fun _ => rfl)
      (fun w hw => (hw ⟨w, rfl⟩).elim) _ hc).symm
  · obtain ⟨c, -, e⟩ := depIdentityEq γ (nd v)
    have h₀ := valueEqZero_181 aEqZero_2 y R v
    have h₁ := congrArg Prod.fst e
    have h₂ := congrArg Prod.snd e
    rw [← h] at h₁ h₂
    simp only [Data.natDegreeNeEval, move, Matrix.mul_apply, Fin.sum_univ_two, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      at h₀ h₁ h₂ ⊢
    linear_combination (existsMvPolynomialIdeal aEqZero_2 y R).g v 0 0 * h₁ + (existsMvPolynomialIdeal aEqZero_2 y R).g v 0 1 * h₂ + c * h₀

variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

omit [Infinite K] in
theorem valuationBoundEqOnePoint (e : ℕ) (a : K) : (Frobenius.ofPerfectRing K p).up e (a : OnePoint K) = (a ^ p ^ e : K) :=
  congrArg _ (iterate_frobenius p e a)

theorem valuationBoundIdentity_21 (e : ℕ) {aEqZero_2 : Fin k ↪ OnePoint K} (h : ∀ v, nd v = (Frobenius.ofPerfectRing K p).up e (aEqZero_2 v))
    (hz : ∀ v, roundedTruncation R' (y' v) = (p : ℝ≥0) ^ e • roundedTruncation R (y v)) :
    dualNumber_5 aEqZero_2 y' R' s = (p : ℝ≥0) ^ e • dualNumber_5 nd y R ((Frobenius.ofPerfectRing K p).up e s) := by
  have ne : (0 : K) ^ p ^ e = 0 := zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  have hptImpl : homogeneousCoords ((Frobenius.ofPerfectRing K p).up e s) = ((homogeneousCoords s).1 ^ p ^ e, (homogeneousCoords s).2 ^ p ^ e) := by
    cases s with
    | infty => simp [homogeneousCoords, Frobenius.up, ne]
    | coe a => simp [valuationBoundEqOnePoint, homogeneousCoords]
  rw [dualNumber_5, dualNumber_5, hptImpl]
  refine valuationBound_3 p e (existsMvPolynomialIdeal nd y R) (existsMvPolynomialIdeal aEqZero_2 y' R') _ (valueNeZero_4 s) (fun v a => ?_) hz
  simp only [existsMvPolynomialIdeal, h]
  cases aEqZero_2 v with
  | infty => fin_cases a <;> simp [toZeroMatrix, Frobenius.up, ne]
  | coe b => fin_cases a <;> simp [valuationBoundEqOnePoint, toZeroMatrix, ← iterateFrobenius_def]

end ArithmeticProofFramework.ResidueGeometry.PerfectRingInfiniteTheory_2
