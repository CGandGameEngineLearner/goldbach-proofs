module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.MvPolynomialLog
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LogBound

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits.BoundedDegreeCondition
open RadialMetricAction

variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {y z : A.M.F}

theorem supportMonomialLeDist (xEqZero : A.IsFiniteStepGenerated y) {r : ℝ} (hy : y.LowStepFtopData r) (t : ℝ≥0) :
    ∃ y', A.IsFiniteStepGenerated y' ∧ BinaryForms.IsIntegerStepWithin y' (⌈(t : ℝ) * r⌉₊ + 1) ∧ d.D y' ≤ t * d.D y ∧ dist y' (t • y) ≤ 2 := by
  obtain ⟨θ, hθ, hD⟩ := d.mulIdentity_24 (xEqZero.smul t) one_pos
  refine ⟨((t • y).discretize 1 θ one_pos).shift (-θ), ((xEqZero.smul t).inlBound θ one_pos).natAbsInProof _,
    TransIsBigOCeilLtAddOneTheory.inlBoundOnePos (hy.smul t) hθ, ?_, ?_⟩
  · rw [TransIsBigOCeilLtAddOneTheory.natAbsIdentity_5, ← d.natAbsEqMul_2 t 0 y, L2Filtration.natAbsEqX]
    exact hD
  · have shift := L2Filtration.distIdentity_14 (TransIsBigOCeilLtAddOneTheory.matrixIdentity_7 A) ((t • y).discretize 1 θ one_pos) (-θ)
    have round := L2Filtration.distLeMul (θ := θ) one_pos (t • y)
    rw [TransIsBigOCeilLtAddOneTheory.matrixIdentity_7, Real.sqrt_one, dist_comm] at round
    rw [abs_neg, abs_of_nonneg hθ.1] at shift
    linarith [dist_triangle (((t • y).discretize 1 θ one_pos).shift (-θ)) ((t • y).discretize 1 θ one_pos) (t • y), hθ.2]

theorem scalarColumnImageLePow {C : ℝ} (hA : d.NumberFieldAlgebraMapCondition C) {r : ℕ} (hr : 1 ≤ r) (xEqZero : A.IsFiniteStepGenerated y) (subringInProof_8 : A.IsFiniteStepGenerated z)
    (hy : BinaryForms.IsIntegerStepWithin y r) (hz : BinaryForms.IsIntegerStepWithin z r) (T : Finset Nat.Primes) :
    d.D (y ⊞₂ z) + ∑ P ∈ T, A.scalarColumnImage P y z * Real.log P ≤ d.D y + d.D z + 2 * C * (r : ℝ) ^ 2 := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have my := supportMonomialIff.2 hy
  have idealMvPolynomial := supportMonomialIff.2 hz
  have box := hA.box y z 1 r one_pos hr' xEqZero subringInProof_8 my idealMvPolynomial
  have part := (d.summableGtLog_2 one_pos xEqZero subringInProof_8 my idealMvPolynomial).sum_le_tsum T fun ℓ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (ArithmeticGaussianGeometry.scalarColumnImageNonneg ℓ y z)
  have log : Real.log (2 * r) ≤ 2 * r := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have powLeAdd := mul_le_mul_of_nonneg_left log (mul_nonneg hA.nonneg (by linarith : (0 : ℝ) ≤ r))
  simp only [ArakelovDegree.primesLog, div_one] at box
  simp only [mul_comm (A.scalarColumnImage _ y z)]
  linarith

variable {ι : Type} (y : ι → A.M.F)

structure BoxCondition (C : ℝ) (ρ : ℕ) (s : Finset ι) (Y : A.M.F) (err : Nat.Primes → ℝ) : Prop where
  fin : A.IsFiniteStepGenerated Y
  mean : Y.firstMoment = ∑ l ∈ s, (y l).firstMoment
  valueNonneg_13 : ∀ P, 0 ≤ err P
  height : ∀ T : Finset Nat.Primes,
    d.D Y + ∑ P ∈ T, err P * Real.log P ≤ ∑ l ∈ s, d.D (y l) + s.card * (2 * C * (ρ : ℝ) ^ 2)
  red : ∀ (P : Nat.Primes) {W : Type} [AddCommMonoid W] (f : W → (A.res P).M.F) (a : ι → W), f 0 = 0 →
    (∀ u v, f (u + v) = f u ⊞₂ f v) →
    dist (A.reduceFiltration P Y) (f (∑ l ∈ s, a l)) ≤ ∑ l ∈ s, dist (A.reduceFiltration P (y l)) (f (a l)) + s.card * √(8 * ρ * err P)

theorem existsErrSupportMonomial {C : ℝ} (hA : d.NumberFieldAlgebraMapCondition C) {r ρ : ℕ} (hρ : 1 ≤ ρ) (fin : ∀ l, A.IsFiniteStepGenerated (y l))
    (lab : ∀ l, BinaryForms.IsIntegerStepWithin (y l) r) (s : Finset ι) (hs : s.card * r ≤ ρ) :
    ∃ Y err, BinaryForms.IsIntegerStepWithin Y (s.card * r) ∧ BoxCondition d y C ρ s Y err := by
  induction s using Finset.cons_induction with
  | empty =>
    refine ⟨0, 0, BinaryForms.IsIntegerStepWithin.aevalIff.lamInProof_2 (Nat.zero_le _), .aevalIff, by simp [L2Filtration.valueEqZero_6], fun _ => le_rfl,
      fun T => by simp [d.depEqOne], fun P W _ f a f₀ _ => ?_⟩
    have : A.reduceFiltration P 0 = 0 := by simpa using ArithmeticGaussianGeometry.resIdentity P 0 (0 : A.M.F)
    simp [this, f₀]
  | cons l s hl ih =>
    rw [Finset.card_cons, add_one_mul] at hs
    obtain ⟨Y, err, coreInProof_14, h⟩ := ih (by omega)
    have hSupportMonomialEqLab : BinaryForms.IsIntegerStepWithin (y l) ρ := (lab l).lamInProof_2 (by omega)
    have hSupportMonomialEqLam : BinaryForms.IsIntegerStepWithin Y ρ := coreInProof_14.lamInProof_2 (by omega)
    have col := fun P => ArithmeticGaussianGeometry.scalarColumnImageNonneg P (y l) Y
    refine ⟨y l ⊞₂ Y, fun P => A.scalarColumnImage P (y l) Y + err P, ((lab l).castAddBox coreInProof_14).lamInProof_2 ?_, (fin l).box h.fin, ?_,
      fun P => add_nonneg (col P) (h.valueNonneg_13 P), fun T => ?_, fun P W _ f a f₀ add => ?_⟩
    · rw [Finset.card_cons, add_one_mul, add_comm]
    · rw [L2Filtration.addIdentity, h.mean, Finset.sum_cons]
    · have step := scalarColumnImageLePow d hA hρ (fin l) h.fin hSupportMonomialEqLab hSupportMonomialEqLam T
      simp only [add_mul, Finset.sum_add_distrib, Finset.sum_cons, Finset.card_cons, Nat.cast_add, Nat.cast_one]
      linarith [h.height T]
    · have step := (d.distLeScalarColumnImage one_pos (fin l) h.fin (supportMonomialIff.2 hSupportMonomialEqLab) (supportMonomialIff.2 hSupportMonomialEqLam) P).1
      have mono : ∀ {e : ℝ}, e ≤ A.scalarColumnImage P (y l) Y + err P → √(8 * ρ * e) ≤ √(8 * ρ * (A.scalarColumnImage P (y l) Y + err P)) :=
        fun he => Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left he (by positivity))
      have new := (Real.le_sqrt_of_sq_le step).trans (mono (le_add_of_nonneg_right (h.valueNonneg_13 P)))
      have toLexIdentity := mul_le_mul_of_nonneg_left (mono (le_add_of_nonneg_left (col P))) (Nat.cast_nonneg (α := ℝ) s.card)
      have both := distBound (A.reduceFiltration P (y l)) (A.reduceFiltration P Y) (f (a l)) (f (∑ l ∈ s, a l))
      have triImpl := dist_triangle (A.reduceFiltration P (y l ⊞₂ Y)) (A.reduceFiltration P (y l) ⊞₂ A.reduceFiltration P Y) (f (a l) ⊞₂ f (∑ l ∈ s, a l))
      simp only [Finset.sum_cons, Finset.card_cons, Nat.cast_add, Nat.cast_one, add]
      linarith [h.red P f a f₀ add]

end ArithmeticProofFramework.Ultralimits.BoundedDegreeCondition
