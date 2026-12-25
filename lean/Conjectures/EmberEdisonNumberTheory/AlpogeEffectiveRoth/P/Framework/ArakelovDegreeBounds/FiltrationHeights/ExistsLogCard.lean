module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.LogDegCondition
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.ComapSubmodule
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.MatrixMatrix
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubBound

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace ResTrivTheory
open ArithmeticGaussianGeometry BinaryForms

theorem logBound_25 {n H m : ℕ} (hn : n ≤ 4 * m ^ 2) (hm : 1 ≤ m) (hH : 1 ≤ H) :
    lamBinEntropy n ≤ 12 * m ^ 2 * Real.log (2 * H * m) := by
  have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  have hHImpl : (1 : ℝ) ≤ H := Nat.one_le_cast.2 hH
  have factorialBound : (2 * m : ℝ) ≤ 2 * H * m := by nlinarith
  have log : Real.log (2 * (4 * m ^ 2 : ℕ)) ≤ 3 * Real.log (2 * H * m) := by
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num, ← Real.log_pow]
    refine Real.log_le_log (by positivity) (le_trans ?_ (pow_le_pow_left₀ (by positivity) factorialBound 3))
    rw [mul_pow]
    push_cast
    linarith [pow_le_pow_right₀ hm' (show 2 ≤ 3 by norm_num)]
  refine (monotoneInProof_4 hn).trans ((mul_le_mul_of_nonneg_left log (Nat.cast_nonneg _)).trans_eq ?_)
  push_cast
  ring

theorem valueNonneg_2 (p : ℤ × ℤ) : 0 ≤ ht p := Real.log_natCast_nonneg _

theorem clogLeExp {j R H : ℕ} (hj : j < 2 * R) (hH : 1 ≤ H) (p : ℤ × ℤ) :
    logInProof ((j + 1) * (j + 1 + 2 * R - (j + 1) + 1)) (j + 1 + 2 * R) 1 +
        logInProof (j + 1 + (j + 1 + 2 * R)) (j + 1 + 2 * R) ((2 * H) ^ (2 * R)) +
        logInProof (j + 1 + (j + 1 + 2 * R)) (j + 1) 1 + logInProof (j + 1) 1 ((max p.1.natAbs p.2.natAbs : ℕ) ^ j) ≤
      104 * (R + 1) ^ 2 * Real.log (2 * H * (R + 1)) + 2 * (R + 1) * ht p := by
  have hHImpl : (1 : ℝ) ≤ H := Nat.one_le_cast.2 hH
  have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hj' : (j : ℝ) + 1 ≤ 2 * R := by exact_mod_cast hj
  have powLeAdd : ∀ n ≤ 4 * (R + 1) ^ 2, lamBinEntropy n ≤ 12 * (R + 1) ^ 2 * Real.log (2 * H * (R + 1)) := fun n hn => by
    exact_mod_cast logBound_25 hn (Nat.le_add_left 1 R) hH
  have sq : ∀ n : ℕ, n ≤ 10 * R → n ≤ 4 * (R + 1) ^ 2 := fun n hn => by nlinarith
  have m₁ := powLeAdd ((j + 1) * (j + 1 + 2 * R - (j + 1) + 1) + (j + 1 + 2 * R)) (by
    rw [Nat.add_sub_cancel_left]
    nlinarith)
  have m₂ := powLeAdd _ (sq (j + 1 + (j + 1 + 2 * R) + (j + 1 + 2 * R)) (by omega))
  have m₃ := powLeAdd _ (sq (j + 1 + (j + 1 + 2 * R) + (j + 1)) (by omega))
  have m₄ := powLeAdd _ (sq (j + 1 + 1) (by omega))
  have dEqMul : (j + 1 + 2 * R) * (2 * R) * Real.log (2 * H) ≤ 8 * (R + 1) ^ 2 * Real.log (2 * H * (R + 1)) :=
    mul_le_mul (by nlinarith) (Real.log_le_log (by positivity) (by nlinarith)) (Real.log_nonneg (by linarith))
      (by positivity)
  have ev : j * ht p ≤ 2 * (R + 1) * ht p := mul_le_mul_of_nonneg_right (by linarith) (valueNonneg_2 p)
  simp only [logInProof, Real.log_one, Real.log_pow, ← ht.eq_1]
  push_cast
  linarith

variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {k : ℕ} (E : SupportMonomialDataMatrixDegData A k)

abbrev KillingFormToSubmoduleCondition (P : Nat.Primes) : Type := {E' : Data (A.res P).M k // E.ResCondition P E'}

def algebraMapIdentity (C : ℝ) : ℝ := ∑ v, d.D (E.z v) + C * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR)

theorem mulGt_36 {C : ℝ} (hC : d.LogDegCondition C) {e : ℕ} (he : e ≤ 2 * E.sumR + 1) (hR : 1 ≤ E.sumR) :
    ∃ ε, SubResPrimesWordData d (E.sections e) (fun P (E' : KillingFormToSubmoduleCondition E P) => E'.1.sections e) ε (2 * algebraMapIdentity d E C) := by
  obtain ⟨deg, δ, nonneg, sum, isOpenMemTarget⟩ := hC E e he hR
  rw [Finset.sum_neg_distrib] at deg
  refine ⟨δ, finInProof E.toData E.fin e, nonneg, fun s => ?_, fun P E' => ?_⟩
  · rw [algebraMapIdentity]
    linarith [sum s]
  · rw [RealValuedLattice.supCommInfCommEq, FiniteMassSubmoduleSystem.subIdentity_3 (resBound E P E'.1 E'.2 e), A.rank_red]
    linarith [isOpenMemTarget P E'.1 E'.2, nonneg P]

theorem zModNeZero_3 (K : Type) [Field K] {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2) : ((p.1 : K), (p.2 : K)) ≠ 0 :=
  fun h => (hp.map (Int.castRingHom K)).ne_zero_or_ne_zero.elim (· (congrArg Prod.fst h)) (· (congrArg Prod.snd h))

theorem dataEq {P : Nat.Primes} (E' : KillingFormToSubmoduleCondition E P) : E'.1.sumR = E.sumR := by rw [Data.sumR, E'.2.2.2, Data.sumR]

def existsLogCard (C : ℝ) (p : ℤ × ℤ) : ℝ := (2 * E.sumR + 1) * (2 * algebraMapIdentity d E C) +
  (104 * (E.sumR + 1) ^ 2 * Real.log (2 * E.H * (E.sumR + 1)) + 2 * (E.sumR + 1) * ht p)

theorem stepGt_13 {C : ℝ} (hC : d.LogDegCondition C) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2) {j : ℕ} (hj : j < 2 * E.sumR) :
    ∃ ε, SubResPrimesWordData d ((E.saturatedFiltration.fiber (atTopElim p)).step (E.sumR - j))
      (fun P (E' : KillingFormToSubmoduleCondition E P) => (E'.1.saturatedFiltration.fiber (p.1, p.2)).step (E.sumR - j)) ε (existsLogCard d E C p) := by
  have hR : 1 ≤ E.sumR := by omega
  have hH := RedDisjointEmptyLeftTheory.oneBound_4 E hR
  have size : (1 : ℝ) ≤ (2 * E.H) ^ (2 * E.sumR) := one_le_pow₀ (by linarith [(Nat.one_le_cast (α := ℝ)).2 hH])
  have height : (1 : ℝ) ≤ (max p.1.natAbs p.2.natAbs : ℕ) ^ j := one_le_pow₀ (Nat.one_le_cast.2 (by
    rcases hp.ne_zero_or_ne_zero with h | h
    exacts [le_max_of_le_left (Int.natAbs_pos.2 h), le_max_of_le_right (Int.natAbs_pos.2 h)]))
  obtain ⟨_, start⟩ := mulGt_36 d E hC (e := j + 1) (by omega) hR
  obtain ⟨_, middle⟩ := ((start.existsMatrixDiagonal _).evalDistinct _ le_rfl (matrixInProof_300 (j + 1) (j + 1 + 2 * E.sumR))).comapSubmodule _ size
    (matrixMatrixMatrix E (j + 1) _)
  have placeForm := middle.evalDistinct _ height (maxNatAbsInProof p j)
  rw [atTopElim, stepEqSubmoduleSystem_2 E.toData E.cast (zModNeZero_3 ℚ hp) hj]
  refine ⟨_, (placeForm.congr fun P E' => ?_).mono ?_⟩
  · have step := stepEqSubmoduleSystem_2 E'.1 E'.2.1 (zModNeZero_3 _ hp) (j := j) (by rwa [dataEq])
    rwa [E'.2.2.2, dataEq] at step
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  have count : ((j + 1 + 2 * E.sumR - (j + 1) + 1 : ℕ) : ℝ) = 2 * E.sumR + 1 := by
    rw [Nat.add_sub_cancel_left]
    push_cast
    rfl
  rw [existsLogCard, count]
  linarith [clogLeExp hj hH p]

end ResTrivTheory
end ArithmeticProofFramework
