module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.ResidualByPow
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.SpaceNeZero
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.Telescope
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.PolynomialBound3
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.PolynomialDistinct
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.LogHeightLeLog

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.IsPretransitiveSegmentTheory
variable {V X I G : Type} [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I] [Nonempty I]
  [Group G] [MulAction G I] [MulAction.IsPretransitive G I]
variable (F : Flat) {T : (V → X) → ℚ} {u : V} {c : X → I} {y : V → EuclideanPlane} {a p b : EuclideanPlane}

theorem logLePolynomial_3 (hG : MatrixAlgCondition G T u c) (h0 : T ≠ 0) (ha : a ∈ segment ℝ (y u) p) (hp : p ∈ segment ℝ (y u) b)
    (mid : p = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) {R : ℕ} (hR : Fintype.card I < 2 ^ R) :
    (F.g (elimInProof_20 p y) - F.g (elimInProof_20 a y)) * Real.log (Fintype.card I) -
        (F.g (elimInProof_20 p y) * Real.log 2 + 2 * F.g (elimInProof_20 p y) * Real.log R) ≤
      F.val (labelledTensor (sMul T u c) (elimInProof_20 b y)) - F.val (labelledTensor (sMul T u c) (elimInProof_20 p y)) := by
  obtain ⟨m, w, A, hm, hm', hA, hinj⟩ := jIdentity_4 G I
  have hN : 0 < Fintype.card I := Fintype.card_pos
  have m0 : 0 < m := by omega
  have : Nonempty (Fin m) := ⟨⟨0, m0⟩⟩
  have start := (polynomialBound_7 F.toTensorValuation w T u c y a p).trans (add_le_add_left (logHeightLeLog T u c F ha) _)
  have stop := (polynomialBound_19 F.toTensorValuation w T u c y b p hG).trans
    (add_le_add_left ((starIdentityIdentity T u c F.toTensorValuation y b p).trans (logHeightLeLog T u c F hp)) _)
  have middle := elimLePolynomial F.toTensorValuation w u c y p A hinj fun j => polynomialDistinct_4 F.toTensorValuation u c hG h0 (hA j) hR (elimInProof_20 p y)
  have conv := (convexOnGtPolynomial F (residualByPow w T u c) (elimInProof_20 p y)).2 (Set.mem_univ a) (Set.mem_univ b)
    one_half_pos.le one_half_pos.le (add_halves 1)
  simp only [← mid, smul_eq_mul] at conv
  rw [Fintype.card_fin] at start stop middle
  have m0' : (0 : ℝ) < m := by exact_mod_cast m0
  have up : Real.log m ≤ Real.log (Fintype.card I) := Real.log_le_log m0' (by exact_mod_cast hm')
  have down : Real.log (Fintype.card I) ≤ Real.log 2 + Real.log m := by
    rw [← Real.log_mul two_ne_zero m0'.ne']
    exact Real.log_le_log (by exact_mod_cast hN) (by exact_mod_cast hm)
  have h₁ := mul_le_mul_of_nonneg_left up (F.valueNonneg_17 (elimInProof_20 a y))
  have h₂ := mul_le_mul_of_nonneg_left down (F.valueNonneg_17 (elimInProof_20 p y))
  simp only [elimInProof_27] at start stop middle
  linarith

omit [Fintype I] [DecidableEq I] [Nonempty I] in
theorem mulActionIsPretransitive (k : ℕ) : MulAction.IsPretransitive (Fin k → G) (Fin k → I) := ⟨fun i z => by
  choose g hg using fun n => MulAction.exists_smul_eq G (i n) (z n)
  exact ⟨g, funext hg⟩⟩

omit [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I] [Nonempty I]
  [MulAction.IsPretransitive G I] in
theorem MatrixAlgCondition.finrankEqSubmodule (hG : MatrixAlgCondition G T u c) (k : ℕ) : MatrixAlgCondition (Fin k → G) (tensorPower k T) u fun (x : Fin k → X) n => c (x n) := by
  choose r hT hc using hG
  refine fun g => ⟨fun v x n => r (g n) v (x n), fun x => ?_, fun x => funext fun n => hc ..⟩
  exact prod_congr rfl fun n _ => hT (g n) fun v => x v n

omit [Nonempty I] in
theorem polynomialIdentity_60 (T : (V → X) → ℚ) (u : V) (c : X → I) (y' : Option V → EuclideanPlane) (k : ℕ) :
    F.val (labelledTensor (sMul (tensorPower k T) u fun (x : Fin k → X) n => c (x n)) y') =
      k * F.val (labelledTensor (sMul T u c) y') := by
  rw [← F.pow]
  refine F.congr (ProtectedCondition.of_isomorphic (fun _ => (Equiv.arrowProdEquivProdArrow ..).symm) fun z => ?_) y'
  simp [sMul, ArithmeticProofFramework.tensorPower, prod_ite_zero, funext_iff]

theorem polynomialIdentity_2 (hG : MatrixAlgCondition G T u c) (h0 : T ≠ 0) (ha : a ∈ segment ℝ (y u) p) (hp : p ∈ segment ℝ (y u) b)
    (mid : p = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) :
    (F.g (elimInProof_20 p y) - F.g (elimInProof_20 a y)) * Real.log (Fintype.card I) ≤
      F.val (labelledTensor (sMul T u c) (elimInProof_20 b y)) - F.val (labelledTensor (sMul T u c) (elimInProof_20 p y)) := by
  have hN : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  rw [← sub_nonpos]
  refine aNonpos_3 (C := F.g (elimInProof_20 p y) * Real.log 2 + 2 * F.g (elimInProof_20 p y) * Real.log (Fintype.card I))
    (D := 2 * F.g (elimInProof_20 p y)) fun k hk => ?_
  have hR : Fintype.card (Fin k → I) < 2 ^ (Fintype.card I * k) := by
    rw [Fintype.card_fun, Fintype.card_fin, pow_mul]
    exact Nat.pow_lt_pow_left Nat.lt_two_pow_self (by omega)
  have := mulActionIsPretransitive (G := G) (I := I) k
  have h := logLePolynomial_3 F (hG.finrankEqSubmodule k) (valueNeZero_8 h0 k) ha hp mid hR
  have hk' : (k : ℝ) ≠ 0 := by positivity
  rw [polynomialIdentity_60, polynomialIdentity_60, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow,
    Nat.cast_mul, Real.log_mul hN.ne' hk'] at h
  linarith

end ArithmeticProofFramework.FlatRealization.IsPretransitiveSegmentTheory
