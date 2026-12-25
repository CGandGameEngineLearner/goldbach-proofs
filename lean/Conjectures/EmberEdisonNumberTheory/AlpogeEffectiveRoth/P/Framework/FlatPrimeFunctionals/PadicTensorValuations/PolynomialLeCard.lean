module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.PadicTensorValuations.NodeDiteEqRight
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.PadicTensorValuations.OrdPsum
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.PadicTensorValuations.SumEquivGt
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.PadicTensorValuations.Pattern

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
variable {V : Type} {EvalElimCondition Wo ordInProof_9 ordInProof_10 : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (EvalElimCondition v)]
  [∀ v, Fintype (Wo v)] [∀ v, Fintype (ordInProof_9 v)] [∀ v, Fintype (ordInProof_10 v)]

theorem OrdUpdateCondition.ordInProof_3 {S : (∀ v, EvalElimCondition v × Wo v) → ℚ} {T : (∀ v, ordInProof_9 v × ordInProof_10 v) → ℚ} {ord : V → ℕ} {h h' : ℝ}
    (hS : OrdUpdateCondition S ord h) (hT : OrdUpdateCondition T ord h') : OrdUpdateCondition (ordInProof_3 S T) ord (h + h') :=
  ProdSumUnusedSectionVarsTheory.ordInProof_7 hS hT

theorem OrdUpdateCondition.ordInProof {T : (∀ v, EvalElimCondition v × Wo v) → ℚ} {ord : V → ℕ} {h : ℝ} (hT : OrdUpdateCondition T ord h) (n : ℕ) :
    OrdUpdateCondition (ordInProof n T) ord (n * h) :=
  ProdSumUnusedSectionVarsTheory.ordInProof_5 hT n

theorem ordInProof_2 {T : (∀ v, EvalElimCondition v × Wo v) → ℚ} {ord : V → ℕ} (hordImpl : Function.Injective ord) (t : V)
    (ht : ∀ v ≠ t, ord t < ord v) [Subsingleton (EvalElimCondition t)] (hW : ∀ v ≠ t, Subsingleton (Wo v)) {h : ℝ}
    (hh : ∀ a, open Classical in ∑ x with x t = a, |(T x : ℝ)| ≤ Real.exp h) : OrdUpdateCondition T ord h :=
  ProdSumUnusedSectionVarsTheory.ordInProof_2 hordImpl t ht hW hh

variable {T : (∀ v, EvalElimCondition v × Wo v) → ℚ} {m R ν : ℕ}
  {u : (V → Fin m) → (Fin ν → (∀ v, EvalElimCondition v) × Fin R) → Fin ν → ∀ v, Wo v}
  {θ : (V → Fin m) → (Fin ν → (∀ v, EvalElimCondition v) × Fin R) → ℚ}

theorem integralInProof_10 (hT : Integral T) (hθ : ∀ b z, θ b z = 0 ∨ θ b z = 1) :
    Integral (((famInProof_12 T m R).finrankEqSubmodule ν).fderivEqMul u θ) := fun x => by
  rw [ProdSumUnusedSectionVarsTheory.sumCongrProdCommEq]
  simpa using ProdSumUnusedSectionVarsTheory.sumIdentity_71 (N := 1) (e := fun _ => 0) (fun q a v i => ((a i).1 v, u q a i v)) hθ
    (fun _ w => by simpa using hT.finrankEqSubmodule ν w) x

theorem expBound_62 {ord : V → ℕ} {h : ℝ} (hT : OrdUpdateCondition T ord h) (hR : 0 < R)
    (hθ : ∀ b z, θ b z = 0 ∨ θ b z = 1) (x) : |((((famInProof_12 T m R).finrankEqSubmodule ν).fderivEqMul u θ x : ℚ) : ℝ)| ≤
      Real.exp (ν * (m + 1) ^ Fintype.card V * (h + Real.log R)) := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  rw [ProdSumUnusedSectionVarsTheory.ordSumCongrEq]
  refine (ProdSumUnusedSectionVarsTheory.expCard (hT.ordInProof ν) (by positivity) _ hθ (fun _ => ProdSumUnusedSectionVarsTheory.sumEquivGt) _).trans ?_
  have nodes : ((R : ℝ) ^ ν) ^ m ^ Fintype.card V ≤ (R ^ ν) ^ (m + 1) ^ Fintype.card V :=
    pow_le_pow_right₀ (one_le_pow₀ hR') (Nat.pow_le_pow_left m.le_succ _)
  refine (mul_le_mul_of_nonneg_left nodes (by positivity)).trans_eq ?_
  rw [← mul_pow, Real.exp_nat_mul, ← mul_pow, ← pow_mul, ← Real.exp_log (zero_lt_one.trans_le hR'), ← Real.exp_add,
    ← Real.exp_nat_mul, Real.log_exp]
  push_cast
  rfl

set_option linter.unusedVariables false in
theorem polynomialLeCard_2 (F : Flat) (y : V → EuclideanPlane) (hT : Integral T) (h0 : T ≠ 0) {Y : (∀ v, EvalElimCondition v × Wo v) → ℚ}
    (hY : Integral Y) {N : ℕ} (hN : ∀ x, ∃ n : ℤ, T x - Y x = N * n) {η κ : ℝ} (hη : 0 ≤ η) (hκ : κ ∈ Set.Icc 0 1)
    (hF : Y ≠ 0 → F.val (labelledTensor Y y) ≤ F.val (labelledTensor T y) - η) (m R : ℕ) :
    ∃ H : ℝ, ∀ (ν : ℕ) u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) →
      ∃ a : (∀ s : LeadInlCarrier V m, Fin ν → EvalElimCondition s.1.2 × Wo s.1.2) → ℚ, Integral a ∧ (∀ x, |(a x : ℝ)| ≤ Real.exp (H * ν)) ∧
        (∀ x, ∃ n : ℤ, ((famInProof_12 T m R).finrankEqSubmodule ν).fderivEqMul u θ x - a x =
          N ^ ⌊(1 - κ) * (ν * (m + 1) ^ Fintype.card V)⌋₊ * n) ∧
        (a ≠ 0 → F.val (labelledTensor a fun s => nodeInProof_2 y s.1) ≤
          ν * (m + 1) ^ Fintype.card V * (F.val (labelledTensor T y) + Flat.Vleft y * Real.log 4 - κ * η) +
            (Flat.Vleft fun s : LeadInlCarrier V m => nodeInProof_2 y s.1) * ((m + 1) ^ Fintype.card V * Real.log (ν + 1))) := by
  set E := T - Y with hE
  have zeroRe : T = Y + E := (add_sub_cancel Y T).symm
  have hIsIntegralEqBy_13 : Integral E := fun x => let ⟨n, hn⟩ := hN x; ⟨N * n, by simpa [hE] using hn⟩
  let M : ℝ := ∑ x, (|(Y x : ℝ)| + |(E x : ℝ)|)
  have hM (x) : |(Y x : ℝ)| + |(E x : ℝ)| ≤ M :=
    single_le_sum (f := fun x => |(Y x : ℝ)| + |(E x : ℝ)|) (fun _ _ => by positivity) (mem_univ x)
  let C : ℝ := Fintype.card ((∀ v, EvalElimCondition v) × Fin R)
  let D : ℝ := C ^ m ^ Fintype.card V * (2 * M) ^ (m + 1) ^ Fintype.card V
  refine ⟨Real.log (D + 1), fun ν u θ hθ => ⟨ProdSumUnusedSectionVarsTheory.evalEqMul_2 Y E (fun q a v i => ((a i).1 v, u q a i v)) θ
    (κ * (ν * (m + 1) ^ Fintype.card V)), ProdSumUnusedSectionVarsTheory.integralInProof_12 _ hθ hY hIsIntegralEqBy_13 _, fun x => ?_, fun x => ?_, fun ha => ?_⟩⟩
  · refine (ProdSumUnusedSectionVarsTheory.cardBound_96 _ hθ hM (by positivity) _ x).trans ?_
    rw [mul_comm _ (ν : ℝ), Real.exp_nat_mul, Real.exp_log (by positivity), Fintype.card_fun, Fintype.card_fin,
      Nat.cast_pow, ← pow_mul, mul_comm ν, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) ν
  · rw [ProdSumUnusedSectionVarsTheory.sumCongrProdCommEq, show tensorPower ν T = tensorPower ν (Y + E) from congrArg _ zeroRe]
    refine ProdSumUnusedSectionVarsTheory.existsSumApplySumSubDistrib _ hθ hY hN ?_ x
    have := Nat.floor_le (a := (1 - κ) * (ν * (m + 1) ^ Fintype.card V))
      (mul_nonneg (sub_nonneg.2 hκ.2) (by positivity))
    linarith
  · have hg : 0 ≤ F.g y * Real.log 2 := mul_nonneg (F.valueNonneg_17 y) (Real.log_nonneg one_le_two)
    refine (ProdSumUnusedSectionVarsTheory.polynomialLeCard_3 _ F y (β := F.val (labelledTensor T y) + F.g y * Real.log 2) hη (fun h => by linarith [hF h])
      (ProdSumUnusedSectionVarsTheory.polynomialBound_15 F.toTensorValuation y fun h => by linarith [hF h]) ha).trans_eq ?_
    rw [ProdSumUnusedSectionVarsTheory.flatIdentity_15, ProdSumUnusedSectionVarsTheory.flatIdentity_15, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring

end ArithmeticProofFramework.FlatRealization
