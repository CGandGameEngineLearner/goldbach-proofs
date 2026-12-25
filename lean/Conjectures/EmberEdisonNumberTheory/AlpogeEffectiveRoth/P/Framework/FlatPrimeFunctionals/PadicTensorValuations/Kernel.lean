module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.PadicTensorValuations.DetEqUniv
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LabelledTensors.ProdCoeSortLoc

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.ProdSumUnusedSectionVarsTheory
set_option linter.unusedSectionVars false
variable {V A : Type} {Ξ : V → Type} [Fintype V] [DecidableEq V] [Fintype A] [∀ v, Fintype (Ξ v)] {m : ℕ}
  (r : (V → Fin m) → A → ∀ v, Ξ v) (θ : (V → Fin m) → A → ℚ) (y : V → EuclideanPlane)

private theorem sumIdentity_204 (q : V → Fin m) (v : V) :
    nodeInProof_2 y (castSuccSucc q v, v) = ∑ u, (((q u : ℕ) : ℝ) + 1) • y u := by
  have h (u : V) : (((q u : ℕ) : ℝ) + 1) • y u = ((castSuccSucc q v u : ℕ) : ℝ) • y u + if u = v then y u else 0 := by
    unfold castSuccSucc
    split_ifs <;> simp [add_smul]
  simp [nodeInProof_2, h, sum_add_distrib]

private def kernelInProof (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ) (w : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) : ℚ :=
  ∏ t, G t fun v => w (t, v)

private theorem polynomialBound_51 (F : Flat) (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ) (hG : ∀ t, G t ≠ 0) :
    F.val (labelledTensor (kernelInProof G) (nodeInProof_2 y)) ≤ ∑ t, F.val (labelledTensor (G t) y) := by
  let B (t : V → Fin (m + 1)) (w : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) : ℚ := G t fun v => w (t, v)
  have hB (t) : B t ≠ 0 := by
    obtain ⟨w, hw⟩ := Function.ne_iff.1 (hG t)
    exact Function.ne_iff.2 ⟨fun s => w s.2, hw⟩
  refine (F.finrankBound (T := integralInProof B) (IsRationalTensorRestriction.sub' (fun _ a _ => a) fun _ => rfl) _).trans ?_
  rw [F.integralInProof B hB]
  refine sum_le_sum fun t _ => ?_
  refine le_trans (F.valueNonnegNeIffLe (fun v => (t, v)) (B t) (G t) (fun _ _ => 1) (fun _ a => a) (by simp [B]) _) ?_
  rw [← F.evalIdentity_10 (labelledTensor (G t) y) (∑ u, ((t u : ℕ) : ℝ) • y u)]
  exact (congrArg (fun p => F.val (labelledTensor (G t) p)) (funext fun v => add_comm ..)).le

open Classical in
private def kernel (x : ∀ s : LeadInlCarrier V m, Ξ s.1.2) (w : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) : ℚ :=
  (∏ s : LeadInlCarrier V m, if w s.1 = x s then 1 else 0) *
    ∏ q, ∑ a, θ q a * if ∀ v, w (castSuccSucc q v, v) = r q a v then 1 else 0

private theorem locGtKernel : TensorFamilyValuation.Loc (fun s : LeadInlCarrier V m => nodeInProof_2 y s.1) (nodeInProof_2 y) (kernel r θ) := by
  classical
  unfold kernel
  refine TensorFamilyValuation.Loc.mul (TensorFamilyValuation.Loc.inlMemInr _ fun s _ => TensorFamilyValuation.ProdCoeSortCondition.detLog (p := nodeInProof_2 y s.1) fun x x' w w' hx hw => ?_)
    (TensorFamilyValuation.Loc.inlMemInr _ fun q _ => TensorFamilyValuation.ProdCoeSortCondition.detLog (p := ∑ u, (((q u : ℕ) : ℝ) + 1) • y u) fun x x' w w' _ hw => ?_)
  · rw [hx s rfl, hw s.1 rfl]
  · refine sum_congr rfl fun a _ => congrArg _ (if_congr (forall_congr' fun v => ?_) rfl rfl)
    rw [hw (castSuccSucc q v, v) (sumIdentity_204 y q v)]

private theorem iffKernel (z : (V → Fin m) → A) (x : ∀ s : LeadInlCarrier V m, Ξ s.1.2)
    (w : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) : (w = fun s : _ × V => diteEqRight r z x s.1 s.2) ↔
      (∀ s : LeadInlCarrier V m, w s.1 = x s) ∧ ∀ q v, w (castSuccSucc q v, v) = r q (z q) v := by
  constructor
  · rintro rfl
    exact ⟨diteEqRightEq r z x, diteEqLeftEq r z x⟩
  · rintro ⟨h1, h2⟩
    funext ⟨t, v⟩
    by_cases ht : ∃ q : V → Fin m, castSuccSucc q v = t
    · obtain ⟨q, rfl⟩ := ht
      rw [h2, diteEqLeftEq]
    · exact (h1 ⟨(t, v), ht⟩).trans (diteEqRightEq r z x ⟨(t, v), ht⟩).symm

private theorem detIdentityIdentity_15 (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ) :
    detEqUniv r θ G = TensorFamilyValuation.detIdentity_4 (kernel r θ) (kernelInProof G) := by
  classical
  have hK (x w) : kernel r θ x w =
      ∑ z : (V → Fin m) → A, (∏ q, θ q (z q)) * if w = fun s : _ × V => diteEqRight r z x s.1 s.2 then 1 else 0 := by
    rw [kernel, Fintype.prod_sum, mul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [prod_mul_distrib, mul_left_comm]
    simp only [iffKernel, prod_ite_zero, prod_const_one, mem_univ, forall_const, ite_zero_mul_ite_zero, mul_one]
  funext x
  simp only [TensorFamilyValuation.detIdentity_4, hK, sum_mul]
  rw [sum_comm]
  simp [detEqUniv, kernelInProof]

theorem polynomialBound_6 (F : Flat) {G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ} (h : detEqUniv r θ G ≠ 0) :
    F.val (labelledTensor (detEqUniv r θ G) fun s => nodeInProof_2 y s.1) ≤ ∑ t, F.val (labelledTensor (G t) y) := by
  refine le_trans ?_ (polynomialBound_51 y F G (valueNeZero_70 r θ h))
  rw [detIdentityIdentity_15]
  exact TensorFamilyValuation.polynomialBound_3 F.toTensorValuation (locGtKernel r θ y) _

end ArithmeticProofFramework.FlatRealization.ProdSumUnusedSectionVarsTheory
