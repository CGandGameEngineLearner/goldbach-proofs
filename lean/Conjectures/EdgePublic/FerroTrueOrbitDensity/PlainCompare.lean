import Conjectures.EdgePublic.FerroTrueOrbitDensity.PlainCycle
import Conjectures.EdgePublic.FerroTrueOrbitDensity.SlotTrace

noncomputable section
namespace FTOD.Axis

open Finset Matrix
open scoped Matrix.Norms.L2Operator

variable {A : Type}

def straight (r : A → ℝ) (i : A) : FSM.Mat Bool :=
  diagonal (fun b : Bool => if b then r i else (r i)⁻¹)

lemma straight_trace (r : A → ℝ) (i : A) :
    trace (straight r i) = r i + (r i)⁻¹ := by
  rw [straight,trace_diagonal,Fintype.sum_bool]
  rfl

variable [DecidableEq A]

lemma straight_meld (r : A → ℝ) (i j : A) :
    straight (meldSlots i j r) = meldSlots i j (straight r) := by
  funext k
  by_cases hi : k = i
  · subst k
    rw [meld_left,straight,straight,straight,meld_left,diagonal_mul_diagonal]
    congr 1
    funext b
    cases b <;> simp
    exact mul_comm _ _
  by_cases hj : k = j
  · subst k
    simp [meldSlots,hi,straight]
  simp only [straight, meldSlots, hi, hj, ↓reduceIte]

/-- Pointwise bounds are preserved when a slot is absorbed by its predecessor. -/
lemma slot_meld_bound {r : A → ℝ} {M : A → FSM.Mat Bool}
    (hp : ∀ k, 0 < r k) (hd : ∀ k, (M k).det = 1) (hn : ∀ k, ‖M k‖ ≤ r k)
    (i j k : A) :
    0 < meldSlots i j r k ∧ (meldSlots i j M k).det = 1 ∧
      ‖meldSlots i j M k‖ ≤ meldSlots i j r k := by
  by_cases hi : k = i
  · subst k
    rw [meld_left, meld_left, det_mul, hd, hd, one_mul]
    exact ⟨mul_pos (hp j) (hp i), rfl, (norm_mul_le _ _).trans
      (mul_le_mul (hn j) (hn i) (norm_nonneg _) (hp j).le)⟩
  by_cases hj : k = j
  · rw [meldSlots, meldSlots, ite_eq_right hi, ite_eq_right hi, ite_eq_left hj, ite_eq_left hj]
    exact ⟨one_pos,det_one, norm_one.le⟩
  rw [meld_other hi hj, meld_other hi hj]
  exact ⟨hp k,hd k,hn k⟩

variable [Fintype A]

/-- Eliminate non-fixed slots until the contraction is a product of two by
two traces. Absolute values are needed even when only the final upper bound
is used, since a single cycle may have negative trace. -/
theorem contract_bound (σ : Equiv.Perm A) (M : A → FSM.Mat Bool) (r : A → ℝ)
    (hp : ∀ k, 0 < r k) (hd : ∀ k, (M k).det = 1) (hn : ∀ k, ‖M k‖ ≤ r k) :
    |contract σ M| ≤ contract σ (straight r) := by
  induction h : σ.support using Finset.strongInductionOn generalizing σ M r with
  | _ S ih =>
    by_cases hσ : σ = 1
    · rw [hσ,contract_id,contract_id, Finset.abs_prod]
      refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
      rw [straight_trace]
      exact slot_trace _ (hp i) (hd i) (hn i)
    obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr
      (mt Equiv.Perm.support_eq_empty_iff.mp hσ)
    have hij := Ne.symm (Equiv.Perm.mem_support.mp hi)
    have hs := skip_support σ rfl hij
    rw [h] at hs
    have hb := slot_meld_bound hp hd hn i (σ i)
    have hu := ih _ hs _ _ _ (fun k => (hb k).1) (fun k => (hb k).2.1)
      (fun k => (hb k).2.2) rfl
    rw [straight_meld, contract_meld σ rfl hij, contract_meld σ rfl hij,
      abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at hu
    exact le_of_mul_le_mul_left hu (by norm_num)

lemma contract_straight (σ : Equiv.Perm A) (a : A → ℝ) :
    contract σ (straight (fun i => Real.exp (a i / 2))) = fieldWeight 1 a σ := by
  unfold contract fieldWeight
  refine sum_congr rfl fun b _ => ?_
  have he (i : A) : straight (fun j => Real.exp (a j / 2)) i (b (σ i)) (b i) =
      if b (σ i) = b i then Real.exp (a i * spinValue (b i)) else 0 := by
    rw [straight, diagonal_apply]
    by_cases h : b (σ i) = b i
    · rw [ite_eq_left h,ite_eq_left h,h]
      cases b i <;> simp [spinValue,← Real.exp_neg,div_eq_mul_inv]
    rw [ite_eq_right h,ite_eq_right h]
  simp only [he,prod_ite_zero,mem_univ,forall_const,spinField,one_mul, Real.exp_sum,
    funext_iff, Function.comp_apply]

theorem trace_contract_le (σ : Equiv.Perm A) (a : A → ℝ)
    (P : SpinOp A) (M : A → FSM.Mat Bool)
    (hw : ∀ u v, P u v = ∏ i, M i (u i) (v i))
    (hd : ∀ i, (M i).det = 1)
    (hn : ∀ i, ‖M i‖ ≤ Real.exp (a i / 2)) :
    trace (P * FSM.T σ) ≤ fieldWeight 1 a σ := by
  have he : trace (P * FSM.T σ) = contract σ M := by
    rw [FSM.trace_MT,contract]
    exact sum_congr rfl fun b _ => hw _ _
  rw [he,← contract_straight]
  exact (le_abs_self _).trans (contract_bound _ _ _ (fun i => Real.exp_pos _) hd hn)

end FTOD.Axis
