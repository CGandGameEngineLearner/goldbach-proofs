module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LabelledTensors.RecGt
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LabelSpaceGeometry.EvalLePow
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LabelledTensors.SubUnivNonempty
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LabelledTensors.IteEqRightSumUnivThree

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

namespace TensorValuation
variable {P : Type} (F : TensorValuation P)

theorem differentialEqAevalAeval {M : Type} [Fintype M] [DecidableEq M] (T : M → (∀ v, X v) → ℚ) (y : V → P) (S : Finset V)
    (hS : S.Nonempty) {s : ℝ} (h : ∀ m, T m ≠ 0 ∧ s ≤ F.val (labelledTensor (T m) y)) (m₀ : M) :
    s + (F.g fun v : S => y v) * Real.log (Fintype.card M) ≤
      F.val (labelledTensor (fun z : ∀ v, X v × M => ∑ m, if (∀ u ∈ S, (z u).2 = m) ∧ (∀ u ∉ S, (z u).2 = m₀)
        then T m fun v => (z v).1 else 0) y) := by
  have : Nonempty M := ⟨m₀⟩
  refine (L2Point.logLePolynomial_2 F T y hS h).trans
    (F.finrankBound (IsRationalTensorRestriction.sub' (fun v a => (a.1, if v ∈ S then a.2 else m₀)) fun z => ?_) y)
  refine sum_congr rfl fun m _ => if_congr ?_ rfl rfl
  exact ⟨fun hz => ⟨fun u hu => (ite_eq_left hu).trans (hz u hu), fun u hu => ite_eq_right hu⟩,
    fun hz u hu => (ite_eq_left hu).symm.trans (hz.1 u hu)⟩

private theorem insertBound (y : V → P) {S A : Finset V} (hS : S.Nonempty) (hSA : S ⊆ A) (q : V) :
    L2Point.subInProof_111 F y (insert q A) - L2Point.subInProof_111 F y A ≤ L2Point.subInProof_111 F y (insert q S) - L2Point.subInProof_111 F y S := by
  have hc : ∀ z : V → Bool, equalityTensor A z ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, z u = z v :=
    fun z hz u hu v hvImpl => by_contra fun h => hz (ite_eq_right fun h' => h (h' u (hSA hu) v (hSA hvImpl)))
  have h1 := F.polynomialBound (equalityTensor (A := Bool) A) y S hS (fun _ a => a) hc q
  have h2 := le_trans (F.finrankBound (S := equalityTensor (A := Bool) (insert q A)) (IsRationalTensorRestriction.sub' (fun _ a => (a, a)) fun z => by
    simp only [equalityTensor, ← ite_and]
    congr 1
    refine propext ⟨fun hz => ⟨fun u hu => hz u (mem_insert_of_mem (hSA hu)) q (mem_insert_self ..),
      fun u hu v hvImpl => hz u (mem_insert_of_mem hu) v (mem_insert_of_mem hvImpl)⟩, fun hz => ?_⟩
    obtain ⟨o, ho⟩ := hS
    have hq : ∀ u ∈ insert q A, z u = z q :=
      (forall_mem_insert ..).2 ⟨rfl, fun u hu => (hz.2 u hu o (hSA ho)).trans (hz.1 o ho)⟩
    exact fun u hu v hvImpl => (hq u hu).trans (hq v hvImpl).symm) y) h1
  rw [F.logCard_2, F.logCard_2] at h2
  have differentiableOnEqExp : 0 < Real.log (Fintype.card Bool) := Real.log_pos (by simp)
  refine le_of_mul_le_mul_right ?_ differentiableOnEqExp
  unfold L2Point.subInProof_111
  linarith

theorem addBound_141 (y : V → P) (S T : Finset V) (h : (S ∩ T).Nonempty) :
    (F.g fun v : (S ∪ T : Finset V) => y v) + (F.g fun v : (S ∩ T : Finset V) => y v) ≤
      (F.g fun v : S => y v) + F.g fun v : T => y v := by
  have key : ∀ B : Finset V, L2Point.subInProof_111 F y (B ∪ S) - L2Point.subInProof_111 F y S ≤
      L2Point.subInProof_111 F y (B ∪ S ∩ T) - L2Point.subInProof_111 F y (S ∩ T) := fun B => by
    induction B using Finset.induction_on with
    | empty => simp
    | insert q B _ ih =>
      have := F.insertBound y (h.mono (subset_union_right (s₁ := B)))
        (union_subset_union_right (inter_subset_left (s₂ := T))) q
      rw [insert_union, insert_union]
      linarith
  have hT := key T
  rw [union_comm T S, union_eq_left.2 (inter_subset_right (s₁ := S))] at hT
  unfold L2Point.subInProof_111 at hT
  linarith

theorem mulLeAdd_17 (a b c : P) : 2 * F.g ![a, b, c] ≤ F.d a b + F.d b c + F.d c a := by
  have hper : 0 ≤ F.d a b + F.d b c + F.d c a :=
    add_nonneg (add_nonneg (F.valueNonneg_14 ..) (F.valueNonneg_14 ..)) (F.valueNonneg_14 ..)
  refine L2Point.aLeB_19 (c := F.d a b + F.d b c + F.d c a) fun t => ?_
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℝ) + 1 = 2 ^ t :=
    ⟨2 ^ t - 1, by exact_mod_cast Nat.sub_add_cancel Nat.one_le_two_pow⟩
  have h : F.g ![a, b, c] * (2 * Real.log (k + 1)) ≤ (F.d a b + F.d b c + F.d c a) * Real.log (2 * k + 1) :=
    L2Point.logBound_155 F ![a, b, c] k
  have differentiableOnEqExp : Real.log (2 * k + 1) ≤ (t + 1) * Real.log 2 := by
    have := Real.log_le_log (by positivity) (show (2 * k + 1 : ℝ) ≤ 2 ^ (t + 1) by rw [pow_succ, ← hk]; linarith)
    rwa [Real.log_pow, Nat.cast_succ] at this
  have h' := h.trans (mul_le_mul_of_nonneg_left differentiableOnEqExp hper)
  rw [hk, Real.log_pow] at h'
  refine le_of_mul_le_mul_right ?_ (Real.log_pos one_lt_two)
  linarith

end TensorValuation

end ArithmeticProofFramework
