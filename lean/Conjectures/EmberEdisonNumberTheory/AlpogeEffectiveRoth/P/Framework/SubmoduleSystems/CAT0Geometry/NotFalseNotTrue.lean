module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.CAT0Geometry.PriorityNormedAddCommGroup

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework
namespace IsCompleteCAT0
variable {X : Type*} [MetricSpace X]

def distInProof_8 {q : ℕ} (x : (Fin q → Bool) → X) : ℝ := ∑ s, dist (x s) (x fun i => !s i) ^ 2

def distUpdate {q : ℕ} (x : (Fin q → Bool) → X) : ℝ :=
  ∑ s, ∑ i, dist (x s) (x (Function.update s i (!s i))) ^ 2

def consInProof_10 {q : ℕ} (x : (Fin (q + 1) → Bool) → X) (b : Bool) (s : Fin q → Bool) : X := x (Fin.cons b s)

variable {q : ℕ}

theorem consInProof_11 (f : (Fin (q + 1) → Bool) → ℝ) :
    ∑ s, f s = ∑ s : Fin q → Bool, (f (Fin.cons true s) + f (Fin.cons false s)) := by
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_add_distrib]
  rfl

theorem sumIdentity_383 (f : (Fin q → Bool) → ℝ) : ∑ s : Fin q → Bool, f (fun i => !s i) = ∑ s, f s :=
  (Equiv.piCongrRight fun _ : Fin q => Equiv.boolNot).sum_comp f

theorem consIdentity_2 (b : Bool) (s : Fin q → Bool) :
    (fun i => !(Fin.cons b s : Fin (q + 1) → Bool) i) = Fin.cons (!b) fun i => !s i := by
  funext i
  refine Fin.cases rfl (fun _ => rfl) i

theorem distGt_6 (x : (Fin (q + 1) → Bool) → X) : distInProof_8 x = ∑ s : Fin q → Bool,
    (dist (consInProof_10 x true s) (consInProof_10 x false fun i => !s i) ^ 2 +
      dist (consInProof_10 x false s) (consInProof_10 x true fun i => !s i) ^ 2) := by
  simp only [distInProof_8, consInProof_11, consIdentity_2, consInProof_10, Bool.not_true, Bool.not_false]

theorem distUpdateIdentity (x : (Fin (q + 1) → Bool) → X) : distUpdate x = distUpdate (consInProof_10 x true) +
    distUpdate (consInProof_10 x false) + 2 * ∑ s, dist (consInProof_10 x true s) (consInProof_10 x false s) ^ 2 := by
  simp only [distUpdate, consInProof_11, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.update_cons_zero,
    ← Fin.cons_update, consInProof_10, Bool.not_true, Bool.not_false, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [dist_comm (x (Fin.cons false s)) (x (Fin.cons true s)), Finset.sum_add_distrib]
  ring

variable [IsCompleteCAT0 X]

theorem distBound_228 (x : (Fin (q + 1) → Bool) → X) : distInProof_8 x ≤ distInProof_8 (consInProof_10 x true) +
    distInProof_8 (consInProof_10 x false) + 2 * ∑ s, dist (consInProof_10 x true s) (consInProof_10 x false s) ^ 2 := by
  have flip := sumIdentity_383 fun s => dist (consInProof_10 x true s) (consInProof_10 x false s) ^ 2
  rw [distGt_6, two_mul]
  nth_rewrite 1 [← flip]
  simp only [distInProof_8, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  have four := distBound_43 (consInProof_10 x true s) (consInProof_10 x false s) (consInProof_10 x false fun i => !s i)
    (consInProof_10 x true fun i => !s i)
  rw [dist_comm (consInProof_10 x false fun i => !s i), dist_comm (consInProof_10 x true fun i => !s i) (consInProof_10 x true s)]
    at four
  linarith

theorem distLeDistUpdate (x : (Fin q → Bool) → X) : distInProof_8 x ≤ distUpdate x := by
  induction q with
  | zero =>
    have statement_eq_proof_type (s : Fin 0 → Bool) : (fun i => !s i) = s := Subsingleton.elim _ _
    simp [distInProof_8, distUpdate, statement_eq_proof_type]
  | succ q ih =>
    have step := distBound_228 x
    rw [distUpdateIdentity]
    linarith [ih (consInProof_10 x true), ih (consInProof_10 x false)]

end IsCompleteCAT0
end ArithmeticProofFramework
