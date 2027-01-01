import Conjectures.EdgePublic.FerroDisjointBlockDeficit.LowerSingle

noncomputable section
namespace FTOD.EndWindow.Last
open Finset Equiv Matrix NormedSpace
open scoped Classical Matrix.Norms.L2Operator

variable {l : ℕ} {B G : Finset (X l)} {q N : ℕ} {C : ℝ}
variable (P : Expansion B G q C N)

theorem entry_plain (β t : ℝ) (k : ℕ) :
    entryWeight l β t 0 k =
      Clock.test (exp ((β/2-t) • Patch.ham 1 univ)) 1 := by
  funext x
  have he : exp ((β/2-t) • Patch.ham 1 univ) = Clock.free l (β/2-t) := by
    rw [Patch.ham, one_smul]
    rfl
  rw [Clock.test, he, Clock.free_eq, Clock.slice, Finset.sum_mul, mul_one, trace_sum]
  refine sum_congr rfl fun y _ => ?_
  have hw := weight_trace 0 (y*x)
  rw [zero_smul, exp_zero, one_mul] at hw
  simp only [marked, neg_zero, zero_mul, Real.exp_zero, mul_one, hw,
    Clock.onEvent, ite_true, Matrix.smul_mul, trace_smul, smul_eq_mul, FSM.T_mul]

theorem entry_test (t : ℝ) (R : Finset (Patch.Bonds l)) (A M : SpinOp (X l)) :
    moment P t R ∅ (Clock.test A M) =
      trace (A * exp (t • Patch.ham 1 R) * M) := by
  have he : Patch.ham 1 R = ∑ e : ↥R, FSM.T (tau l e.val) := by
    rw [Patch.ham, one_smul]
    exact Finset.sum_subtype R (fun _ => Iff.rfl) Patch.edge
  rw [moment_empty, FSM.tot_eq, he, trace_mul_comm, ← Matrix.mul_assoc, FSM.trace_exp
    (fun e : ↥R => tau l e.val)]
  exact sum_congr rfl fun x _ => by
    rw [Clock.test, trace_mul_comm (A * FSM.T x) M, Matrix.mul_assoc]

theorem insert_test (A M : SpinOp (X l)) (j : ↥G) :
    insertOne P j (Clock.test A M) = Clock.test A (D B q j.val * M) := by
  funext x
  rw [Clock.test, P.expand j, Finset.sum_mul, Finset.mul_sum, trace_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [Clock.test, Matrix.smul_mul, Matrix.mul_smul, trace_smul,
    smul_eq_mul, ← FSM.T_mul, Matrix.mul_assoc]

theorem touch_cons (j : ↥G) (I : Finset ↥G) :
    Patch.touch ((insert j I).biUnion (fun k => Axis.slide B k.val)) =
      Patch.touch (Axis.slide B j.val) ∪
        Patch.touch (I.biUnion (fun k => Axis.slide B k.val)) := by
  rw [biUnion_insert]
  ext e
  simp only [Patch.touch_iff, mem_union]
  tauto

theorem moment_trace {t : ℝ} (ht : 0 < t) (R : Finset (Patch.Bonds l))
    (J : List ↥G) (hn : J.Nodup) (hi : ∀ i ∈ J, P.inside i ⊆ R) (A M : SpinOp (X l)) :
    moment P t R J.toFinset (Clock.test A M) =
      trace (A * exp (t • Patch.ham 1
        (R \ Patch.touch (J.toFinset.biUnion fun j => Axis.slide B j.val))) *
        ((J.reverse.map (fun j => D B q j.val)).prod * M)) := by
  induction J generalizing R M with
  | nil =>
    have hm : Patch.touch (∅ : Finset (X l)) = ∅ := by
      ext e
      simp only [Patch.touch_iff, notMem_empty, or_self]
    simpa only [List.toFinset_nil, biUnion_empty, hm, sdiff_empty, List.reverse_nil,
      List.map_nil, List.prod_nil, one_mul] using entry_test P t R A M
  | cons j js ih =>
    have hn' := List.nodup_cons.mp hn
    have hne : j ∉ js.toFinset := by simpa using hn'.1
    have hs (i : ↥G) (he : i ∈ js) : P.inside i ⊆ R \ Patch.touch (Axis.slide B j.val) := by
      have hd : i ≠ j := by rintro rfl; exact hn'.1 he
      exact fun _ h => mem_sdiff.mpr ⟨hi i (List.mem_cons_of_mem _ he) h,
        disjoint_left.mp (P.sep i j hd) h⟩
    have hu : (R \ Patch.touch (Axis.slide B j.val)) \
          Patch.touch (js.toFinset.biUnion (fun k => Axis.slide B k.val)) =
        R \ Patch.touch ((insert j js.toFinset).biUnion (fun k => Axis.slide B k.val)) := by
      rw [touch_cons]
      ext e
      simp only [mem_sdiff, mem_union]
      tauto
    rw [List.toFinset_cons, moment_step P ht R hne (hi j List.mem_cons_self),
      insert_test, ih _ hn'.2 hs, hu, List.reverse_cons, List.map_append, List.prod_append]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      Matrix.mul_assoc]

end FTOD.EndWindow.Last
