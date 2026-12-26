import Conjectures.ArxivProblems.JudiciousUniform.Edge

/-!
One step in the greedy process. Every unsatisfied condition supplies one
marked vertex whose processing makes the cost of its edge vanish.
-/

noncomputable section
namespace UniformPartition
open Finset
open scoped Classical

variable {V : Type} [DecidableEq V] [Fintype V] {G : Finset V → Prop} {B U L : Finset V}

def after (G : Finset V → Prop) (B U L : Finset V) (x : V) :=
  cost G B (U.erase x) (takeStep G L x)

lemma inside_one (up : Up G) (h : Ready G U L) (d : Disjoint B L) (p : NoBlocks G B)
    {x : V} (hx : x ∈ B) :
    after G B U L x ≤ value G B U - value G B U * loss (request G B U x ∅) := by
  by_cases g : request G B U x ∅
  · rw [show loss (request G B U x ∅) = 0 by simp [loss,g],mul_zero,sub_zero]
    exact (cost_le p _ _).trans_eq (same G U hx)
  have ok : ¬ G (insert x L) := fun a => g (asked up h d x a)
  have nd : ¬Disjoint B (takeStep G L x) :=
    fun hd => disjoint_left.mp hd hx (by simp [takeStep,ok])
  rw [after,already nd,show loss (request G B U x ∅) = 1 by simp [loss,g],mul_one,sub_self]

lemma inside (up : Up G) (h : Ready G U L) (d : Disjoint B L) (p : NoBlocks G B) :
    ∑ x ∈ U ∩ B, after G B U L x ≤
      ((U ∩ B).card:ℝ) * value G B U -
      value G B U * ∑ i ∈ B, loss (request G B U i ∅) := by
  have e : ∑ i ∈ U ∩ B, loss (request G B U i ∅) =
      ∑ i ∈ B, loss (request G B U i ∅) := by
    apply sum_subset inter_subset_right
    intro i hi n
    have ni : i ∉ U := fun hu => n (mem_inter.mpr ⟨hu,hi⟩)
    simp [loss,earlier up h d i hi ni]
  have z := sum_le_sum (s:=U ∩ B) fun x hx =>
    inside_one up h d p (mem_inter.mp hx).2
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,←mul_sum,e] at z
  exact z

lemma beyond (up : Up G) (p : NoBlocks G B) (U L : Finset V) :
    ∑ x ∈ U \ B, after G B U L x ≤
      value G B U * ((U \ B).card + ∑ i ∈ B, loss (request G B U i ∅)) := by
  refine le_trans ?_ (outside (U \ B) (weights p) (fun i _ => request_up up B U i))
  exact sum_le_sum fun x hx => (cost_le p _ _).trans_eq (fresh G hx)

lemma cost_sum (up : Up G) (h : Ready G U L) (p : NoBlocks G B) :
    ∑ x ∈ U, after G B U L x ≤ (U.card:ℝ) * cost G B U L := by
  by_cases d : Disjoint B L
  · rw [cost,ite_eq_left d,←sum_inter_add_sum_sdiff U B]
    refine (add_le_add (inside up h d p) (beyond up p U L)).trans_eq ?_
    have z : ((U \ B).card:ℝ) + (U ∩ B).card = U.card := by
      exact_mod_cast card_sdiff_add_card_inter U B
    linear_combination (value G B U)*z
  have c (x : V) : after G B U L x = 0 :=
    already (fun e => d (e.mono_right (keep G L x))) G (U.erase x)
  simp [c,already d]

end UniformPartition

