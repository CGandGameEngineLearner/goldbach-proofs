import Conjectures.ArxivProblems.JudiciousUniform.Last

/-!
A Lubell-type bound for any collection of families with no disjoint choice.
-/

noncomputable section
namespace UniformPartition
open Finset
open scoped Classical

variable {V : Type} [DecidableEq V]

def Pick (F : V → Finset V → Prop) (B S : Finset V) : Prop :=
  ∃ X : V → Finset V, (∀ i ∈ B, X i ⊆ S ∧ F i (X i)) ∧
    ∀ i ∈ B, ∀ j ∈ B, i ≠ j → Disjoint (X i) (X j)

def assign (F : V → Finset V → Prop) (k x i : V) :=
  if i = k then give (F i) x else F i

variable {F : V → Finset V → Prop} {B S : Finset V} {k x : V}

lemma promote (hx : x ∈ S) (h : Pick (assign F k x) B (S.erase x)) : Pick F B S := by
  obtain ⟨X,mem,d⟩ := h
  have nx (i) (hi : i ∈ B) : x ∉ X i :=
    fun h => (mem_erase.mp ((mem i hi).1 h)).1 rfl
  refine ⟨fun i => if i=k then insert x (X i) else X i,?_,?_⟩
  · intro i hi
    have l := (mem i hi).1.trans (erase_subset _ _)
    have g := (mem i hi).2
    dsimp only
    by_cases e : i=k
    · rw [ite_eq_left e]; refine ⟨insert_subset hx l,?_⟩
      simpa only [assign,ite_eq_left e,give] using g
    rw [ite_eq_right e]; exact ⟨l,by simpa only [assign,ite_eq_right e] using g⟩
  intro i hi j hj ne
  have dis := d i hi j hj ne
  dsimp only
  split_ifs with e f f
  · exact False.elim (ne (e.trans f.symm))
  · exact disjoint_insert_left.mpr ⟨nx _ hj,dis⟩
  · exact disjoint_insert_right.mpr ⟨nx _ hi,dis⟩
  exact dis

lemma assign_sum (F : V → Finset V → Prop) (S : Finset V) (k i : V) :
    ((S.card+1:ℝ) * wait (F i) S) =
    loss (if i=k then F i ∅ else F i S) +
      ∑ x ∈ S, wait (assign F k x i) (S.erase x) := by
  by_cases e : i=k
  · simp only [assign,ite_eq_left e,first]
  simp only [assign,ite_eq_right e,last]

theorem no_pick (h : ¬ Pick F B S) : 1 ≤ ∑ i ∈ B, wait (F i) S := by
  induction S using Finset.strongInductionOn generalizing F with
  | _ S ih =>
    obtain ⟨k,hk,fail⟩ : ∃ k ∈ B, ¬ F k ∅ := by
      by_contra! all
      exact h ⟨fun _ => ∅,fun i hi => ⟨empty_subset _,all i hi⟩,by simp⟩
    have one : 1 ≤ ∑ i ∈ B, loss (if i=k then F i ∅ else F i S) := by
      refine le_trans (b:=loss (if k=k then F k ∅ else F k S)) (by simp [loss,fail]) ?_
      refine single_le_sum (f:=fun i => loss (if i=k then F i ∅ else F i S)) ?_ hk
      intro i _
      unfold loss; split_ifs <;> norm_num
    have step (x) (hx : x ∈ S) :=
      ih (S.erase x) (erase_ssubset hx) (F:=assign F k x) (fun g => h (promote hx g))
    have next := sum_le_sum (s:=S) step
    rw [sum_const,nsmul_eq_mul,mul_one] at next
    rw [← mul_le_mul_iff_right₀ (show (0:ℝ) < S.card+1 by positivity),mul_one,mul_sum]
    simp_rw [assign_sum F S k]
    rw [sum_add_distrib,sum_comm (s:=B) (t:=S),add_comm (S.card:ℝ)]
    exact add_le_add one next

end UniformPartition

