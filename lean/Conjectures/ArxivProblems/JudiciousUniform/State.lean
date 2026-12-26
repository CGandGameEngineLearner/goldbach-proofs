import Conjectures.ArxivProblems.JudiciousUniform.Start

/-!
A set L of accepted vertices is kept below the prescribed threshold G.
A vertex once refused remains ineligible as L grows.
-/

noncomputable section
namespace UniformPartition
open Finset
open scoped Classical

variable {V : Type} [DecidableEq V] {G : Finset V → Prop} {B U L : Finset V}

def takeStep (G : Finset V → Prop) (L : Finset V) (x : V) :=
  if G (insert x L) then L else insert x L

lemma keep (G : Finset V → Prop) (L : Finset V) (x : V) : L ⊆ takeStep G L x := by
  unfold takeStep
  split
  · exact Subset.rfl
  exact subset_insert _ _

structure Ready (G : Finset V → Prop) (U L : Finset V) : Prop where
  low : ¬ G L
  unseen : Disjoint U L
  refused : ∀ x, x ∉ U → x ∉ L → G (insert x L)

lemma Ready.step (h : Ready G U L) (up : Up G) (x : V) :
    Ready G (U.erase x) (takeStep G L x) := by
  constructor
  · unfold takeStep
    split
    · exact h.low
    assumption
  · have d := h.unseen.mono_left (erase_subset x U)
    unfold takeStep
    split
    · exact d
    exact disjoint_insert_right.mpr ⟨notMem_erase _ _,d⟩
  intro y ny nL
  by_cases e : y=x
  · subst y
    by_cases a : G (insert x L)
    · simp [takeStep,a]
    exact False.elim (nL (by simp [takeStep,a]))
  have yn : y ∉ U := fun hy => ny (mem_erase.mpr ⟨e,hy⟩)
  exact up (insert_subset_insert _ (keep G L x))
    (h.refused y yn (fun hy => nL (keep G L x hy)))

variable [Fintype V]

def request (G : Finset V → Prop) (B U : Finset V) (i : V) (T : Finset V) :=
  G (insert i (T ∪ (univ \ (B ∪ U))))

lemma request_up (up : Up G) (B U : Finset V) (i : V) : Up (request G B U i) :=
  fun _ _ sub => up (insert_subset_insert i (union_subset_union sub Subset.rfl))

lemma asked (up : Up G) (h : Ready G U L) (d : Disjoint B L) (i : V)
    (g : G (insert i L)) : request G B U i ∅ := by
  apply up _ g
  apply insert_subset_insert
  intro y hy
  exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _,fun hu => (mem_union.mp hu).elim
    (fun hb => disjoint_left.mp d hb hy) (fun hu => disjoint_left.mp h.unseen hu hy)⟩)

lemma earlier (up : Up G) (h : Ready G U L) (d : Disjoint B L) (i : V)
    (hi : i ∈ B) (n : i ∉ U) : request G B U i ∅ :=
  asked up h d i (h.refused i n (disjoint_left.mp d hi))

end UniformPartition

