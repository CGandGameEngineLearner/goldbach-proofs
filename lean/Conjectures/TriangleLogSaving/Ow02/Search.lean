import Conjectures.TriangleLogSaving.Ow02.Marks
import Conjectures.TriangleLogSaving.Ow02.Bumps

namespace OW02
open PairErasure Finset OV01 OV03

def near (C E : Finset ℕ) : List ℕ :=
  (List.range 181).filter fun i => joins C i && joins E i

def search (C E : Finset ℕ) : Bool :=
  cross C E && (near C E).any fun i =>
    (near C E).any fun j => decide (i < j) && edge i j

def searchPair (C E : Finset ℕ) : Bool :=
  cross C E && OV03.pairs.any fun p => hit C p && hit E p

theorem found {C E : Finset ℕ} (h : Quartet C E) : search C E = true := by
  obtain ⟨i,hi,j,hj,lt,e⟩ := h
  simp only [clique,hit,Bool.and_eq_true] at e
  obtain ⟨⟨⟨cr,ci,cj⟩,ei,ej⟩,ed⟩ := e
  have mi : i ∈ near C E := List.mem_filter.mpr
    ⟨List.mem_range.mpr (mem_range.mp hi),Bool.and_eq_true_iff.mpr ⟨ci,ei⟩⟩
  have mj : j ∈ near C E := List.mem_filter.mpr
    ⟨List.mem_range.mpr (mem_range.mp hj),Bool.and_eq_true_iff.mpr ⟨cj,ej⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨cr,List.any_eq_true.mpr ⟨i,mi,List.any_eq_true.mpr
    ⟨j,mj,Bool.and_eq_true_iff.mpr ⟨decide_eq_true lt,ed⟩⟩⟩⟩

theorem found_pair {C E : Finset ℕ} (h : Clash C E) : searchPair C E = true := by
  obtain ⟨p,hp,hc⟩ := h
  simp only [clique,Bool.and_eq_true] at hc
  exact Bool.and_eq_true_iff.mpr ⟨hc.1.1.1,List.any_eq_true.mpr
    ⟨p,hp,Bool.and_eq_true_iff.mpr ⟨hc.1.1.2,hc.1.2⟩⟩⟩

/- For the upper bounds it suffices to recognize every possible
   failure. The converse uses just one explicit witness for each set bit. -/
def passed (b c : ℕ) : Prop :=
  let i := (witness b c).1
  let j := (witness b c).2
  (search (w b) (w c) = true → quadBit b c = true) ∧
  (searchPair (w b) (w c) = true → pairBit b c = true) ∧
  (quadBit b c = true → i ∈ I ∧ j ∈ I ∧ i < j ∧ ready (w b) (w c) i j = true) ∧
  (pairBit b c = true → quadBit b c = true ∧ i ∈ fam ∧ j ∈ fam ∧ edge i j = true)

instance (b c : ℕ) : Decidable (passed b c) := by unfold passed; dsimp only; infer_instance

end OW02
