import Conjectures.TriangleLogSaving.Ks02.Tests
import Conjectures.TriangleLogSaving.Ks02.Edge
namespace KSD
open Finset KAO
def picked (T : Finset ℕ) := ∃ l : List ℕ, T=l.toFinset ∧ valid l = true
lemma sound (l : List ℕ) (h : valid l = true) : picked l.toFinset := ⟨l,rfl,h⟩
lemma groupExtend (k : ℕ) (l : List ℕ) (S U : Finset ℕ)
    (hsub : S ⊆ U) (hg : ∀ x ∈ S, ∀ y ∈ S, x < y → y ∈ nb x)
    (hc : testC k l U = true) : picked (l.toFinset ∪ S) := by
  induction k generalizing l S U with
  | zero =>
    rw [testC, Bool.and_eq_true] at hc
    have hu : U = ∅ := of_decide_eq_true hc.1
    have he : S = ∅ := eq_empty_of_forall_notMem fun x hx => notMem_empty x (hu ▸ hsub hx)
    rw [he, union_empty]
    exact sound l hc.2
  | succ k ih =>
    rw [testC, Bool.and_eq_true] at hc
    by_cases hn : S.Nonempty
    · let x := S.min' hn
      have hx : x ∈ S := min'_mem S hn
      have hnext : S.erase x ⊆ U ∩ nb x := by
        intro y hy
        obtain ⟨hne,hyt⟩ := mem_erase.mp hy
        have hlt : x < y := lt_of_le_of_ne (min'_le S y hyt) hne.symm
        exact mem_inter.mpr ⟨hsub hyt,hg x hx y hyt hlt⟩
      have hg' : ∀ a ∈ S.erase x, ∀ b ∈ S.erase x, a < b → b ∈ nb a :=
        fun a ha b hb => hg a (mem_erase.mp ha).2 b (mem_erase.mp hb).2
      have hh := ih (x::l) (S.erase x) (U ∩ nb x) hnext hg'
        ((of_decide_eq_true hc.2) x (hsub hx))
      rwa [List.toFinset_cons, insert_union, ← union_insert, insert_erase hx] at hh
    · rw [not_nonempty_iff_eq_empty.mp hn, union_empty]
      exact sound l hc.1

lemma groupRoot (T : Finset ℕ) (hi : T ⊆ U) (hne : T.Nonempty)
    (hg : ∀ i ∈ T, ∀ j ∈ T, i < j → j ∈ nb i)
    (hc : ∀ i ∈ U, root i = true) :
    picked T := by
  let i := T.min' hne
  have hit : i ∈ T := min'_mem T hne
  have hsub : T.erase i ⊆ nb i := by
    intro j hj
    obtain ⟨hji,hjt⟩ := mem_erase.mp hj
    exact hg i hit j hjt (lt_of_le_of_ne (min'_le T j hjt) hji.symm)
  have hg' : ∀ a ∈ T.erase i, ∀ b ∈ T.erase i, a < b → b ∈ nb a :=
    fun a ha b hb => hg a (mem_erase.mp ha).2 b (mem_erase.mp hb).2
  have step := groupExtend 3 [i] (T.erase i) (nb i) hsub hg' (hc i (hi hit))
  simpa only [List.toFinset_cons,List.toFinset_nil,insert_union,empty_union,insert_erase hit] using step


end KSD
