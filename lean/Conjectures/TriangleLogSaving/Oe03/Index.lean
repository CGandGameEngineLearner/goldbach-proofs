import Conjectures.TriangleLogSaving.Oe02.BridgeMap
import Conjectures.TriangleLogSaving.Oe03.Base

namespace O3
open OE Finset JG13KPrime
def natural (i : ℕ) := (Q0.sort (· ≤ ·)).getD i 0
def changes (f : ℕ → ℕ) := D.filter fun i => f i ≠ natural i

lemma nat_eq {i : ℕ} (hi : i ∈ D) : natural i = qAt i := by
  have hp := strictAsc_pairwise _ h_qAsc
  have hd : qList.Nodup := hp.imp ne_of_lt
  have hs : Q0.sort (· ≤ ·) = qList := by
    rw [← qList_toFinset_eq_Q0]
    exact (List.toFinset_sort _ hd).mpr (hp.imp le_of_lt)
  have hi' : i < nPts := mem_range.mp hi
  have hh : i < qList.length := by rw [eq_of_beq h_qLen]; exact hi'
  rw [natural, hs, qAt_eq_getElem i hi']
  simp [List.getD_eq_getElem?_getD,hh]

lemma movement (f : ℕ → ℕ) (i : ℕ) :
    (D.filter fun j => (relabel f (T i) ^^^ T i).testBit j) ⊆ changes f := by
  intro j hj
  obtain ⟨hj,hx⟩ := mem_filter.mp hj
  refine mem_filter.mpr ⟨hj,fun he => ?_⟩
  rw [Nat.testBit_xor,relabel_inside _ _ hj,he,nat_eq hj,endpoint_idx hj] at hx
  simp at hx

end O3
