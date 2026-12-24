import Conjectures.TriangleLogSaving.Kb02.Family
namespace Extra
open Finset
def stub (t : ℕ) : Finset ℕ := if t = 176 then ∅ else {t}
def fitsTail (i j k t : ℕ) := t = 176 ∨
  t ∈ fresh ∧ label k < label t ∧ touch i t ∧ touch j t ∧ touch k t

lemma Family.pad {A : Finset ℕ} (ha : Family A) :
    ∃ W, Family W ∧ ∃ i ∈ W, ∃ j ∈ W, ∃ k ∈ W, ∃ t,
       label i < label j ∧ label j < label k ∧ fitsTail i j k t ∧ A ⊆ {i,j,k} ∪ stub t := by
  obtain ⟨W,hs,h,hc⟩ := ha.fill
  rcases hc.eq_or_lt with sz|sz
  · obtain ⟨i,hi,j,hj,k,hk,ij,jk,eq⟩ := h.triangle sz.symm
    refine ⟨W,h,i,hi,j,hj,k,hk,176,ij,jk,.inl rfl,?_⟩
    simpa [stub,← eq] using hs
  obtain ⟨t,ht,nt⟩ : ∃ t ∈ W, 28 ≤ label t := by
    by_contra! hp
    exact (Nat.not_lt.mpr (h.bound hp)) sz
  have ft := (fresh_iff t).mp nt
  have sub := erase_subset t W
  have fam : Family (W.erase t) :=
    ⟨sub.trans h.rows, fun i hi j hj => h.hits _ (sub hi) _ (sub hj),
      fun _ hi _ hj => h.sep (sub hi) (sub hj)⟩
  have old (i) (hi : i ∈ W.erase t) : label i < 28 := by
    by_contra! ge
    exact (mem_erase.mp hi).1 (fresh_pair i ((fresh_iff i).mp ge) t ft
      (touched (h.rows (sub hi)) (h.rows ht) (h.hits _ (sub hi) _ ht)))
  have cc := fam.bound old
  have ce := card_erase_add_one ht
  obtain ⟨i,hi,j,hj,k,hk,ij,jk,eq⟩ := fam.triangle (by omega)
  refine ⟨W,h,i,sub hi,j,sub hj,k,sub hk,t,ij,jk,
    .inr ⟨ft,(old k hk).trans_le nt,h.hits _ (sub hi) _ ht,h.hits _ (sub hj) _ ht,
          h.hits _ (sub hk) _ ht⟩,?_⟩
  have ne : t ≠ 176 := (fresh_range _ ft).2.ne
  rw [← eq,stub,ite_eq_right ne]
  intro r hr
  by_cases e : r = t
  · exact mem_union_right _ (mem_singleton.mpr e)
  · exact mem_union_left _ (mem_erase.mpr ⟨e,hs hr⟩)
end Extra
