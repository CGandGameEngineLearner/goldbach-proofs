import Conjectures.TriangleLogSaving.Dn06.Base

open Finset DN03
open scoped Classical
noncomputable section
namespace JDN

namespace Ledger

lemma colIndex {j l x : ℕ} (hj : j ∈ A) (hl : l ∈ A)
    (hx : x ∈ col j) (hy : x ∈ col l) : j = l := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨r,_,eq⟩ := mem_image.mp hy
  have h : l + k*r = j + k*i :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (Nat.add_left_cancel eq)
  have h' := congrArg (· % k) h
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hl).1),
      Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hj).1)] at h'
  exact h'.symm

private lemma oneSide {S T : Finset ℕ} (hs : S ⊆ A) (ht : T ⊆ A)
    (h : same S T) {j i d : ℕ} (hj : j ∈ S \ T) (hi : i < 3) (hd : d ∈ Icc 1 D)
    (he : d ∣ cell j i) : ∃ l ∈ T \ S, l ≠ j ∧ ∃ s < 3, d ∣ cell l s := by
  let F (H : Finset ℕ) := (rows H).filter (fun x => d ∣ x)
  obtain ⟨hsj,htj⟩ := mem_sdiff.mp hj
  have hx : cell j i ∈ col j := mem_image_of_mem _ (mem_range.mpr hi)
  have hn : cell j i ∈ F S \ F T := by
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_biUnion.mpr ⟨j,hsj,hx⟩,he⟩,?_⟩
    intro hh
    obtain ⟨l,hl,hy⟩ := mem_biUnion.mp (mem_filter.mp hh).1
    exact htj ((colIndex (hs hsj) (ht hl) hx hy).symm ▸ hl)
  have hcard : (F S \ F T).card = (F T \ F S).card :=
    card_sdiff_eq_card_sdiff_iff.mpr (h d hd)
  obtain ⟨x,hx'⟩ := card_pos.mp ((card_pos.mpr ⟨_,hn⟩).trans_eq hcard)
  obtain ⟨hy,hn'⟩ := mem_sdiff.mp hx'
  obtain ⟨hy,hdy⟩ := mem_filter.mp hy
  obtain ⟨l,hl,hy⟩ := mem_biUnion.mp hy
  have hl' : l ∉ S := fun hls => hn' (mem_filter.mpr ⟨mem_biUnion.mpr ⟨l,hls,hy⟩,hdy⟩)
  obtain ⟨s,hs',rfl⟩ := mem_image.mp hy
  exact ⟨l,mem_sdiff.mpr ⟨hl,hl'⟩,fun hlj => hl' (hlj.symm ▸ hsj),s,mem_range.mp hs',hdy⟩

end Ledger

lemma mate {S T : Finset ℕ} (hs : S ⊆ A) (ht : T ⊆ A) (h : same S T)
    {j i d : ℕ} (hj : j ∈ U S T) (hi : i < 3) (hd : d ∈ Icc 1 D) (he : d ∣ cell j i) :
    ∃ l ∈ U S T, l ≠ j ∧ ∃ s < 3, d ∣ cell l s := by
  rcases mem_union.mp hj with hj|hj
  · obtain ⟨l,hl,hh⟩ := Ledger.oneSide hs ht h hj hi hd he
    exact ⟨l,mem_union.mpr (.inr hl),hh⟩
  · obtain ⟨l,hl,hh⟩ := Ledger.oneSide ht hs (fun d hd => (h d hd).symm) hj hi hd he
    exact ⟨l,mem_union.mpr (.inl hl),hh⟩

end JDN
end
