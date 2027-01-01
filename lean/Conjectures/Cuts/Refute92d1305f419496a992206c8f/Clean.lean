import Conjectures.Cuts.Refute92d1305f419496a992206c8f.Support
import Conjectures.Cuts.Refute92d1305f419496a992206c8f.Dust

open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace AsymG

private lemma deviation {n : ℕ} {C : Finset ℕ} (h : ready n C) :
    (C \ B n).card + (B n \ C).card ≤ 4*((A n ∩ C) \ B n).card := by
  have hi : (A n ∩ C) ∩ B n ⊆ A n ∩ B n := by
    intro x hx
    obtain ⟨hx',hb⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨(mem_inter.mp hx').1,hb⟩
  have hh := card_le_card hi
  have he := h.2.2
  have hd := card_sdiff_add_card_inter (A n ∩ C) (B n)
  omega

private lemma deleted {n D : ℕ} (g : Room n) (C : Finset ℕ) :
    (move n D \ keep n D C).card ≤
    ((move n D).filter (bad n)).card + ((move n D).filter fun p => (p+D).Prime).card +
      ((B n \ C).card + (C \ B n).card) := by
  let X := (move n D).filter (bad n)
  let Y := (move n D).filter fun p => (p+D).Prime
  let U := (B n \ C).image fun x => n-x
  let V := (C \ B n).image fun x => n-x-D
  have hs : move n D \ keep n D C ⊆ (X ∪ Y) ∪ (U ∪ V) := by
    intro p hp
    obtain ⟨hm,hk⟩ := mem_sdiff.mp hp
    by_cases hb : bad n p
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hm,hb⟩))
    by_cases hq : (p+D).Prime
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hm,hq⟩))
    have hn := g.n0
    have hm' := hm
    simp only [move, J, lo, hiB, mem_filter, mem_Icc] at hm'
    have hnp : n-p ∈ B n := by
      simp only [B,mem_filter,mem_Icc,show n-(n-p) = p by omega]
      exact ⟨⟨⟨by omega,by omega⟩,by omega,by omega⟩,hm'.2.1⟩
    have hnq : n-(p+D) ∉ B n := by
      intro h
      have he := (mem_filter.mp h).2
      rw [show n-(n-(p+D)) = p+D by omega] at he
      exact hq he
    apply mem_union_right
    by_cases he : n-p ∈ C
    · have hf : n-(p+D) ∈ C := by
        by_contra hf
        exact hk (mem_filter.mpr ⟨hm,hb,hq,he,hf⟩)
      exact mem_union_right _ (mem_image.mpr ⟨_,mem_sdiff.mpr ⟨hf,hnq⟩,by omega⟩)
    exact mem_union_left _ (mem_image.mpr ⟨_,mem_sdiff.mpr ⟨hnp,he⟩,by omega⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) ((card_union_le _ _).trans
      (Nat.add_le_add card_image_le card_image_le))))

private lemma noise_count (n D : ℕ) (C : Finset ℕ) :
    (noise n D C).card ≤ (C \ B n).card + (B n \ C).card +
      2*(move n D \ keep n D C).card := by
  rw [noise, two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _)
    ((card_union_le _ _).trans (Nat.add_le_add card_image_le (card_image_le.trans card_image_le))))

theorem small : ∀ᶠ n : ℕ in atTop, ∀ D : ℕ, Step n D → ∀ C, ready n C →
    ((noise n D C).card:ℝ) ≤ z n 29 := by
  filter_upwards [room,sieve,dust] with n g hs hd
  intro D h C hc
  obtain ⟨hb,he⟩ := hd D h
  have ha := he C hc.1
  have hD := h.hi
  have hp := (hs.2.2 D h.pos (by omega)).2.1.trans (g.zm (show 30 ≤ 31 by decide))
  have hn : (noise n D C).card ≤
      12*((A n ∩ C) \ B n).card + 2*((move n D).filter (bad n)).card +
      2*((move n D).filter fun p => (p+D).Prime).card := by
    have h1 := deviation hc
    have h2 := deleted (D := D) g C
    have h3 := noise_count n D C
    omega
  refine le_trans ?_ (g.zstep (show 29 < 30 by decide))
  have ht : 16 * z n 30 ≤ T n * z n 30 :=
    mul_le_mul_of_nonneg_right (by linarith only [g.big]) (g.zp _).le
  refine le_trans ?_ ht
  have hr := (Nat.cast_le (α := ℝ)).mpr hn
  push_cast at hr
  linarith only [hr,ha,hb,hp]

end AsymG
