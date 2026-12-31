import Conjectures.TriangleLogSaving.Lp06.Reserve
open Finset
namespace BandProof

theorem rowAdd {s t : Finset ℕ} (hs : s ⊆ A) (ht : t ⊆ A) (hd : Disjoint s t)
    (P : ℕ → Prop) [DecidablePred P] :
    ((rows (s ∪ t)).filter P).card =
      ((rows s).filter P).card + ((rows t).filter P).card := by
  have hx : Disjoint (rows s) (rows t) := by
    refine disjoint_left.mpr ?_
    intro z u v
    obtain ⟨x,hx,xz⟩ := mem_biUnion.mp u
    obtain ⟨y,hy,yz⟩ := mem_biUnion.mp v
    obtain ⟨i,_,rfl⟩ := mem_image.mp xz
    obtain ⟨j,_,e⟩ := mem_image.mp yz
    have e' := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (Nat.add_left_cancel e)
    have e'' := congrArg (fun n : ℕ => n % k) e'
    have xl := mem_range.mp (mem_filter.mp (hs hx)).1
    have yl := mem_range.mp (mem_filter.mp (ht hy)).1
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt xl,Nat.mod_eq_of_lt yl] at e''
    exact disjoint_left.mp hd hx (e'' ▸ hy)
  have u : rows (s ∪ t) = rows s ∪ rows t := by exact union_biUnion
  rw [u,filter_union,card_union_of_disjoint
    (Disjoint.mono (filter_subset P _) (filter_subset P _) hx)]

end BandProof

namespace BandProof
theorem gAdd {s t : Finset ℕ} (hs : s ⊆ A) (ht : t ⊆ A) (hd : Disjoint s t) :
    G (s ∪ t) = G s + G t := rowAdd hs ht hd Nat.Prime

theorem mAdd {s t : Finset ℕ} (hs : s ⊆ A) (ht : t ⊆ A) (hd : Disjoint s t) :
    score (s ∪ t) = score s + score t := by
  unfold score rough
  rw [card_union_of_disjoint hd,gAdd hs ht hd,rowAdd hs ht hd]
  omega

theorem sameAdd {s t x y : Finset ℕ} (hs : s ⊆ A) (ht : t ⊆ A) (hx : x ⊆ A) (hy : y ⊆ A)
    (hd : Disjoint s x) (he : Disjoint t y) (h : same s t) (r : same x y) :
    same (s ∪ x) (t ∪ y) := by
  intro d hi
  rw [rowAdd hs hx hd,rowAdd ht hy he,h d hi,r d hi]

def piece (Z : Finset ℕ) (d : ℤ) (X Y : Finset ℕ) : Prop :=
  X ⊆ A ∧ Y ⊆ A ∧ Disjoint X Y ∧ X ∪ Y = Z ∧ same X Y ∧
  (G X : ℤ) - G Y = d ∧ score X - score Y = 10*d ∧
  G X ≤ 3000 ∧ G Y ≤ 3000 ∧ |score X| ≤ 4000 ∧ |score Y| ≤ 4000

theorem reversePiece {Z X Y : Finset ℕ} {d : ℤ} (h : piece Z d X Y) :
    piece Z (-d) Y X := by
  obtain ⟨sx,sy,dy,e,h,g,m,a,b,c,f⟩ := h
  exact ⟨sy,sx,dy.symm,(union_comm Y X).trans e,fun i hi => (h i hi).symm,
    by omega,by omega,b,a,f,c⟩
end BandProof
