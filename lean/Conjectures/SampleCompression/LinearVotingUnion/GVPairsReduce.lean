import Mathlib
import Conjectures.SampleCompression.LinearVotingUnion.GVPairsMany

namespace GV.Pairs

open Finset

variable {P : Type} [LinearOrder P]

theorem reduce {S T R : Finset P} {b : P → Bool} {n k : ℕ}
    (hT : T ⊆ S) (hR : R ⊆ S) (t : T.card ≤ k) (r : R.card ≤ k)
    (h : Many S b n) (hc : 2*n+2*k ≤ S.card) :
    ∃ e : Fin (2*n+2*k) ↪o P, (univ.image e) ⊆ S ∧
      ∃ J L : Finset (Fin (2*n+2*k)), J.image e = T ∧ L.image e = R ∧
        Many univ (fun i => b (e i)) n := by
  obtain ⟨l,u,hp,hs⟩ := h
  let X := univ.image l ∪ univ.image u
  have hx : X ⊆ S := by
    apply union_subset
    · intro x h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact (hp i).1
    · intro x h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact (hp i).2.1
  have nx : X.card ≤ 2*n := by
    have h₁ : (univ.image l).card ≤ n := by simpa using card_image_le (s := univ) (f := l)
    have h₂ : (univ.image u).card ≤ n := by simpa using card_image_le (s := univ) (f := u)
    exact (card_union_le _ _).trans (by omega)
  have hcard : (X ∪ (T ∪ R)).card ≤ 2*n+2*k := by
    have := card_union_le T R
    exact (card_union_le _ _).trans (by omega)
  obtain ⟨W,hw,hws,hwn⟩ :=
    exists_subsuperset_card_eq (union_subset hx (union_subset hT hR)) hcard hc
  let e := W.orderEmbOfFin hwn
  have he : univ.image e = W := image_orderEmbOfFin_univ W hwn
  have rep {x : P} (h : x ∈ W) : ∃ i, e i = x := by
    rw [← he] at h
    obtain ⟨i,_,h'⟩ := mem_image.mp h
    exact ⟨i,h'⟩
  have back {A : Finset P} (ha : A ⊆ W) :
      ∃ J : Finset (Fin (2*n+2*k)), J.image e = A := by
    refine ⟨univ.filter (fun i => e i ∈ A), ?_⟩
    ext x
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hi).2
    · intro h
      obtain ⟨i,hi⟩ := rep (ha h)
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi.symm ▸ h⟩,hi⟩
  have htr : T ∪ R ⊆ W := subset_union_right.trans hw
  obtain ⟨J,hJ⟩ := back (subset_union_left.trans htr)
  obtain ⟨L,hL⟩ := back (subset_union_right.trans htr)
  refine ⟨e,by rwa [he],J,L,hJ,hL,?_⟩
  have hX : X ⊆ W := subset_union_left.trans hw
  have hl (i : Fin n) : ∃ a, e a = l i :=
    rep (hX (mem_union.mpr (Or.inl (mem_image_of_mem l (mem_univ i)))))
  have hu (i : Fin n) : ∃ a, e a = u i :=
    rep (hX (mem_union.mpr (Or.inr (mem_image_of_mem u (mem_univ i)))))
  choose lo hlo using hl
  choose up hup using hu
  refine ⟨lo,up,fun i => ⟨mem_univ _,mem_univ _,?_,?_⟩,?_⟩
  · rw [← e.strictMono.lt_iff_lt, hlo, hup]
    exact (hp i).2.2.1
  · change b (e (lo i)) ≠ b (e (up i))
    rw [hlo,hup]
    exact (hp i).2.2.2
  · intro i j hij
    rw [← e.strictMono.lt_iff_lt, hup, hlo]
    exact hs i j hij

end GV.Pairs
