import Mathlib
import Conjectures.ListEdgeColouring.JuvanMoharThomasSeriesParallel.ThinPaint

/-!
Extending through two vertices of degree two with common neighbors,
and through two triangles meeting in a degree-four vertex.
-/

open Finset
namespace ThinGraph

variable {V E : Type} {D : E → Sym2 V} {S T F : Finset E} {k : ℕ}
  {x y z w u v a b : V} {e f g i j : E} {c d : E → ℕ} {L : E → Finset ℕ}
variable [DecidableEq V] [DecidableEq E]

theorem Board.square (h : Board D S k) (ih : Smaller V S k) (hl : Supply S L k)
    (xy : x ≠ y) (tx : Two (Link D S) x a b) (ty : Two (Link D S) y a b) :
    Sol D S L := by
  obtain ⟨e,he⟩ := tx.left
  obtain ⟨f,hf⟩ := tx.right
  obtain ⟨g,hg⟩ := ty.left
  obtain ⟨i,hi⟩ := ty.right
  let F := ({e,f,g,i} : Finset E)
  have ce : star D (S \ F) x = ∅ := star_clear ((h.two tx he hf).trans (by simp [F]))
  have ci : star D (S \ F) y = ∅ := star_clear ((h.two ty hg hi).trans (by simp [F,insert_subset_iff]))
  have da := star_save (F := F) h he.flip.here hg.flip.here (he.flip.diff hg.flip xy)
    (by simp [F]) (by simp [F])
  have db := star_save (F := F) h hf.flip.here hi.flip.here (hf.flip.diff hi.flip xy)
    (by simp [F]) (by simp [F])
  obtain ⟨c,p⟩ := h.trim ih hl he.mem (F := F) (by simp [F])
  obtain ⟨u,mu,v,mv,s,ms,t,mt,us,ut,vs,vt⟩ := Palette.square
    (he.spare_two c hl ce da) (hi.spare_two c hl ci db)
    (hf.spare_two c hl ce db) (hg.spare_two c hl ci da)
  refine p.finish [(e,u),(i,v),(f,s),(g,t)] ?_ ?_ ?_
  · simp only [F,mem_insert,mem_singleton]
    rintro _ (rfl|rfl|rfl|rfl)
    · exact ⟨u,by simp⟩
    · exact ⟨s,by simp⟩
    · exact ⟨t,by simp⟩
    exact ⟨v,by simp⟩
  · simp [mu,mv,ms,mt]
  simp [List.pairwise_cons,or_imp,forall_and]
  exact ⟨⟨.inr (he.apart hi xy (h.graph.ne hf.link) (h.graph.ne hg.link).symm tx.ne),
      .inl us,.inl ut⟩,⟨.inl vs,.inl vt⟩,
    .inr (hf.apart hg xy (h.graph.ne he.link) (h.graph.ne hi.link).symm tx.ne.symm)⟩

theorem Board.bow (h : Board D S k) (ih : Smaller V S k) (hl : Supply S L k)
    (tv : Two (Link D S) v w u) (tb : Two (Link D S) b w a)
    (wu : Link D S w u) (wa : Link D S w a)
    (ua : u ≠ a) (ub : u ≠ b) (va : v ≠ a) (vb : v ≠ b)
    (ho : Only (Link D S) w {u,v,a,b}) : Sol D S L := by
  obtain ⟨e,he⟩ := wu
  obtain ⟨f,hf⟩ := wa
  obtain ⟨g,hg⟩ := tv.right
  obtain ⟨i,hi⟩ := tb.right
  obtain ⟨j,hj⟩ := tv.left.rev
  obtain ⟨l,hl'⟩ := tb.left.rev
  have vu := h.graph.ne hg.link
  have ba := h.graph.ne hi.link
  have vw := h.graph.ne tv.left
  have bw := h.graph.ne tb.left
  have k4 : 4 ≤ k := by
    have sub : ({e,f,j,l} : Finset E) ⊆ star D S w := by
      simp [insert_subset_iff,he.here,hf.here,hj.here,hl'.here]
    have four : #({e,f,j,l} : Finset E) = 4 := by
      simp [he.diff hf ua,he.diff hj vu.symm,he.diff hl' ub,hf.diff hj va.symm,
        hf.diff hl' ba.symm,hj.diff hl' vb]
    exact four.ge.trans ((card_le_card sub).trans (h.bound w))
  let F := ({e,f,g,i,j,l} : Finset E)
  have cw : star D (S \ F) w = ∅ := by
    apply star_clear
    apply h.cover ho
    simp only [mem_insert,mem_singleton]
    rintro _ (rfl|rfl|rfl|rfl)
    · exact ⟨e,by simp [F],he⟩
    · exact ⟨j,by simp [F],hj⟩
    · exact ⟨f,by simp [F],hf⟩
    exact ⟨l,by simp [F],hl'⟩
  have cv : star D (S \ F) v = ∅ :=
    star_clear ((h.two tv hj.flip hg).trans (by simp [F,insert_subset_iff]))
  have cb : star D (S \ F) b = ∅ :=
    star_clear ((h.two tb hl'.flip hi).trans (by simp [F,insert_subset_iff]))
  have du := star_save (F := F) h he.flip.here hg.flip.here (he.flip.diff hg.flip vw.symm)
    (by simp [F]) (by simp [F])
  have da := star_save (F := F) h hf.flip.here hi.flip.here (hf.flip.diff hi.flip bw.symm)
    (by simp [F]) (by simp [F])
  obtain ⟨c,p⟩ := h.trim ih hl he.mem (F := F) (by simp [F])
  obtain ⟨x,mx,y,my,s,ms,q,mq,r,mr,t,mt,xy,xs,xr,xt,yq,yr,yt,sr,qt,rt⟩ :=
    Palette.bow (he.spare_two c hl cw du) (hf.spare_two c hl cw da)
      (hg.spare_two c hl cv du) (hi.spare_two c hl cb da)
      (k4.trans (hj.spare_all c hl cw cv)) (k4.trans (hl'.spare_all c hl cw cb))
  refine p.finish [(e,x),(f,y),(g,s),(i,q),(j,r),(l,t)] ?_ ?_ ?_
  · simp only [F,mem_insert,mem_singleton]
    rintro _ (rfl|rfl|rfl|rfl|rfl|rfl)
    · exact ⟨x,by simp⟩
    · exact ⟨y,by simp⟩
    · exact ⟨s,by simp⟩
    · exact ⟨q,by simp⟩
    · exact ⟨r,by simp⟩
    exact ⟨t,by simp⟩
  · simp [mx,my,ms,mq,mr,mt]
  simp [List.pairwise_cons,or_imp,forall_and]
  exact ⟨⟨.inl xy,.inl xs,.inr (he.apart hi bw.symm tb.ne ub ua),.inl xr,.inl xt⟩,
    ⟨.inr (hf.apart hg vw.symm tv.ne va.symm ua.symm),.inl yq,.inl yr,.inl yt⟩,
    ⟨.inr (hg.apart hi vb va ub ua),.inl sr,.inr (hg.apart hl' vw vb tv.ne.symm ub)⟩,
    ⟨.inr (hi.apart hj bw vb.symm tb.ne.symm va.symm),.inl qt⟩,.inl rt⟩

end ThinGraph
