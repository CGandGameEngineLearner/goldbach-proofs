import Conjectures.Cuts.Refuteb9f3d7ff1b9035fa0321a085.Base

/- If two points in a child also meet in a second parent, then the other
child at either endpoint is forced to continue across the same two parts
of the second parent. -/
noncomputable section
namespace KCSix.Design
open Finset
variable {F : Design} {p q t i j k a b c : ℕ}

lemma meetKidOrMiss (ap : a ∈ F.r p) :
    (∃ i ∈ F.kids p, a ∈ F.r i) ∨ F.miss p a := by
  by_cases m : ∃ i ∈ F.kids p, a ∈ F.r i
  · exact .inl m
  push Not at m
  exact .inr ⟨ap,m⟩

def Lower (F : Design) := ∀ p ∈ P, 11 ≤ (F.r p).card

lemma Hub.only (h : Hub F a p q t) (lo : F.Lower)
    (hi : i ∈ F.kids p) (hj : j ∈ F.kids q)
    (ai : a ∈ F.r i) (aj : a ∈ F.r j) (bi : b ∈ F.r i) (bj : b ∈ F.r j) : a = b := by
  rcases meetKidOrMiss h.at' with ⟨k,hk,ak⟩|am
  · exact h.uniqueCommon hi hj hk ai aj ak bi bj
  by_contra ab
  obtain ⟨c,ct,hc⟩ := outside (S:=F.r t) (T:={a,b}) (by have := lo t h.tm; simp [ab];omega)
  simp only [mem_insert,mem_singleton,not_or] at hc
  rcases h.force ab (Ne.symm hc.1) (Ne.symm hc.2) (F.childSub hi bi) (F.childSub hj bj) ct
      (F.linked hi ai bi) (F.misses am c) with m|m|m
  · exact blocked (F.linked hi bi ai) m
  · exact blocked (F.linked hj bj aj) m
  · rcases m with ⟨l,hl,_,bl,_⟩
    -- If there is such a child, every point of the third parent except a,b lies in it.
    have sub : F.r t ⊆ insert a (insert b (F.r l)) := by
      intro x hx
      simp only [mem_insert]
      by_cases xa : x = a
      · exact .inl xa
      by_cases xb : x = b
      · exact .inr (.inl xb)
      rcases h.force ab (Ne.symm xa) (Ne.symm xb) (F.childSub hi bi) (F.childSub hj bj) hx
          (F.linked hi ai bi) (F.misses am x) with m|m|⟨n,hn,_,bn,xn⟩
      · exact (blocked (F.linked hi bi ai) m).elim
      · exact (blocked (F.linked hj bj aj) m).elim
      · exact .inr (.inr (F.linked hn bn xn l hl bl))
    have := card_le_card sub
    have := lo t h.tm
    have := (F.sizes (F.ki hl)).2
    have := card_insert_le a (insert b (F.r l))
    have := card_insert_le b (F.r l)
    omega

lemma Hub.across (h : Hub F a p q t) (lo : F.Lower)
    (hi : i ∈ F.kids p) (hk : k ∈ F.kids t)
    (ai : a ∈ F.r i) (ak : a ∈ F.r k) (bi : b ∈ F.r i) (ck : c ∈ F.r k)
    (ab : a ≠ b) (ac : a ≠ c) (bq : b ∈ F.r q) : Both F q a b c := by
  have bc : b ≠ c := fun e => ab (h.flip.turn.only lo hi hk ai ak bi (e.symm ▸ ck))
  rcases h.force ab ac bc (F.childSub hi bi) bq (F.childSub hk ck)
      (F.linked hi ai bi) (F.linked hk ak ck) with w|w|w
  · exact (blocked (F.linked hi bi ai) w).elim
  · exact w
  · exact (blocked' (F.linked hk ck ak) w).elim

lemma Hub.small (h : Hub F a p q t) (lo : F.Lower) (g : F.Rules)
    (hi : i ∈ F.kids p) (ai : a ∈ F.r i) (bi : b ∈ F.r i) (ab : a ≠ b) (bq : b ∈ F.r q) :
    F.r i ∩ F.r q ⊆ {a,b} := by
  rcases meetKidOrMiss h.at' with ⟨k,hk,ak⟩|m
  · obtain ⟨c,ck,ac⟩ := twoPick a (F.sizes (F.ki hk)).1
    obtain ⟨j,hj,_,bj,cj⟩ := h.across lo hi hk ai ak bi ck ab ac bq
    intro x hx
    by_cases ax : a = x
    · simp [ax]
    obtain ⟨xi,xq⟩ := mem_inter.mp hx
    obtain ⟨l,hl,_,xl,cl⟩ := h.across lo hi hk ai ak xi ck ax ac xq
    obtain ⟨s,hb⟩ := F.third h.pm h.qm h.pq (F.childSub hi bi) bq
    have bx := hb.only lo hi hj bi bj xi (F.linked hl cl xl j hj cj)
    simp [bx]
  · have ag : a ∈ F.gap t := mem_sdiff.mpr ⟨m.1,fun e => by
      obtain ⟨l,hl,al⟩ := mem_biUnion.mp e
      exact m.2 l hl al⟩
    have sz := g.pairs i (F.ki hi) (meet ai (mem_biUnion.mpr ⟨t,h.tm,ag⟩))
    have e : ({a,b} : PtSet) = F.r i := eq_of_subset_of_card_le
      (by simp only [insert_subset_iff, singleton_subset_iff, ai,bi,and_self]) (by simp [sz,ab])
    exact e.symm ▸ inter_subset_left

lemma Hub.nextKid (h : Hub F a p q t) (lo : F.Lower) (g : F.Rules)
    (hi : i ∈ F.kids p) (ai : a ∈ F.r i) (bi : b ∈ F.r i) (ab : a ≠ b) (bq : b ∈ F.r q) :
    ∃ k ∈ F.kids t, a ∈ F.r k := by
  classical
  rcases meetKidOrMiss h.at' with ex|m
  · exact ex
  let S := fun u => (F.r t).filter fun c => F.together u b c
  have thin : (S q).card ≤ 2 := by
    by_cases e : ∃ c ∈ S q, b ≠ c
    · obtain ⟨c,hc,bc⟩ := e
      obtain ⟨ct,j,hj,bj,cj⟩ := mem_filter.mp hc
      obtain ⟨u,hu⟩ := F.third h.qm h.tm h.qt (F.childSub hj cj) ct
      by_cases bt : b ∈ F.r t
      · have sub : S q ⊆ {c,b} := by
          intro d hd
          obtain ⟨dt,l,hl,bl,dl⟩ := mem_filter.mp hd
          exact hu.small lo g hj cj bj bc.symm bt (mem_inter.mpr ⟨F.linked hl bl dl j hj bj,dt⟩)
        exact (card_le_card sub).trans (by simp [bc.symm])
      · have le : (F.r j ∩ F.r t).card ≤ 2 := by
          by_cases e' : ∃ d ∈ F.r j ∩ F.r t, c ≠ d
          · obtain ⟨d,hd,cd⟩ := e'
            exact (card_le_card (hu.small lo g hj cj (mem_inter.mp hd).1 cd (mem_inter.mp hd).2)).trans (by simp [cd])
          push Not at e'
          exact (card_le_card (show F.r j ∩ F.r t ⊆ {c} from fun x hx => mem_singleton.mpr (e' x hx).symm)).trans (by simp)
        apply le_trans _ le
        apply card_le_card
        intro x hx
        obtain ⟨xt,l,hl,bl,xl⟩ := mem_filter.mp hx
        exact mem_inter.mpr ⟨F.linked hl bl xl j hj bj,xt⟩
    push Not at e
    exact (card_le_card (show S q ⊆ {b} from fun x hx => mem_singleton.mpr (e x hx).symm)).trans (by simp)
  have cover : ∃ A : PtSet, b ∈ A ∧ A.card ≤ 7 ∧ S t ⊆ A := by
    by_cases e : ∃ j ∈ F.kids t, b ∈ F.r j
    · obtain ⟨j,hj,bj⟩ := e
      refine ⟨F.r j,bj,(F.sizes (F.ki hj)).2,?_⟩
      intro x hx
      obtain ⟨_,l,hl,bl,xl⟩ := mem_filter.mp hx
      exact F.linked hl bl xl j hj bj
    refine ⟨{b},by simp,by simp,?_⟩
    intro x hx
    obtain ⟨_,l,hl,bl,_⟩ := mem_filter.mp hx
    exact (e ⟨l,hl,bl⟩).elim
  obtain ⟨A,bA,nA,sub⟩ := cover
  have bound : F.r t ⊆ insert a (A ∪ S q) := by
    intro x xt
    simp only [mem_insert,mem_union]
    by_cases xa : x = a
    · exact .inl xa
    by_cases xb : x = b
    · exact .inr (.inl (xb.symm ▸ bA))
    rcases h.force ab (Ne.symm xa) (Ne.symm xb) (F.childSub hi bi) bq xt
        (F.linked hi ai bi) (F.misses m x) with w|⟨l,hl,_,bl,xl⟩|⟨l,hl,_,bl,xl⟩
    · exact (blocked (F.linked hi bi ai) w).elim
    · exact .inr (.inr (mem_filter.mpr ⟨xt,l,hl,bl,xl⟩))
    · exact .inr (.inl (sub (mem_filter.mpr ⟨xt,l,hl,bl,xl⟩)))
  have h1 := card_le_card bound
  have h2 := card_insert_le a (A ∪ S q)
  have h3 := card_union_le A (S q)
  have h4 := lo t h.tm
  omega

end KCSix.Design
end
