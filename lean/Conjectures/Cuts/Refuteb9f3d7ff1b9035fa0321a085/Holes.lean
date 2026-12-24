import Conjectures.Cuts.Refuteb9f3d7ff1b9035fa0321a085.Base

noncomputable section
namespace KCSix.Design
open Finset
variable {F : Design} {p q t a b : ℕ}

/-- If two parents miss a point, neither has another point in the third parent.
The forced separators for such an extra point cover at most ten points of q. -/
private lemma doubleThin (lo : ∀ p ∈ P, 11 ≤ (F.r p).card)
    (linear : ∀ {p q i a b : ℕ}, i ∈ F.kids p → q ∈ P → p ≠ q →
      a ∈ F.r i → b ∈ F.r i → a ∈ F.r q → b ∈ F.r q → a = b)
    (h : Hub F a p q t) (mp : F.miss p a) (mq : F.miss q a)
    (ab : a ≠ b) (bp : b ∈ F.r p) (bt : b ∈ F.r t) : False := by
  classical
  let S := fun u => (F.r q).filter (fun c => F.together u b c)
  have thin (u) (ne : u ≠ q) : (S u).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨xq,i,hi,bi,xi⟩ := mem_filter.mp hx
    obtain ⟨yq,j,hj,bj,yj⟩ := mem_filter.mp hy
    rw [F.uniq hj hi bj bi] at yj
    exact linear hi h.qm ne xi yj xq yq
  have cover : ∃ A : PtSet, b ∈ A ∧ A.card ≤ 7 ∧ S q ⊆ A := by
    by_cases m : ∃ i ∈ F.kids q, b ∈ F.r i
    · obtain ⟨i,hi,bi⟩ := m
      refine ⟨F.r i,bi,(F.sizes (F.ki hi)).2,?_⟩
      intro c hc
      obtain ⟨_,j,hj,bj,cj⟩ := mem_filter.mp hc
      rwa [F.uniq hi hj bi bj]
    refine ⟨{b},by simp,by simp,?_⟩
    intro c hc
    obtain ⟨_,j,hj,bj,_⟩ := mem_filter.mp hc
    exact (m ⟨j,hj,bj⟩).elim
  obtain ⟨A,bA,size,Aq⟩ := cover
  have sub : F.r q ⊆ insert a (S p ∪ S t ∪ A) := by
    intro c cq
    simp only [mem_insert,mem_union]
    by_cases ac : a = c
    · exact .inl ac.symm
    by_cases bc : b = c
    · exact .inr (.inr (bc ▸ bA))
    right
    rcases h.flip.turn.force ab ac bc bp bt cq (F.misses mp b) (F.misses mq c) with x|x|x
    · obtain ⟨i,hi,_,bi,ci'⟩ := x
      exact .inl (.inl (mem_filter.mpr ⟨cq,i,hi,bi,ci'⟩))
    · obtain ⟨i,hi,_,bi,ci'⟩ := x
      exact .inl (.inr (mem_filter.mpr ⟨cq,i,hi,bi,ci'⟩))
    · obtain ⟨i,hi,_,bi,ci'⟩ := x
      exact .inr (Aq (mem_filter.mpr ⟨cq,i,hi,bi,ci'⟩))
  have h1 := thin p h.pq
  have h2 := thin t h.qt.symm
  have h3 := card_union_le (S p) (S t)
  have h4 := card_union_le (S p ∪ S t) A
  have h5 := card_insert_le a (S p ∪ S t ∪ A)
  have h6 := card_le_card sub
  have h7 := lo q h.qm
  omega

private lemma doubleCover {u v : ℕ} (h : Hub F a p q t)
    (mp : F.miss p a) (mq : F.miss q a)
    (ht : ∀ c ∈ F.r p, a ≠ c → c ∉ F.r t)
    (ab : a ≠ b) (hb : F.hits t a b) (w : Hub F b t u v) :
    ∀ c ∈ F.r p, a ≠ c → c ∈ F.r u ∨ c ∈ F.r v := by
  intro c cp ac
  have ct := ht c cp ac
  have bc : b ≠ c := fun e => ct (e ▸ w.ap)
  obtain ⟨i,hi,_,bi,ci'⟩ := h.turn.flip.back ab ac bc w.ap cp hb
    (F.misses mp c) (.inr mq)
  have aux {j : ℕ} (hj : j ∈ P) (bj : b ∈ F.r j) (cj : c ∈ F.r j) :
      c ∈ F.r u ∨ c ∈ F.r v := by
    rcases w.limit hj bj with rfl|rfl|rfl
    · exact (ct cj).elim
    · exact .inl cj
    · exact .inr cj
  rcases parts hi with y|y
  · exact aux y bi ci'
  exact aux (F.pc y) (F.childSub (F.ck y) bi) (F.childSub (F.ck y) ci')

lemma noDouble {F : Design} (g : F.Rules) (lo : ∀ p ∈ P, 11 ≤ (F.r p).card)
    (linear : ∀ {p q i a b : ℕ}, i ∈ F.kids p → q ∈ P → p ≠ q →
      a ∈ F.r i → b ∈ F.r i → a ∈ F.r q → b ∈ F.r q → a = b)
    {p q a : ℕ} (hp : p ∈ P) (hq : q ∈ P) (pq : p ≠ q)
    (ap : a ∈ F.gap p) (aq : a ∈ F.gap q) : False := by
  have mp : F.miss p a := ⟨(mem_sdiff.mp ap).1,fun i hi ai =>
    (mem_sdiff.mp ap).2 (mem_biUnion.mpr ⟨i,hi,ai⟩)⟩
  have mq : F.miss q a := ⟨(mem_sdiff.mp aq).1,fun i hi ai =>
    (mem_sdiff.mp aq).2 (mem_biUnion.mpr ⟨i,hi,ai⟩)⟩
  obtain ⟨t,h⟩ := F.third hp hq pq mp.1 mq.1
  have pt : ∀ c ∈ F.r p, a ≠ c → c ∉ F.r t :=
    fun _ cp ac => doubleThin lo linear h mp mq ac cp
  have qt : ∀ c ∈ F.r q, a ≠ c → c ∉ F.r t :=
    fun _ cq ac => doubleThin lo linear h.flip mq mp ac cq
  obtain ⟨b,bt,ab,hb⟩ : ∃ b ∈ F.r t, a ≠ b ∧ F.hits t a b := by
    by_cases m : ∃ i ∈ F.kids t, a ∈ F.r i
    · obtain ⟨i,hi,ai⟩ := m
      obtain ⟨b,bi,ab⟩ := twoPick a (F.sizes (F.ki hi)).1
      exact ⟨b,F.childSub hi bi,ab,F.linked hi ai bi⟩
    obtain ⟨b,bt,ab⟩ := twoPick a (le_trans (by decide : 2 ≤ 11) (lo _ h.tm))
    exact ⟨b,bt,ab,fun i hi ai => (m ⟨i,hi,ai⟩).elim⟩
  have bp : b ∉ F.r p := fun y => pt b y ab bt
  have bq : b ∉ F.r q := fun y => qt b y ab bt
  obtain ⟨u,v,w⟩ := F.hubAt h.tm bt
  have pcov := doubleCover h mp mq pt ab hb w
  have qcov := doubleCover h.flip mq mp qt ab hb w
  obtain ⟨z,zq,az⟩ := twoPick a (le_trans (by decide : 2 ≤ 11) (lo q hq))
  have avoid {s : ℕ} (hs : s ∈ P) (ts : t ≠ s) (bs : b ∈ F.r s) (zs : z ∈ F.r s)
      {c : ℕ} (cp : c ∈ F.r p) (cs : c ∈ F.r s) : False := by
    rcases F.fourth hp hq h.tm hs pq h.pt h.qt (meet h.ap h.aq) (meet h.ap h.at')
      (meet h.aq h.at') (meet cp cs) (meet zq zs) (meet bt bs) with e|e|e
    · exact bp (e ▸ bs)
    · exact bq (e ▸ bs)
    exact ts e.symm
  obtain ⟨x,xp,xn⟩ := outside (show (F.gap p).card < (F.r p).card by
    have := (g.gs p hp).2
    have := lo p hp
    omega)
  obtain ⟨i,hi,xi⟩ := mem_biUnion.mp (show x ∈ (F.kids p).biUnion F.r by
    by_contra n
    exact xn (mem_sdiff.mpr ⟨xp,n⟩))
  obtain ⟨y,yi,xy⟩ := twoPick x (F.sizes (F.ki hi)).1
  have yp := F.childSub hi yi
  have ax : a ≠ x := fun e => mp.2 _ hi (e.symm ▸ xi)
  have ay : a ≠ y := fun e => mp.2 _ hi (e.symm ▸ yi)
  rcases qcov z zq az with zu|zv
  · have xv := (pcov x xp ax).resolve_left (avoid w.qm w.pq w.aq zu xp)
    have yv := (pcov y yp ay).resolve_left (avoid w.qm w.pq w.aq zu yp)
    exact xy (linear hi w.tm (fun e => bp (e.symm ▸ w.at')) xi yi xv yv)
  · have xu := (pcov x xp ax).resolve_right (avoid w.tm w.pt w.at' zv xp)
    have yu := (pcov y yp ay).resolve_right (avoid w.tm w.pt w.at' zv yp)
    exact xy (linear hi w.qm (fun e => bp (e.symm ▸ w.aq)) xi yi xu yu)
end KCSix.Design
end
