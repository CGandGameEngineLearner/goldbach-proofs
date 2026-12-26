import Mathlib
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.Laws

namespace OA09Fix
open Finset


variable {r : ℕ → Finset ℕ} {p q i j x y z a b : ℕ}

lemma pI (hp : p ∈ P) : p ∈ I :=
  mem_range.mpr ((mem_range.mp hp).trans (by decide : 28 < 179))
lemma kI (hi : i ∈ K) : i ∈ I := mem_range.mpr (mem_Ico.mp hi).2
lemma splitRow (hi : i ∈ I) : i ∈ P ∨ i ∈ K := by
  rcases lt_or_ge i 28 with h|h
  · exact Or.inl (mem_range.mpr h)
  · exact Or.inr (mem_Ico.mpr ⟨h,mem_range.mp hi⟩)
lemma inside (hp : p ∈ P) : KAO.r p ⊆ D :=
  KAO.structureOK.1 _ (pI hp)
lemma child (hi : i ∈ K) :
    KAO.owner i ∈ P ∧ KAO.r i ⊆ KAO.r (KAO.owner i) ∧
      2 ≤ (KAO.r i).card ∧ (KAO.r i).card ≤ 7 :=
  KAO.structureOK.2.2.2.2.2.1 _ hi
lemma Laws.parent (h : Laws r) (hp : p ∈ P) : r p = KAO.r p :=
  h.fixed p (pI hp) (.inl hp)
lemma Laws.eqchild (h : Laws r) (hi : i ∈ K) (hj : j ∈ K)
    (e : KAO.owner i = KAO.owner j) (hx : x ∈ r i) (hy : x ∈ r j) : i = j := by
  by_contra ne
  exact disjoint_left.mp (h.siblings i hi j hj ne e) hx hy

lemma Laws.cover (h : Laws r) (hp : p ∈ P) :
    (K.filter fun i => KAO.owner i = p).biUnion r =
      (K.filter fun i => KAO.owner i = p).biUnion KAO.r := by
  let short := K.filter fun i => KAO.owner i = p ∧ (KAO.r i).card = 2
  have e : K.filter (fun i => KAO.owner i = p) = short ∪ mov p := by
    ext i
    simp only [short,mov,mem_union,mem_filter]
    constructor
    · rintro ⟨hi,he⟩
      rcases (child hi).2.2.1.eq_or_lt with ha|ha
      · exact .inl ⟨hi,he,ha.symm⟩
      · exact .inr ⟨hi,he,ha⟩
    · rintro (⟨hi,he,_⟩|⟨hi,he,_⟩) <;> exact ⟨hi,he⟩
  have e' : short.biUnion r = short.biUnion KAO.r := by
    apply biUnion_congr rfl
    intro i hi
    obtain ⟨hi,_,e⟩ := mem_filter.mp hi
    exact h.fixed i (kI hi) (.inr e)
  rw [e,union_biUnion,union_biUnion,e',h.unions p hp]

lemma Laws.childSub (h : Laws r) (hi : i ∈ K) : r i ⊆ KAO.r (KAO.owner i) := by
  intro u hu
  have hv : u ∈ (K.filter fun j => KAO.owner j = KAO.owner i).biUnion r :=
    mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩,hu⟩
  rw [h.cover (child hi).1] at hv
  obtain ⟨j,hj,hj'⟩ := mem_biUnion.mp hv
  obtain ⟨hj,e⟩ := mem_filter.mp hj
  rw [←e]
  exact (child hj).2.1 hj'

lemma Laws.filled (h : Laws r) (hp : p ∈ P) (hq : q ∈ P)
    (hx : x ∈ (mov p).biUnion r) (hxq : x ∈ KAO.r q) :
    ∃ i ∈ K, KAO.owner i = q ∧ x ∈ r i := by
  suffices x ∈ (K.filter fun i => KAO.owner i = q).biUnion r by
    obtain ⟨i,hi,hx'⟩ := mem_biUnion.mp this
    exact ⟨i,(mem_filter.mp hi).1,(mem_filter.mp hi).2,hx'⟩
  rw [h.cover hq]
  by_contra hmiss
  rw [h.unions p hp] at hx
  obtain ⟨i,hi,hxi⟩ := mem_biUnion.mp hx
  obtain ⟨hi,_,hs⟩ := mem_filter.mp hi
  apply hs.ne'
  apply KAO.structureOK.2.2.2.2.2.2.2 i hi
  exact not_disjoint_iff.mpr ⟨x,hxi,mem_biUnion.mpr
    ⟨q,hq,mem_sdiff.mpr ⟨hxq,hmiss⟩⟩⟩

structure Third (x p q a : ℕ) : Prop where
  ha : a ∈ P
  hxa : x ∈ KAO.r a
  ap : a ≠ p
  aq : a ≠ q
  choices : ∀ j ∈ P, x ∈ KAO.r j → j = p ∨ j = q ∨ j = a

lemma third (hp : p ∈ P) (hq : q ∈ P) (hpq : p ≠ q)
    (hxp : x ∈ KAO.r p) (hxq : x ∈ KAO.r q) : ∃ a, Third x p q a := by
  let s := P.filter fun i => x ∈ KAO.r i
  have cp : p ∈ s := mem_filter.mpr ⟨hp,hxp⟩
  have cq : q ∈ s.erase p := mem_erase.mpr ⟨hpq.symm,mem_filter.mpr ⟨hq,hxq⟩⟩
  have c : s.card = 3 := KAO.structureOK.2.2.1 _ (inside hp hxp)
  have c1 : ((s.erase p).erase q).card = 1 := by
    rw [card_erase_of_mem cq,card_erase_of_mem cp,c]
  obtain ⟨a,ea⟩ := card_eq_one.mp c1
  have ha : a ∈ (s.erase p).erase q := by rw [ea]; exact mem_singleton_self a
  obtain ⟨aq,h⟩ := mem_erase.mp ha
  obtain ⟨ap,h⟩ := mem_erase.mp h
  obtain ⟨ha,hxa⟩ := mem_filter.mp h
  refine ⟨a,ha,hxa,ap,aq,?_⟩
  intro j hj hxj
  by_cases jp : j = p
  · exact .inl jp
  by_cases jq : j = q
  · exact .inr (.inl jq)
  have H : j ∈ (s.erase p).erase q :=
    mem_erase.mpr ⟨jq,mem_erase.mpr ⟨jp,mem_filter.mpr ⟨hj,hxj⟩⟩⟩
  rw [ea] at H
  exact .inr (.inr (mem_singleton.mp H))


/- If two points have two common parents, their third parents
   either agree or are disjoint, by the four-parent test. -/
lemma thirds (hp : p ∈ P) (hq : q ∈ P) (hpq : p ≠ q)
    (hxp : x ∈ KAO.r p) (hxq : x ∈ KAO.r q) (hyp : y ∈ KAO.r p) (hyq : y ∈ KAO.r q)
    (hx : Third x p q a) (hy : Third y p q b) : a = b ∨ Disjoint (KAO.r a) (KAO.r b) := by
  by_cases hab : a = b
  · exact .inl hab
  right
  let W : Finset ℕ := {p,q,a,b}
  have sub : W ⊆ P := by
    intro v hv
    simp only [W,mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · exact hp
    · exact hq
    · exact hx.ha
    · exact hy.ha
  have sz : W.card = 4 := by
    simp [W,hpq,hx.ap.symm,hx.aq.symm,hy.ap.symm,hy.aq.symm,hab]
  obtain ⟨u,hu,v,hv,_,hd⟩ := KAO.structureOK.2.2.2.1 W (mem_powersetCard.mpr ⟨sub,sz⟩)
  have ax : ∀ j ∈ W, j ≠ b → x ∈ KAO.r j := by
    intro j hj hn
    simp only [W,mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl|rfl|rfl
    · exact hxp
    · exact hxq
    · exact hx.hxa
    · exact (hn rfl).elim
  have ay : ∀ j ∈ W, j ≠ a → y ∈ KAO.r j := by
    intro j hj hn
    simp only [W,mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl|rfl|rfl
    · exact hyp
    · exact hyq
    · exact (hn rfl).elim
    · exact hy.hxa
  have ha : u = a ∨ v = a := by
    by_contra! h
    exact disjoint_left.mp hd (ay u hu h.1) (ay v hv h.2)
  have hb : u = b ∨ v = b := by
    by_contra! h
    exact disjoint_left.mp hd (ax u hu h.1) (ax v hv h.2)
  rcases ha with h|h <;> rcases hb with k|k
  · exact (hab (h.symm.trans k)).elim
  · rwa [h,k] at hd
  · rw [h,k] at hd
    exact hd.symm
  · exact (hab (h.symm.trans k)).elim

/- A shared child of p rules out every row of p as a witness.
   The parent q also cannot distinguish the points. -/
lemma Laws.remaining (h : Laws r) (t : Third x p q a)
    (hi : i ∈ K) (hip : KAO.owner i = p) (hxi : x ∈ r i) (hyi : y ∈ r i)
    (hyq : y ∈ KAO.r q) (hj : j ∈ I) (hxj : x ∈ r j) (hyj : y ∉ r j) :
    j = a ∨ j ∈ K ∧ (KAO.owner j = q ∨ KAO.owner j = a) := by
  rcases splitRow hj with hj|hj
  · rw [h.parent hj] at hxj hyj
    rcases t.choices j hj hxj with h0|h0|h0
    · rw [h0,←hip] at hyj
      exact (hyj (h.childSub hi hyi)).elim
    · exact (hyj (h0.symm ▸ hyq)).elim
    · exact .inl h0
  · right
    refine ⟨hj,?_⟩
    rcases t.choices _ (child hj).1 (h.childSub hj hxj) with h0|h0
    · have he := h.eqchild hj hi (h0.trans hip.symm) hxj hxi
      exact (hyj (he.symm ▸ hyi)).elim
    · exact h0

/- If at most one row has the first point alone, the second
   separating row has the other two points together. -/
lemma Laws.witness (h : Laws r) (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hs : ∀ i ∈ I, x ∈ r i → y ∉ r i → z ∉ r i → i ∈ K ∧ KAO.owner i = a) :
    ∃ j ∈ I, x ∉ r j ∧ y ∈ r j ∧ z ∈ r j := by
  by_contra! hn
  have claim : ∀ i ∈ I, sep (r i) x y → sep (r i) x z →
      x ∈ r i ∧ i ∈ K ∧ KAO.owner i = a := by
    intro i hi hy' hz'
    by_cases hx' : x ∈ r i
    · exact ⟨hx',hs i hi hx' (hy'.mp hx') (hz'.mp hx')⟩
    · have hyi : y ∈ r i := Classical.byContradiction fun hyi => hx' (hy'.mpr hyi)
      have hzi : z ∈ r i := Classical.byContradiction fun hzi => hx' (hz'.mpr hzi)
      exact (hn i hi hx' hyi hzi).elim
  obtain ⟨U,hU,V,hV,ne⟩ := one_lt_card.mp (h.triple x hx y hy z hz hxy hxz hyz)
  obtain ⟨hU,hU'⟩ := mem_filter.mp hU
  obtain ⟨hV,hV'⟩ := mem_filter.mp hV
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hU
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hV
  obtain ⟨hxi,hi,e⟩ := claim i hi hU'.1 hU'.2
  obtain ⟨hxj,hj,f⟩ := claim j hj hV'.1 hV'.2
  exact ne (congrArg r (h.eqchild hi hj (e.trans f.symm) hxi hxj))



/- No two points can belong to two different common children.
   The spare point is chosen in the first remaining parent if
   distinct, or outside the common remaining parent otherwise. -/
lemma Laws.noTwo (h : Laws r) (hi : i ∈ K) (hj : j ∈ K) (hne : KAO.owner i ≠ KAO.owner j)
    (hxy : x ≠ y) (hxi : x ∈ r i) (hyi : y ∈ r i) (hxj : x ∈ r j) (hyj : y ∈ r j) :
    False := by
  have hp := (child hi).1
  have hq := (child hj).1
  have hxp := h.childSub hi hxi
  have hxq := h.childSub hj hxj
  have hyp := h.childSub hi hyi
  have hyq := h.childSub hj hyj
  obtain ⟨a,tx⟩ := third hp hq hne hxp hxq
  obtain ⟨b,ty⟩ := third hp hq hne hyp hyq
  have pick : ∃ z ∈ D, x ≠ z ∧ z ∉ KAO.r b ∧ (y ∈ KAO.r a ∨ z ∈ KAO.r a) := by
    have cs := KAO.structureOK.2.2.2.2.1 a tx.ha
    rcases thirds hp hq hne hxp hxq hyp hyq tx ty with he|hd
    · subst b
      obtain ⟨z,hz,hn⟩ := exists_mem_notMem_of_card_lt_card
        (cs.2.1.trans_lt (by rw [show D.card = 171 from card_range _]; decide : 26 < D.card))
      exact ⟨z,hz,fun f => hn (f ▸ tx.hxa),hn,.inl ty.hxa⟩
    · obtain ⟨z,hz,hz'⟩ := exists_mem_ne ((by decide : 1 < 11).trans_le cs.1) x
      exact ⟨z,inside tx.ha hz,hz'.symm,disjoint_left.mp hd hz,.inr hz⟩
  obtain ⟨z,hz,hxz,hzb,ha⟩ := pick
  have hyz : y ≠ z := fun f => hzb (f ▸ ty.hxa)
  have only : ∀ k ∈ I, x ∈ r k → y ∉ r k → z ∉ r k → k ∈ K ∧ KAO.owner k = a := by
    intro k hk hxk hyk hzk
    rcases h.remaining tx hi rfl hxi hyi hyq hk hxk hyk with e|⟨hk,e|e⟩
    · rw [e,h.parent tx.ha] at hyk hzk
      exact (ha.elim hyk hzk).elim
    · have f := h.eqchild hk hj e hxk hxj
      exact (hyk (f.symm ▸ hyj)).elim
    · exact ⟨hk,e⟩
  obtain ⟨k,hk,hxk,hyk,hzk⟩ :=
    h.witness (inside hp hxp) (inside hp hyp) hz hxy hxz hyz only
  rcases h.remaining ty hi rfl hyi hxi hxq hk hyk hxk with e|⟨hk,e|e⟩
  · rw [e,h.parent ty.ha] at hzk
    exact hzb hzk
  · have f := h.eqchild hk hj e hyk hyj
    exact hxk (f.symm ▸ hxj)
  · exact hzb (e ▸ h.childSub hk hzk)

/- For two points sharing parent q and a child of another parent,
   any mate of x in its third parent's child must share a q-child
   with y. This forces that third child's size to be two. -/
lemma Laws.transfer (h : Laws r) (hi : i ∈ K) (hpq : KAO.owner i ≠ q) (hq : q ∈ P)
    (hxy : x ≠ y) (hxi : x ∈ r i) (hyi : y ∈ r i)
    (hxq : x ∈ KAO.r q) (hyq : y ∈ KAO.r q)
    (tx : Third x (KAO.owner i) q a) (hj : j ∈ K) (hja : KAO.owner j = a)
    (hxj : x ∈ r j) (hzj : z ∈ r j) (hxz : x ≠ z) :
    ∃ k ∈ K, KAO.owner k = q ∧ y ∈ r k ∧ z ∈ r k := by
  have hp := (child hi).1
  have hxp := h.childSub hi hxi
  have hyp := h.childSub hi hyi
  have hyj : y ∉ r j := fun hyj =>
    h.noTwo hi hj (fun f => tx.ap (hja.symm.trans f.symm)) hxy hxi hyi hxj hyj
  have hyz : y ≠ z := fun f => hyj (f.symm ▸ hzj)
  have hza : z ∈ KAO.r a := hja ▸ h.childSub hj hzj
  obtain ⟨b,ty⟩ := third hp hq hpq hyp hyq
  have only : ∀ k ∈ I, x ∈ r k → y ∉ r k → z ∉ r k → k ∈ K ∧ KAO.owner k = q := by
    intro k hk hxk hyk hzk
    rcases h.remaining tx hi rfl hxi hyi hyq hk hxk hyk with e|⟨hk,e|e⟩
    · rw [e,h.parent tx.ha] at hzk
      exact (hzk hza).elim
    · exact ⟨hk,e⟩
    · have f := h.eqchild hk hj (e.trans hja.symm) hxk hxj
      exact (hzk (f.symm ▸ hzj)).elim
  obtain ⟨k,hk,hxk,hyk,hzk⟩ :=
    h.witness (inside hp hxp) (inside hp hyp) (inside tx.ha hza) hxy hxz hyz only
  have alt := thirds hp hq hpq hxp hxq hyp hyq tx ty
  rcases h.remaining ty hi rfl hyi hxi hxq hk hyk hxk with e|⟨hk,e|e⟩
  · rw [e,h.parent ty.ha] at hxk hzk
    rcases alt with he|hd
    · exact (hxk (he ▸ tx.hxa)).elim
    · exact (disjoint_left.mp hd hza hzk).elim
  · exact ⟨k,hk,e,hyk,hzk⟩
  · rcases alt with he|hd
    · have f := h.eqchild hk hj (e.trans (hja.trans he).symm) hzk hzj
      exact (hxk (f.symm ▸ hxj)).elim
    · exact (disjoint_left.mp hd hza (e ▸ h.childSub hk hzk)).elim


/- An editable child contains at least three points. Applying transfer
   in the reverse direction would put two of them in a second common
   child, contradicting noTwo. -/
lemma noDouble (h : Laws r) (hp : p ∈ P) (hq : q ∈ P) (hne : p ≠ q)
    (hxy : x ≠ y) (hx : x ∈ KAO.r q) (hy : y ∈ KAO.r q) :
    ¬ share r p x y := by
  rintro ⟨i,him,hxi,hyi⟩
  obtain ⟨hi,hip,hsize⟩ := mem_filter.mp him
  have hxp := h.childSub hi hxi
  have hipq' : KAO.owner i ≠ q := fun e => hne (hip.symm.trans e)
  obtain ⟨a,tx⟩ := third (child hi).1 hq hipq' hxp hx
  obtain ⟨j,hj,hja,hxj⟩ := h.filled hp tx.ha
    (mem_biUnion.mpr ⟨i,him,hxi⟩) tx.hxa
  have hsj : 1 < (r j).card := by
    rw [h.sizes j hj]
    exact (child hj).2.2.1
  obtain ⟨z,hzj,hzx⟩ := exists_mem_ne hsj x
  obtain ⟨k,hk,hkq,_,hzk⟩ := h.transfer hi hipq' hq hxy hxi hyi hx hy tx hj hja hxj hzj hzx.symm
  have hzq : z ∈ KAO.r q := hkq ▸ h.childSub hk hzk
  have hjq : KAO.owner j ≠ q := fun e => tx.aq (hja.symm.trans e)
  have tx' : Third x (KAO.owner j) q (KAO.owner i) := by
    rw [hja]
    refine ⟨(child hi).1,hxp,tx.ap.symm,hipq',?_⟩
    intro u hu hxu
    rcases tx.choices u hu hxu with e|e|e
    · exact .inr (.inr e)
    · exact .inr (.inl e)
    · exact .inl e
  have hm : 1 < ((r i).erase x).card := by
    rw [card_erase_of_mem hxi,h.sizes i hi]
    omega
  obtain ⟨u,hu,v,hv,huv⟩ := one_lt_card.mp hm
  obtain ⟨hu',hu⟩ := mem_erase.mp hu
  obtain ⟨hv',hv⟩ := mem_erase.mp hv
  obtain ⟨s,hs,hsq,hzs,hus⟩ := h.transfer hj hjq hq hzx.symm hxj hzj hx hzq tx'
    hi rfl hxi hu hu'.symm
  obtain ⟨t,ht,htq,hzt,hvt⟩ := h.transfer hj hjq hq hzx.symm hxj hzj hx hzq tx'
    hi rfl hxi hv hv'.symm
  have he := h.eqchild ht hs (htq.trans hsq.symm) hzt hzs
  exact h.noTwo hi hs (fun f => hipq' (f.trans hsq)) huv hu hv hus (he ▸ hvt)

end OA09Fix
