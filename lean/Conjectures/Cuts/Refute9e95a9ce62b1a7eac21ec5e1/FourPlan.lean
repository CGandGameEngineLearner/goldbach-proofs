import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Propagation
import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.LocalReadings

/- Matching -/
section

/- When the rank bound is tight, every missing gap must occur as
   the extra point of a cut at an assigned broken arm. A clean base
   would consume two slots and leave the bound strict. -/

noncomputable section
open Finset BalancedCuts
open scoped Classical
namespace TapeRigidity.JD04.Matching

variable {f : ℕ → ℕ} {L U V T : Block} {H C Z : Family} {i j p q y : ℕ}

def near (i : ℕ) := base (if i < 56 then i+28 else i-28)

lemma location (bi : i ∈ broken L) (sl : SingleLoss L i)
    (hp : p ∈ par) (lp : p ∈ L) (atp : gap p ∈ row (owner i)) :
    near i = p := by
  have pi := broken_pair bi
  have n : p ≠ owner i := fun e => parentIntact pi sl (e ▸ lp)
  have off : gap p ≠ pivot i :=
    fun e => intact (broken_base bi) ((armUnique.1 _ hp _ (baseP pi) e) ▸ lp)
  have h := ManyLocal.gapPositions _ (own i) p hp n atp
  have low := mem_range.mp (own i)
  have pick {k : ℕ} (pk : k ∈ pairs) (e : gap p = pivot k)
      (idx : (if i < 56 then i+28 else i-28) = k) : near i = p := by
    unfold near
    rw [idx]
    exact armUnique.1 _ (baseP pk) _ hp e.symm
  rcases ManyLocal.pairIndex pi rfl with e|e
  · have b := h.resolve_left (fun f => off (f.trans (congrArg pivot e).symm))
    exact pick (mem_Ico.mpr (by omega)) b (by split <;> omega)
  · have b := h.resolve_right (fun f => off (f.trans (congrArg pivot e).symm))
    exact pick (mem_Ico.mpr (by omega)) b (by split <;> omega)

lemma supplier (su : Set.InjOn owner (↑L : Set ℕ)) (sub : T ⊆ broken L)
    (closed : ∀ i ∈ T, mate i ∈ L → mate i ∈ T)
    (hp : p ∈ par) (lp : p ∈ L) (hi : i ∈ T) (hit : RawHybrid.Hit L i U)
    (a : ManySigned.At L H (gap p) U) :
    ∃ j ∈ T, near j = p ∧ Local (owner j) U ∧ pivot j ∈ U := by
  have bi := sub hi
  have pi := broken_pair bi
  have xi := hit.piv
  obtain ⟨j,pj,sl,cj,loc,e,_⟩ := a
  have xu := restSub _ _ _ (mem_sdiff.mp (show gap p ∈ extra L j U from
    e.symm ▸ mem_singleton_self _)).1
  have bj : j ∈ broken L := mem_inter.mpr ⟨mem_filter.mpr ⟨pj,cj⟩,sl.1⟩
  have atp := location bj sl hp lp (loc.1 xu)
  have route : U ⊆ row (base i) ∨ U ⊆ row (owner i) ∨
      mate i ∈ L ∧ U ⊆ row (owner (mate i)) := by
    rcases hit with ⟨_,_,s|s⟩|⟨lm,_,_,s|s|s,_⟩
    · exact .inl s
    · exact .inr (.inl s)
    · exact .inl s
    · exact .inr (.inl s)
    · exact .inr (.inr ⟨lm,s⟩)
  rcases route with s|s|⟨lm,s⟩
  · exact (untouched (broken_base bi) (loc.2 _ (baseP pi) s).symm sl.1).elim
  · have eq := su (broken_lost bi) sl.1 (loc.2 _ (own i) s)
    subst j
    exact ⟨i,hi,atp,loc,xi⟩
  · have eq := su lm sl.1 (loc.2 _ (own (mate i)) s)
    subst j
    exact ⟨mate i,closed _ hi lm,atp,loc,by rw [pivot_mate pi];exact xi⟩

lemma saturate (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (br : ∀ q ∈ touched L, label f (gap q) ≠ 0)
    (good : ∀ U ∈ C, U ∈ H ∧ Fresh L U)
    (all : ∀ U ∈ C, Controlled L U ∨ ∃ y ∈ RawHybrid.tags f L, FourHybrid.ReadAt f L H y U)
    (tight : (par ∩ L).card + ((broken L).card - 6) < C.card)
    (hp : p ∈ par) (lp : p ∈ L) :
    ∃ U ∈ C, ¬ Controlled L U ∧ ManySigned.At L H (gap p) U := by
  have h : gap p ∈ (par ∩ L).image gap := mem_image_of_mem gap (mem_inter.mpr ⟨hp,lp⟩)
  have ht : gap p ∈ RawHybrid.tags f L := mem_union_left _ h
  by_contra none
  have reduced : C.card ≤ ((RawHybrid.tags f L).erase (gap p)).card + 1 := by
    refine FourHybrid.rankOn g su (erase_subset _ _) good ?_
    intro U hu
    by_cases c : Controlled L U
    · exact .inl c
    obtain ⟨x,hx,r⟩ := (all U hu).resolve_left c
    by_cases e : x = gap p
    · subst x
      rw [FourHybrid.ReadAt,ite_eq_right (FourHybrid.brightTag br h)] at r
      rcases r with a|⟨q,a,_⟩
      · exact (none ⟨U,hu,c,a⟩).elim
      · exact (tight.not_ge (FourHybrid.pairRank g su br good all (good _ hu).1 a)).elim
    · exact .inr ⟨x,mem_erase.mpr ⟨e,hx⟩,r⟩
  rw [card_erase_add_one ht] at reduced
  exact tight.not_ge (reduced.trans (RawHybrid.tagBound g))

def Supplies (L T : Block) (H : Family) (p : ℕ) :=
  ∃ i ∈ T, near i = p ∧ ∃ U ∈ H, Fresh L U ∧ ¬ Controlled L U ∧
    ManySigned.At L H (gap p) U ∧ Local (owner i) U ∧ pivot i ∈ U

lemma matched (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (br : ∀ q ∈ touched L, label f (gap q) ≠ 0) (sub : T ⊆ broken L)
    (singles : ∀ i ∈ T, mate i ∉ L → ∃ U ∈ H, Fresh L U ∧ AttackLocal i U)
    (closed : ∀ i ∈ T, mate i ∈ L → mate i ∈ T)
    (tight : (par ∩ L).card + ((broken L).card - 6) < T.card + Z.card)
    (extra : ∀ W ∈ Z, W ∈ H ∧ Fresh L W ∧ (∀ q ∈ par, ¬ W ⊆ row q) ∧ Controlled L W)
    (hp : p ∈ par) (lp : p ∈ L) : Supplies L T H p := by
  obtain ⟨D,hD,inj⟩ := RawHybrid.assign g su sub singles
  let C := T.image D ∪ Z
  have disj : Disjoint (T.image D) Z := by
    apply disjoint_left.mpr
    intro U hu zu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    obtain ⟨q,hq,s⟩ := (hD _ hi).2.host (sub hi)
    exact (extra _ zu).2.2.1 q hq s
  have size : C.card = T.card + Z.card := by
    rw [show C = T.image D ∪ Z from rfl,card_union_of_disjoint disj,card_image_of_injOn inj]
  have good : ∀ U ∈ C, U ∈ H ∧ Fresh L U := by
    intro U hu
    rcases mem_union.mp hu with h|h
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact ⟨(hD _ hi).1,(hD _ hi).2.fresh⟩
    · exact ⟨(extra _ h).1,(extra _ h).2.1⟩
  have all : ∀ U ∈ C, Controlled L U ∨ ∃ y ∈ RawHybrid.tags f L, FourHybrid.ReadAt f L H y U := by
    intro U hu
    rcases mem_union.mp hu with h|h
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact FourHybrid.outcome g su br (sub hi) (hD _ hi).1 (hD _ hi).2
    · exact .inl (extra _ h).2.2.2
  rw [← size] at tight
  obtain ⟨U,hu,n,a⟩ := saturate g su br good all tight hp lp
  have ih := (mem_union.mp hu).resolve_right (fun h => n (extra _ h).2.2.2)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ih
  obtain ⟨j,hj,e,l,x⟩ := supplier su sub closed hp lp hi (hD _ hi).2 a
  exact ⟨j,hj,e,D i,(hD _ hi).1,(hD _ hi).2.fresh,n,a,l,x⟩

theorem regular (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (br : ∀ q ∈ touched L, label f (gap q) ≠ 0) (sub : T ⊆ broken L)
    (singles : ∀ i ∈ T, mate i ∉ L → ∃ U ∈ H, Fresh L U ∧ AttackLocal i U)
    (closed : ∀ i ∈ T, mate i ∈ L → mate i ∈ T)
    (tight : (par ∩ L).card + ((broken L).card - 6) < T.card)
    (hp : p ∈ par) (lp : p ∈ L) : Supplies L T H p := by
  exact matched (Z := ∅) g su br sub singles closed (by simpa using tight) (by simp) hp lp

theorem withWide {W : Block} (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (br : ∀ q ∈ touched L, label f (gap q) ≠ 0) (sub : T ⊆ broken L)
    (singles : ∀ i ∈ T, mate i ∉ L → ∃ U ∈ H, Fresh L U ∧ AttackLocal i U)
    (closed : ∀ i ∈ T, mate i ∈ L → mate i ∈ T)
    (tight : (par ∩ L).card + ((broken L).card - 6) ≤ T.card)
    (w : W ∈ H) (nw : Fresh L W) (wide : ∀ q ∈ par, ¬ W ⊆ row q) (ctrl : Controlled L W)
    (hp : p ∈ par) (lp : p ∈ L) : Supplies L T H p := by
  refine matched (Z := {W}) g su br sub singles closed (by simpa using tight) ?_ hp lp
  intro U hu
  obtain rfl := mem_singleton.mp hu
  exact ⟨w,nw,wide,ctrl⟩

def other (i : ℕ) := if i < 56 then i+28 else i-28

lemma otherData (pi : i ∈ pairs) :
    other i ∈ pairs ∧ owner (other i) = owner i ∧ other i ≠ i := by
  obtain ⟨lo,hi⟩ := mem_Ico.mp pi
  unfold other owner
  rw [pairs,mem_Ico]
  split <;> omega

lemma otherKept (su : Set.InjOn owner (↑L : Set ℕ)) (bi : i ∈ broken L) :
    other i ∉ L := by
  obtain ⟨_,ownEq,n⟩ := otherData (broken_pair bi)
  exact fun h => n (su h (broken_lost bi) ownEq)

lemma split (pi : i ∈ pairs) (e : near i = p)
    (a : ManySigned.At L H (gap p) U) (loc : Local (owner i) U) :
    U ∩ row (other i) = {gap p} ∧ ¬ U ⊆ row (other i) := by
  obtain ⟨j,_,_,_,lj,_,_,k,hk,_,uk,nu⟩ := a
  obtain ⟨po,oi,_⟩ := otherData pi
  have o : other i ∈ below (owner j) := by
    rw [loc.2 _ (own j) lj.1,← oi]
    exact child (pair_kid po)
  have ep : pivot (other i) = gap p := congrArg gap e
  have h : gap p ∈ row (other i) := ep ▸ (in_pair po).1
  have d := child_unique hk o (weak_at_point uk).2 h
  subst k
  exact ⟨uk,nu⟩

lemma omitTip (pi : i ∈ pairs) (e : near i = p)
    (a : ManySigned.At L H (gap p) U) (loc : Local (owner i) U) :
    tip (other i) ∉ U := by
  intro hy
  have po := (otherData pi).1
  have h := mem_inter.mpr ⟨hy,(in_pair po).2⟩
  rw [(split pi e a loc).1] at h
  have hp : p ∈ par := e ▸ baseP po
  exact gap_tip hp po (mem_singleton.mp h).symm

end TapeRigidity.JD04.Matching
end

end

/- Reg -/
section

/- A missing local replacement forces a cut in the mate's owner
   whenever this owner remains. If its loss is regular, that cut is
   controlled and occupies the free position in the rank bound. -/

noncomputable section
open Finset BalancedCuts
open scoped Classical
namespace TapeRigidity.JD04.Reg

variable {f : ℕ → ℕ} {L U V T W : Block} {H : Family} {i j p q : ℕ}

lemma mateCut (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (bi : i ∈ broken L) (mi : mate i ∉ L) (qn : owner (mate i) ∉ L)
    (noLocal : ¬ ∃ U ∈ H, Fresh L U ∧ AttackLocal i U) :
    ∃ U ∈ H, Fresh L U ∧ Local (owner (mate i)) U ∧ row (mate i) ⊆ U := by
  have pi := broken_pair bi
  have li := broken_lost bi
  have cp := broken_base bi
  have ok : Eligible H L i :=
    ⟨pi,li,g.ret _ (par_rows (baseP pi)) (intact cp),
      g.ret _ (par_rows (own _)) (parentIntact pi (singleOfInj su li)),
      g.ret _ (par_rows (own _)) qn⟩
  obtain ⟨U,u,ca,_⟩ := zCandidate_for g su ok false
  have loc : Local (owner (mate i)) U := by
    rcases ca.sites pi with s|b|p|q
    · have ub : U ⊆ row (base i) := s.trans (singleton_subset_iff.mpr (memberGap (baseP pi)))
      exact (noLocal ⟨U,u,ca.1,ca.2.1,.inl ub⟩).elim
    · exact (noLocal ⟨U,u,ca.1,ca.2.1,.inl b.1⟩).elim
    · exact (noLocal ⟨U,u,ca.1,ca.2.1,.inr p.1⟩).elim
    · exact q
  exact ⟨U,u,ca.1,loc,zMateRow g su pi cp mi u ca loc⟩

lemma extra (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (br : ∀ p ∈ touched L, label f (gap p) ≠ 0)
    (bi : i ∈ broken L) (mi : mate i ∉ L) (qn : owner (mate i) ∉ L)
    (qr : ∀ j ∈ L, owner j = owner (mate i) → j ∈ broken L)
    (noLocal : ¬ ∃ U ∈ H, Fresh L U ∧ AttackLocal i U) :
    ∃ U ∈ H, Fresh L U ∧ Local (owner (mate i)) U ∧ Controlled L U := by
  obtain ⟨U,u,nu,loc,sub⟩ := mateCut g su bi mi qn noLocal
  have pi := broken_pair bi
  have pm := mateP pi
  have cm : base (mate i) ∈ clean L := by rw [sameBase pi];exact broken_base bi
  refine ⟨U,u,nu,loc,?_⟩
  exact ManyLocal.mateCase g su br pm cm qn
    (fun _ l e => ⟨broken_pair (qr _ l e),broken_base (qr _ l e)⟩)
    (fun l => (mi l).elim) u loc (sub (in_pair pm).1)

lemma noWide (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (br : ∀ p ∈ touched L, label f (gap p) ≠ 0)
    (bi : i ∈ broken L) (mi : mate i ∉ L) (qn : owner (mate i) ∉ L)
    (qr : ∀ j ∈ L, owner j = owner (mate i) → j ∈ broken L)
    (noLocal : ¬ ∃ U ∈ H, Fresh L U ∧ AttackLocal i U)
    (w : W ∈ H) (nw : Fresh L W) (wide : ∀ p ∈ par, ¬ W ⊆ row p) (ctrl : Controlled L W) :
    False := by
  obtain ⟨U,u,nu,loc,c⟩ := extra g su br bi mi qn qr noLocal
  have eq := uniqueControlled g w u nw nu ctrl c
  exact wide _ (own _) (eq.symm ▸ loc.1)

lemma unique (g : State f L H)
    (u : U ∈ H) (nu : Fresh L U) (lu : Local p U) (cu : Controlled L U)
    (v : V ∈ H) (nv : Fresh L V) (lv : Local q V) (cv : Controlled L V)
    (hp : p ∈ par) : p = q :=
  lv.2 _ hp ((uniqueControlled g u v nu nv cu cv) ▸ lu.1)

def exceptions (L : Block) := (L \ par) \ broken L

lemma budget (L : Block) :
    (exceptions L).card + (broken L).card + (par ∩ L).card = L.card := by
  have sub : broken L ⊆ L \ par := by
    intro i bi
    refine mem_sdiff.mpr ⟨broken_lost bi,?_⟩
    intro hp
    exact Nat.not_le_of_lt (mem_range.mp hp) (mem_Ico.mp (broken_pair bi)).1
  rw [exceptions,card_sdiff_add_card_eq_card sub,inter_comm par L,card_sdiff_add_card_inter]

lemma atMostOne (g : State f L H) (many : 3 ≤ (par ∩ L).card) : (exceptions L).card ≤ 1 := by
  obtain ⟨_,_,_,_,_,b⟩ := manySplit g (by omega)
  have := budget L
  have := g.ten
  omega

lemma normal (qn : q ∉ L) (n : q ∉ touched (exceptions L)) :
    ∀ j ∈ L, owner j = q → j ∈ broken L := by
  intro j lj e
  have np : j ∉ par := fun h => qn (((own_par h).symm.trans e) ▸ lj)
  by_contra nb
  exact n (mem_image.mpr ⟨j,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨lj,np⟩,nb⟩,e⟩)

lemma regularOwner (g : State f L H) (many : 3 ≤ (par ∩ L).card)
    (qn : q ∉ L) (ln : p ∉ L) (pq : p ≠ q) :
    (∀ j ∈ L, owner j = q → j ∈ broken L) ∨
      (∀ j ∈ L, owner j = p → j ∈ broken L) := by
  by_cases h : q ∈ touched (exceptions L)
  · have small : (touched (exceptions L)).card ≤ 1 := card_image_le.trans (atMostOne g many)
    exact .inr (normal ln (fun a => pq (card_le_one.mp small _ a _ h)))
  · exact .inl (normal qn h)

lemma host (sub : T ⊆ broken L) (closed : ∀ i ∈ T, mate i ∈ L → mate i ∈ T)
    (hi : i ∈ T) (a : RawHybrid.Hit L i U) (l : Local q U) :
    ∃ j ∈ T, base j = q ∨ owner j = q := by
  have pi := broken_pair (sub hi)
  rcases a with ⟨_,_,h|h⟩|⟨lm,_,_,h|h|h,_⟩
  · exact ⟨i,hi,.inl (l.2 _ (baseP pi) h)⟩
  · exact ⟨i,hi,.inr (l.2 _ (own _) h)⟩
  · exact ⟨i,hi,.inl (l.2 _ (baseP pi) h)⟩
  · exact ⟨i,hi,.inr (l.2 _ (own _) h)⟩
  · exact ⟨mate i,closed _ hi lm,.inr (l.2 _ (own _) h)⟩

lemma saturation (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (br : ∀ p ∈ touched L, label f (gap p) ≠ 0) (sub : T ⊆ broken L)
    (singles : ∀ i ∈ T, mate i ∉ L → ∃ U ∈ H, Fresh L U ∧ AttackLocal i U)
    (closed : ∀ i ∈ T, mate i ∈ L → mate i ∈ T)
    (tight : (par ∩ L).card + ((broken L).card - 6) < T.card)
    (w : W ∈ H) (nw : Fresh L W) (lw : Local q W) (ctrl : Controlled L W) :
    ∃ j ∈ T, base j = q ∨ owner j = q := by
  obtain ⟨D,hD,inj⟩ := RawHybrid.assign g su sub singles
  by_cases h : W ∈ T.image D
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact host sub closed hi (hD _ hi).2 lw
  have r : (insert W (T.image D)).card ≤ (par ∩ L).card + 1 + ((broken L).card - 6) := by
    apply FourHybrid.rank g su
    · intro U hu
      rcases mem_insert.mp hu with rfl|m
      · exact ⟨w,nw⟩
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp m
        exact ⟨(hD _ hi).1,(hD _ hi).2.fresh⟩
    · intro U hu
      rcases mem_insert.mp hu with rfl|m
      · exact .inl ctrl
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp m
        exact FourHybrid.outcome g su br (sub hi) (hD _ hi).1 (hD _ hi).2
  rw [card_insert_of_notMem h,card_image_of_injOn inj] at r
  omega

end TapeRigidity.JD04.Reg
end

end

/- WitnessNet -/
section

noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04

namespace Wide
variable {f : ℕ → ℕ} {L K J U V : Block} {H : Family} {p q r i j k x y t : ℕ}


set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
lemma checkedLinks : ∀ x ∈ pts, (sources x).all (fun i =>
    decide (175 ≤ i) || (bitrow i).testBit x) = true := by decide +kernel

lemma source_row (xd : x ∈ pts) (s : i ∈ sources x) (h : i < 175) : x ∈ row i := by
  have e := List.all_eq_true.mp (checkedLinks x xd) _ s
  exact asRow.mpr ((Bool.or_eq_true _ _).mp e |>.resolve_left
    (fun e => h.not_ge (of_decide_eq_true e)))

def OnSide (L X : Block) := ∀ x ∈ X, Support L x X

lemma faceSide (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (u : U ∈ H) (wide : ∀ s ∈ par, ¬ U ⊆ row s) :
    OnSide L U ∧ OnSide L (pts \ U) := by
  constructor
  · intro x hx
    have xd := mem_powerset.mp (g.dom u) hx
    simpa only [face,ite_eq_left hx] using support g su u wide xd
  · intro x hx
    obtain ⟨xd,n⟩ := mem_sdiff.mp hx
    simpa only [face,ite_eq_right n] using support g su u wide xd

structure OptionAt (L X : Block) (k x i : ℕ) : Prop where
  size : i < 259
  source : i ∈ sources x
  valid : (live missing i).testBit k = true
  inside : ∀ t ∈ targets i, t ∈ X
  regular : i < 175 → i ∈ carrierRows L ∧ x ∈ row i
  special : 175 ≤ i → i < 203 → ∃ p ∈ par ∩ L, x = gap p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
lemma cornerBound : ∀ j ∈ range 56, (cornerBody j).all (fun t => decide (t < 171)) = true := by
  decide +kernel

lemma Lane.option (h : Lane L k) (xu : x ∈ U) (cover : Support L x U) : ∃ i, OptionAt L U k x i := by
  rcases cover with ⟨p,hp,rfl⟩ | ⟨p,i,a,xi,s⟩ | ⟨e,m,xe,se,n⟩
  · have mp := (mem_inter.mp hp).1
    have lt : p < 28 := mem_range.mp mp
    refine ⟨175+p,by omega,checkGaps _ mp,(h.liveGap mp).mpr hp,?_,by omega,
      fun _ _ => ⟨p,hp,rfl⟩⟩
    rw [gap_targets mp]
    intro t ht
    have et := List.mem_singleton.mp ht
    subst t
    exact xu
  · have r : i < 175 := mem_range.mp a.index
    refine ⟨i,by omega,checkRows i a.index x xi,(h.live i a.index).mpr a.carrier,?_,
      fun _ => ⟨a.carrier,xi⟩,by omega⟩
    intro t ht
    apply s
    rw [← row_targets a.index]
    exact List.mem_toFinset.mpr ht
  · obtain ⟨j,hj,jo,jb,cert⟩ := hasCorner m
    obtain ⟨xd,xb⟩ := bits_mem.mp xe
    rw [← jo,from_bits] at xb
    obtain ⟨src,v⟩ := cert x xb
    refine ⟨203+j,by omega,src,?_,?_,by omega,by omega⟩
    · rw [Wide.live,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
        Nat.add_sub_cancel_left,h.neg,joinAt]
      rintro ⟨p,hp,b⟩
      have hp' := v p hp
      exact n p hp'.1 hp'.2 (mem_inter.mp ((h.code _ hp'.1).mp b)).2
    · rw [targets,ite_eq_right (by omega),ite_eq_right (by omega),Nat.add_sub_cancel_left]
      intro t ht
      apply se
      apply bits_mem.mpr
      refine ⟨?_,?_⟩
      · exact mem_range.mpr (of_decide_eq_true (List.all_eq_true.mp
          (cornerBound j (mem_range.mpr hj)) t ht))
      · rwa [← jb,from_bits]

end Wide

end TapeRigidity.JD04
end

end

/- NetSound -/
section

/- A rejected point has no possible support on its side. A forced row
   has a point with only one possible support on the opposite side.
   These implications are sound at each bit position, independently
   of the number of propagation rounds. -/

noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04

namespace Wide
variable {f : ℕ → ℕ} {L K J U V : Block} {H : Family} {p q r i j k x y t : ℕ}

variable {X : Block} {F : ℕ → ℕ} {a b n : ℕ}

def Clear (k : ℕ) (F : ℕ → ℕ) (X : Block) : Prop :=
  ∀ x ∈ X, ¬ (F x).testBit k = true

lemma OptionAt.allowed (h : Lane L k) (opt : OptionAt L X k x i)
    (clear : Clear k F X) : (Wide.allowed missing F i).testBit k = true := by
  rw [Wide.allowed,Nat.testBit_and,Bool.and_eq_true,h.neg,joinAt]
  refine ⟨opt.valid,?_⟩
  rintro ⟨t,ht,e⟩
  exact clear t (opt.inside t ht) e

lemma Clear.firstStep (h : Lane L k) (onX : OnSide L X) (clear : Clear k F X) :
    Clear k (rejected missing F) X := by
  intro x hx b
  obtain ⟨i,t⟩ := h.option hx (onX x hx)
  rw [rejected,h.neg,joinAt] at b
  exact b ⟨i,t.source,t.allowed h clear⟩

lemma Clear.fromSeed (h : Lane L k) (sa : X ⊆ pts) (da : Disjoint (bits a) X) :
    Clear k (spread a) X := by
  intro x hx mask
  exact disjoint_left.mp da (bits_mem.mpr ⟨sa hx,(h.positive _ _).mp mask⟩) hx

lemma Clear.whole (h : Lane L k) (onX : OnSide L X) (onY : OnSide L (pts \ X))
    (pos : bits a ⊆ X) (clear : Clear k F X) (hi : i ∈ rows)
    (en : (compel missing a F i).testBit k = true) : row i ⊆ pts \ X := by
  rw [compel,Nat.testBit_and,Bool.and_eq_true,joinAt] at en
  obtain ⟨elig,t,ti,r⟩ := en
  rw [Nat.testBit_and,Bool.and_eq_true,h.neg] at r
  have td := rowSub hi (show t ∈ row i from List.mem_toFinset.mpr ti)
  have ty := mem_sdiff.mpr ⟨td,fun tx => clear.firstStep h onX t tx r.1⟩
  obtain ⟨j,q⟩ := h.option ty (onY t ty)
  have sa : Disjoint (bits a) (pts \ X) :=
    disjoint_left.mpr fun _ s z => (mem_sdiff.mp z).2 (pos s)
  have ej := q.allowed h (Clear.fromSeed h sdiff_subset sa)
  have eq : i = j := by
    by_contra ne
    exact r.2 (clashAt (checkRows i hi t (List.mem_toFinset.mpr ti)) q.source ne elig ej)
  subst j
  rw [← row_targets hi]
  exact fun _ m => q.inside _ (List.mem_toFinset.mp m)

lemma Clear.nextStep (h : Lane L k) (sx : X ⊆ pts) (onX : OnSide L X)
    (onY : OnSide L (pts \ X)) (pos : bits a ⊆ X) (clear : Clear k F X) :
    Clear k (step missing a F) X := by
  intro x hx e
  rw [step,Nat.testBit_or,Bool.or_eq_true,joinAt] at e
  rcases e with m | ⟨i,s,t⟩
  · exact clear.firstStep h onX _ hx m
  by_cases gi : i < 175
  · rw [ordinary,ite_eq_left gi] at t
    exact (mem_sdiff.mp (clear.whole h onX onY pos (mem_range.mpr gi) t
      (source_row (sx hx) s gi))).2 hx
  · simp [ordinary,gi] at t

lemma propagation (h : Lane L k) (sx : X ⊆ pts) (onX : OnSide L X)
    (onY : OnSide L (pts \ X)) (pos : bits a ⊆ X) (neg : bits b ⊆ pts \ X) (n : ℕ) :
    Clear k (pass missing a b n) X := by
  induction n with
  | zero =>
    rw [pass]
    exact Clear.fromSeed h sx (disjoint_left.mpr fun _ s t => (mem_sdiff.mp (neg s)).2 t)
  | succ n ih =>
    rw [pass]
    exact ih.nextStep h sx onX onY pos

def possible (k : ℕ) (F : ℕ → ℕ) : Block :=
  rows.filter fun i => (allowed missing F i).testBit k = true

lemma errors_disjoint (good : ¬ (errors missing F).testBit k = true) :
    Set.PairwiseDisjoint (↑(possible k F) : Set ℕ) row := by
  intro i hi j hj n
  obtain ⟨ri,ei⟩ := mem_filter.mp hi
  obtain ⟨rj,ej⟩ := mem_filter.mp hj
  apply disjoint_left.mpr
  intro x xi xj
  apply good
  rw [errors,Nat.testBit_or,Bool.or_eq_true,joinAt]
  left
  refine ⟨x,List.mem_range.mpr (mem_range.mp (rowSub ri xi)),?_⟩
  exact clashAt (checkRows _ ri _ xi) (checkRows _ rj _ xj) n
    (by rw [ordinary,ite_eq_left (show i < 175 from mem_range.mp ri)];exact ei)
    (by rw [ordinary,ite_eq_left (show j < 175 from mem_range.mp rj)];exact ej)

lemma errors_cover (h : Lane L k) (onX : OnSide L X) (clear : Clear k F X)
    (good : ¬ (errors missing F).testBit k = true) :
    ∀ x ∈ X, (∃ p ∈ par ∩ L, x = gap p) ∨
      ∃ i ∈ possible k F, i ∈ carrierRows L ∧ x ∈ row i ∧ row i ⊆ X := by
  intro x hx
  obtain ⟨i,q⟩ := h.option hx (onX x hx)
  have alive := q.allowed h clear
  by_cases a : i < 175
  · obtain ⟨c,xi⟩ := q.regular a
    have ri : i ∈ rows := mem_range.mpr a
    right
    refine ⟨i,mem_filter.mpr ⟨ri,alive⟩,c,xi,?_⟩
    rw [← row_targets ri]
    exact fun _ m => q.inside _ (List.mem_toFinset.mp m)
  by_cases b : i < 203
  · exact .inl (q.special (le_of_not_gt a) b)
  exfalso
  apply good
  rw [errors,Nat.testBit_or,Bool.or_eq_true]
  right
  rw [joinAt]
  have := q.size
  refine ⟨i-203,List.mem_range.mpr (by omega),?_⟩
  rw [show 203 + (i-203) = i by omega]
  exact alive

end Wide

end TapeRigidity.JD04
end

end

/- NetDecomp -/
section

noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04


namespace Wide
variable {f : ℕ → ℕ} {L K J U V : Block} {H : Family} {p q r i j k x y t : ℕ}

variable {a b : ℕ} {X : Block} {s : Bool}

lemma opposite (d : U ⊆ pts) : pts \ (pts \ U) = U := by
  ext x
  simp only [mem_sdiff]
  exact ⟨fun ⟨h,q⟩ => by_contra fun n => q ⟨h,n⟩, fun h => ⟨d h,fun n => n.2 h⟩⟩

lemma side_data (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (u : U ∈ H) (wide : ∀ q ∈ par, ¬ U ⊆ row q)
    (side : X = U ∨ X = pts \ U) :
    X ⊆ pts ∧ OnSide L X ∧ OnSide L (pts \ X) := by
  obtain ⟨a,b⟩ := faceSide g su u wide
  have d := mem_powerset.mp (g.dom u)
  rcases side with rfl|rfl
  · exact ⟨d,a,b⟩
  · exact ⟨sdiff_subset,b,by rw [opposite d];exact a⟩

lemma face_eq (U : Block) (x : ℕ) : face pts U x = U ∨ face pts U x = pts \ U := by
  unfold face
  split
  · exact .inl rfl
  · exact .inr rfl

structure Tagged (L : Block) (H : Family) (i : ℕ) (s : Bool) (U : Block) : Prop where
  mem : U ∈ H
  fresh : Fresh L U
  wide : ∀ q ∈ par, ¬ U ⊆ row q
  pos : bits (anchor i s) ⊆ face pts U (pivot i)
  neg : bits (nega i s) ⊆ pts \ face pts U (pivot i)

def ban (i : ℕ) (s : Bool) := pass missing (anchor i s) (nega i s) 4

lemma Tagged.clear (c : Tagged L H i s U) (g : State f L H)
    (su : Set.InjOn owner (↑L : Set ℕ)) (h : Lane L k) :
    Clear k (ban i s) (face pts U (pivot i)) := by
  obtain ⟨d,e,b⟩ := side_data g su c.mem c.wide (face_eq U (pivot i))
  exact propagation h d e b c.pos c.neg 4

lemma Tagged.decomp (c : Tagged L H i s U) (g : State f L H)
    (su : Set.InjOn owner (↑L : Set ℕ)) (h : Lane L k)
    (good : ¬ (risk missing i s).testBit k = true) :
    ∃ J T, Decomp L U J T := by
  have side := face_eq U (pivot i)
  obtain ⟨_,e,_⟩ := side_data g su c.mem c.wide side
  exact makeDecomp side (errors_disjoint good) (errors_cover h e (c.clear g su h) good)

lemma Tagged.controlled (c : Tagged L H i s U) (g : State f L H)
    (su : Set.InjOn owner (↑L : Set ℕ)) (br : ∀ p ∈ touched L, label f (gap p) ≠ 0)
    (m : (par ∩ L).card ≤ 3) (h : Lane L k)
    (good : ¬ (risk missing i s).testBit k = true) : Controlled L U := by
  obtain ⟨_,_,d⟩ := c.decomp g su h good
  exact d.controlled g su br c.mem m

end Wide

end TapeRigidity.JD04
end

end

/- Failures -/
section

noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04


namespace Wide
variable {f : ℕ → ℕ} {L K J U V : Block} {H : Family} {p q r i j k x y t : ℕ}

def Miss (L : Block) (H : Family) (i : ℕ) :=
  i ∈ broken L ∧ mate i ∉ L ∧ ¬ ∃ U ∈ H, Fresh L U ∧ AttackLocal i U

def failures (L : Block) (H : Family) := (broken L).filter (Miss L H)

def FreeWide (L : Block) (H : Family) :=
  ∃ U ∈ H, Fresh L U ∧ (∀ p ∈ par, ¬ U ⊆ row p) ∧ Controlled L U

lemma mem_failures : i ∈ failures L H ↔ Miss L H i :=
  ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨h.1,h⟩⟩

lemma failures_sub : failures L H ⊆ broken L := filter_subset _ _

lemma local_of_rest (i : ℕ) (h : i ∈ broken L \ failures L H) (m : mate i ∉ L) :
    ∃ U ∈ H, Fresh L U ∧ AttackLocal i U := by
  obtain ⟨hi,n⟩ := mem_sdiff.mp h
  exact by_contra fun bad => n (mem_failures.mpr ⟨hi,m,bad⟩)

lemma count_failures (g : State f L H) (lo : 2 ≤ (par ∩ L).card) :
    5 ≤ (par ∩ L).card + (failures L H).card ∧
    (FreeWide L H → 6 ≤ (par ∩ L).card + (failures L H).card) := by
  obtain ⟨_,su,_,br,_,many⟩ := manySplit g lo
  have z := card_le_card (failures_sub (H := H) (L := L))
  have k := card_sdiff_of_subset (failures_sub (H := H) (L := L))
  have a := FourHybrid.bound g su br sdiff_subset (local_of_rest (L := L) (H := H))
  refine ⟨by omega,?_⟩
  rintro ⟨W,w,n,r,c⟩
  have b := FourHybrid.boundWide g su br sdiff_subset (local_of_rest (L := L) (H := H)) w n r c
  omega

lemma Miss.keep (a : Miss L H i) (su : Set.InjOn owner (↑L : Set ℕ)) :
    base i ∉ L ∧ owner i ∉ L :=
  ⟨goodOwner (broken_base a.1),parentIntact (broken_pair a.1) (singleOfInj su (broken_lost a.1))⟩

lemma Miss.tags (a : Miss L H i) (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ)) :
    ∃ U V, Tagged L H i false U ∧ Tagged L H i true V ∧ U ≠ V := by
  have pi := broken_pair a.1
  have li := broken_lost a.1
  obtain ⟨kb,kp⟩ := a.keep su
  obtain ⟨U,u,V,v,W,_,c,d,_,t⟩ := (attack_minima g pi li kb kp a.2.1).resolve_left a.2.2
  obtain ⟨wu,pu,nu⟩ := carrier_seed (s:=false) pi li kb kp c
  obtain ⟨wv,pv,nv⟩ := carrier_seed (s:=true) pi li kb kp d
  exact ⟨U,V,⟨u,c.1,wu,pu,nu⟩,⟨v,d.1,wv,pv,nv⟩,t.1⟩

lemma Miss.separate (a : Miss L H i) (b : Miss L H j)
    (su : Set.InjOn owner (↑L : Set ℕ)) (ne : i ≠ j) :
    owner i ≠ owner j ∧ owner i ≠ base j ∧ base i ≠ owner j ∧ base i ≠ base j := by
  refine ⟨fun eq => ne (su (broken_lost a.1) (broken_lost b.1) eq),
    fun eq => untouched (broken_base b.1) eq (broken_lost a.1),
    fun eq => untouched (broken_base a.1) eq.symm (broken_lost b.1),?_⟩
  intro eq
  have pi := broken_pair a.1
  have pj := broken_pair b.1
  have e : j = mate i := by
    exact (armOptions pi pj eq.symm).resolve_left ne.symm
  exact a.2.1 (e ▸ broken_lost b.1)

end Wide

end TapeRigidity.JD04
end

end

/- GapRank -/
section

/- With four missing parents, complementary pairs of gaps have opposite
   totals. Fix any one of the four parents. Only the three pairs containing
   it need representatives. Any further cut consumes the single extra
   position in the rank bound. -/

noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04

variable {f : ℕ → ℕ} {L J K U V T W Q : Block} {H C Z : Family} {p q : ℕ}

def ShortControl (L U : Block) :=
  ∃ B : Block, B ⊆ kids ∧ B.card ≤ 60 ∧ toll B ≤ 38 ∧
    ∀ d : Signal, Guard L B d → ∑ x ∈ U, d x = 0

lemma ShortControl.controlled (a : ShortControl L U) : Controlled L U := by
  obtain ⟨B,h,c,t,e⟩ := a
  exact ⟨B,h,c,by omega,e⟩

def GapZero (L U : Block) :=
  ∀ d : Signal, Guard L (wideKids L) d → ∑ x ∈ U, d x = 0

def GapPair (L U : Block) (p q : ℕ) :=
  ∀ d : Signal, Guard L (wideKids L) d →
    SignedEq (∑ x ∈ U, d x) (d (gap p) + d (gap q))

def Tracked (L : Block) (p : ℕ) (Q U : Block) :=
  ShortControl L U ∨ GapZero L U ∨ ∃ q ∈ Q, GapPair L U p q

lemma Decomp.gapZero (a : Decomp L U J T) (su : Set.InjOn owner (↑L : Set ℕ))
    (dom : U ⊆ pts) (e : T = ∅ ∨ T = par ∩ L) : GapZero L U := by
  intro d gd
  apply (a.sign su dom gd).zero
  rcases e with e|e
  · rw [e,sum_empty]
  · rw [e,signal_gap_total su gd]

lemma Decomp.gapPair (a : Decomp L U J T) (su : Set.InjOn owner (↑L : Set ℕ))
    (dom : U ⊆ pts) (ne : p ≠ q)
    (e : T = {p,q} ∨ ((par ∩ L) \ T) = {p,q}) : GapPair L U p q := by
  intro d gd
  apply (a.sign su dom gd).trans
  rcases e with e|e
  · exact .inl (by rw [e,sum_pair ne])
  · have b := sum_sdiff_eq_sub (f := fun r => d (gap r)) a.gaps
    rw [e,sum_pair ne,signal_gap_total su gd,zero_sub] at b
    exact .inr (by rw [b,neg_neg])

lemma pair_through (sub : T ⊆ W) (m : W.card = 4) (t : T.card = 2)
    (hp : p ∈ W) : ∃ q ∈ W.erase p, T = {p,q} ∨ W \ T = {p,q} := by
  have step (B : Block) (s : B ⊆ W) (pb : p ∈ B) (b : B.card = 2) :
      ∃ q ∈ W.erase p, B = {p,q} := by
    obtain ⟨q,eq⟩ := card_eq_one.mp (show (B.erase p).card = 1 by
      rw [card_erase_of_mem pb,b])
    have hq := mem_erase.mp (show q ∈ B.erase p by rw [eq];simp)
    exact ⟨q,mem_erase.mpr ⟨hq.1,s hq.2⟩,by rw [← eq,insert_erase pb]⟩
  by_cases h : p ∈ T
  · obtain ⟨q,hq,e⟩ := step T sub h t
    exact ⟨q,hq,.inl e⟩
  · obtain ⟨q,hq,e⟩ := step (W \ T) sdiff_subset (mem_sdiff.mpr ⟨hp,h⟩)
      (by have := card_sdiff_add_card_eq_card sub;omega)
    exact ⟨q,hq,.inr e⟩

lemma Decomp.tracked (h : Decomp L U J T) (g : State f L H)
    (su : Set.InjOn owner (↑L : Set ℕ)) (br : ∀ i ∈ touched L, label f (gap i) ≠ 0)
    (u : U ∈ H) (m : (par ∩ L).card ≤ 4) (hp : p ∈ par ∩ L) :
    Tracked L p ((par ∩ L).erase p) U := by
  have us := mem_powerset.mp (g.dom u)
  rcases h.cases g su br u m with e|e|⟨a,b⟩
  · exact .inr (.inl (h.gapZero su us (.inl e)))
  · exact .inr (.inl (h.gapZero su us (.inr e)))
  · obtain ⟨q,hq,e⟩ := pair_through h.gaps a b hp
    exact .inr (.inr ⟨q,hq,h.gapPair su us (mem_erase.mp hq).1.symm e⟩)

def GapModulo (L : Block) (Z : Family) (U : Block) :=
  ∀ d : Signal, Guard L (wideKids L) d →
    (∀ W ∈ Z, ∑ x ∈ W, d x = 0) → ∑ x ∈ U, d x = 0

lemma GapPair.modulo (a : GapPair L U p q) (b : GapPair L V p q) (v : V ∈ Z) :
    GapModulo L Z U :=
  fun d gd h => (a d gd).zero ((b d gd).symm.zero (h _ v))

lemma uniqueGapModulo (g : State f L H) (m : (par ∩ L).card ≤ 4)
    (small : Z.card ≤ 16) (extras : ∀ W ∈ Z, W ∈ H ∧ Fresh L W)
    (hu : U ∈ H) (hv : V ∈ H) (nu : Fresh L U) (nv : Fresh L V)
    (uZ : U ∉ Z) (vZ : V ∉ Z)
    (cu : ShortControl L U ∨ GapModulo L Z U)
    (cv : ShortControl L V ∨ GapModulo L Z V) : U = V := by
  have a := wideKids_card L
  have b := wideKids_toll L
  have mixed {A B : Block} (ha : A ∈ H) (hb : B ∈ H) (na : Fresh L A) (nb : Fresh L B)
      (az : A ∉ Z) (bz : B ∉ Z) (sa : ShortControl L A) (gb : GapModulo L Z B) : A = B := by
    by_contra ne
    obtain ⟨K,ks,kc,kt,ke⟩ := sa
    obtain ⟨d,gd,z,no⟩ := rankModulo g ha hb na nb ne small extras az bz
      (union_subset ks (wideKids_sub L)) ((card_union_le _ _).trans (by omega))
      ((toll_union _ _).trans (by omega))
    exact no ⟨ke d (gd.mono subset_union_left),gb d (gd.mono subset_union_right) z⟩
  rcases cu with su|gu <;> rcases cv with sv|gv
  · exact uniqueControlled g hu hv nu nv su.controlled sv.controlled
  · exact mixed hu hv nu nv uZ vZ su gv
  · exact (mixed hv hu nv nu vZ uZ sv gu).symm
  · by_contra ne
    obtain ⟨d,gd,z,no⟩ := rankModulo g hu hv nu nv ne small extras uZ vZ
      (wideKids_sub L) (by omega) (by omega)
    exact no ⟨gu d gd z,gv d gd z⟩

lemma tracked_bound (g : State f L H) (m : (par ∩ L).card ≤ 4)
    (small : Q.card ≤ 16) (good : ∀ U ∈ C, U ∈ H ∧ Fresh L U)
    (readings : ∀ U ∈ C, Tracked L p Q U) : C.card ≤ Q.card + 1 := by
  have chooseRep (q : ℕ) : ∃ V : Block, ∀ U ∈ C, GapPair L U p q → V ∈ C ∧ GapPair L V p q := by
    obtain ⟨V,_,e⟩ := oneRep (fun V => V ∈ C ∧ GapPair L V p q)
    exact ⟨V,fun U h a => e U ⟨h,a⟩⟩
  choose r hr using chooseRep
  let Z := C ∩ Q.image r
  have zsub : Z ⊆ C := inter_subset_left
  have sz : Z.card ≤ Q.card := (card_le_card inter_subset_right).trans card_image_le
  have aux {U} (u : U ∈ C) : ShortControl L U ∨ GapModulo L Z U := by
    rcases readings U u with a|a|⟨q,hq,a⟩
    · exact .inl a
    · exact .inr (fun d gd _ => a d gd)
    obtain ⟨v,b⟩ := hr q U u a
    exact .inr (a.modulo b (mem_inter.mpr ⟨v,mem_image_of_mem r hq⟩))
  have diff : (C \ Z).card ≤ 1 := by
    apply card_le_one.mpr
    intro U hU V hV
    obtain ⟨u,nu⟩ := mem_sdiff.mp hU
    obtain ⟨v,nv⟩ := mem_sdiff.mp hV
    exact uniqueGapModulo g m (sz.trans small) (fun W w => good W (zsub w))
      (good U u).1 (good V v).1 (good U u).2 (good V v).2 nu nv (aux u) (aux v)
  have := card_sdiff_add_card_eq_card zsub
  omega

lemma wide_bound (g : State f L H)
    (su : Set.InjOn owner (↑L : Set ℕ)) (br : ∀ i ∈ touched L, label f (gap i) ≠ 0)
    (m : (par ∩ L).card ≤ 4) (good : ∀ U ∈ C, U ∈ H ∧ Fresh L U)
    (readings : ∀ U ∈ C, ShortControl L U ∨ ∃ J T, Decomp L U J T) :
    C.card ≤ (par ∩ L).card := by
  obtain ⟨p,hp,lp⟩ := g.parentLoss
  have a := mem_inter.mpr ⟨hp,lp⟩
  have size := card_erase_of_mem a
  have pos := card_pos.mpr ⟨p,a⟩
  refine le_trans (tracked_bound (p := p) (Q := (par ∩ L).erase p) g m
    (by omega) good ?_) (by omega)
  intro U u
  rcases readings U u with h|⟨J,T,h⟩
  · exact .inl h
  · exact h.tracked g su br (good _ u).1 m a

end TapeRigidity.JD04
end

end

/- FourCore -/
section

/- When four parents are missing, the entire allowance is spent.
   Each of the six remaining losses is a broken pair, their owners
   are distinct, and every dark point is fixed. -/

noncomputable section
open Finset BalancedCuts
open scoped Classical
namespace TapeRigidity.JD04.FourPlan

variable {f : ℕ → ℕ} {L U V T : Block} {H : Family} {i j p q x : ℕ}

structure Core (f : ℕ → ℕ) (L : Block) : Prop where
  m : (par ∩ L).card = 4
  size : (broken L).card = 6
  losses : L = (par ∩ L) ∪ broken L
  su : Set.InjOn owner (↑L : Set ℕ)
  br : ∀ p ∈ touched L, label f (gap p) ≠ 0
  fixedEq : blank (label f) = fixed L

theorem core (g : State f L H) (m : (par ∩ L).card = 4) : Core f L := by
  obtain ⟨ten,su,_,br,_,many⟩ := manySplit g (by omega)
  have budget := Reg.budget L
  have e : Reg.exceptions L = ∅ := card_eq_zero.mp (by omega)
  have size : (broken L).card = 6 := by omega
  have losses : L = (par ∩ L) ∪ broken L := by
    refine Subset.antisymm ?_ (union_subset inter_subset_right inter_subset_right)
    intro j lj
    by_cases p : j ∈ par
    · exact mem_union_left _ (mem_inter.mpr ⟨p,lj⟩)
    · exact mem_union_right _ ((sdiff_eq_empty_iff_subset.mp e) (mem_sdiff.mpr ⟨lj,p⟩))
  have t : (touched L).card = L.card := card_image_of_injOn su
  have b := smallBlank g.image g.inj
  have c := fixed_count L
  have sub : fixed L ⊆ blank (label f) := fun _ h =>
    mem_filter.mpr ⟨fixed_sub L h,darkFixed g h⟩
  exact ⟨m,size,losses,su,br,(eq_of_subset_of_card_le sub (by omega)).symm⟩

lemma Core.healthy (c : Core f L) (qn : q ∉ L) :
    ∀ j ∈ L, owner j = q → j ∈ broken L := by
  intro j lj e
  rcases mem_union.mp (c.losses ▸ lj : j ∈ (par ∩ L) ∪ broken L) with h|h
  · exact (qn (((own_par (mem_inter.mp h).1).symm.trans e) ▸ lj)).elim
  · exact h

lemma Core.children (c : Core f L) :
    ∀ q, ∀ j ∈ below q, j ∈ L → j ∈ broken L := by
  intro q j hj lj
  have n : q ∉ L := fun h => wideKid_kept c.su
    (mem_wideKids.mpr ⟨(unchild hj).1,(unchild hj).2.symm ▸ h⟩) lj
  exact c.healthy n _ lj (unchild hj).2

lemma Core.keep (c : Core f L) (bi : i ∈ broken L) : owner i ∉ L :=
  parentIntact (broken_pair bi) (singleOfInj c.su (broken_lost bi))

lemma Core.touch (c : Core f L) (bi : i ∈ broken L) : label f (gap (owner i)) ≠ 0 :=
  c.br _ (mem_image_of_mem owner (broken_lost bi))

lemma smallShort (bi : i ∈ broken L) (s : U ⊆ {pivot i}) : ShortControl L U := by
  have fx : pivot i ∈ fixed L := mem_union_left _ (mem_image_of_mem gap (broken_base bi))
  obtain ⟨J,j,k,t,w⟩ := keepFixed fx
  refine ⟨J,j,by omega,by omega,?_⟩
  intro d gd
  exact sum_eq_zero (fun x hx => (mem_singleton.mp (s hx)).symm ▸ w d gd)

lemma armShort (g : State f L H) (c : Core f L) (bi : i ∈ broken L)
    (u : U ∈ H) (empty : extra L i U = ∅) : ShortControl L U := by
  have pi := broken_pair bi
  have sl := singleOfInj c.su (broken_lost bi)
  have cl := broken_base bi
  have br := c.touch bi
  have hp := own i
  have hb := baseP pi
  have sub : rest L (owner i) U ⊆ {gap (owner i),pivot i,tip i} :=
    sdiff_eq_empty_iff_subset.mp empty
  let V := rest L (owner i) U
  have z : label f (pivot i) = 0 :=
    darkFixed g (mem_union_left _ (mem_image_of_mem gap cl))
  have eq : gap (owner i) ∈ V ↔ tip i ∈ V := by
    have a := labelRest g u hp
    rw [sumTriple pi sub z] at a
    have b := labelBalance g pi sl cl
    have n : label f (tip i) ≠ 0 := fun e => br (by simpa only [e,add_zero] using b)
    change restrictTo V _ _ + restrictTo V _ _ = 0 at a
    by_cases e : gap (owner i) ∈ V <;> by_cases k : tip i ∈ V <;>
      simp [restrictTo,e,k,br,n] at a ⊢
  have hl := sizes.2.2 _ hp
  have hr := sizes.2.2 _ hb
  refine ⟨below (owner i) ∪ below (base i),union_subset (filter_subset _ _) (filter_subset _ _),
    (card_union_le _ _).trans (by omega),(toll_union _ _).trans
      (by have := toll_below hp; have := toll_below hb; omega),?_⟩
  intro d gd
  have dp : d (pivot i) = 0 := zeroAtGap cl gd subset_union_right
  have bal := pairBalance pi sl (gd.parents _ hp (parentIntact pi sl))
    (fun j hj => gd.children j (mem_union_left _ hj)) dp
  rw [guardSumRest U hp gd subset_union_left,sumTriple pi sub dp]
  change restrictTo V _ _ + restrictTo V _ _ = 0
  by_cases t : tip i ∈ V
  · simpa only [restrictTo,ite_eq_left (eq.mpr t),ite_eq_left t] using bal
  · simp [restrictTo,t,mt eq.mp t]

def Active (L : Block) (H : Family) (i : ℕ) (U : Block) :=
  U ∈ H ∧ Fresh L U ∧ Local (owner i) U ∧ pivot i ∈ U ∧
    Matching.near i ∈ par ∩ L ∧ ManySigned.At L H (gap (Matching.near i)) U

lemma armCases (g : State f L H) (c : Core f L) (bi : i ∈ broken L)
    (u : U ∈ H) (loc : Local (owner i) U) (nc : NoChild L (owner i) U) :
    ShortControl L U ∨ Matching.near i ∈ par ∩ L ∧
      ManySigned.At L H (gap (Matching.near i)) U := by
  have pi := broken_pair bi
  have sl := singleOfInj c.su (broken_lost bi)
  have cp := broken_base bi
  have bad {x} (hx : x ∈ extra L i U) := extra_bad g u loc pi sl nc hx
  have inR {x} (hx : x ∈ extra L i U) := loc.1 (restSub _ _ _ (mem_sdiff.mp hx).1)
  rcases (extra L i U).eq_empty_or_nonempty with e|⟨t,ht⟩
  · exact .inl (armShort g c bi u e)
  have bt := bad ht
  have single : extra L i U = {t} := by
    apply Subset.antisymm _ (singleton_subset_iff.mpr ht)
    exact fun x hx => mem_singleton.mpr (ManySigned.unique c.su pi sl cp (inR hx) (bad hx) (inR ht) bt)
  have a : ManySigned.At L H t U :=
    ⟨i,pi,sl,cp,loc,single,signedSide g u pi sl cp single (ManyLocal.lit c.su c.br bt),
      ManySigned.witness g c.su pi sl cp u loc nc (mem_sdiff.mp ht).1 bt⟩
  obtain ⟨p,hp,lp,rfl⟩ := uncovered c.su bt
  rw [Matching.location bi sl hp lp (inR ht)]
  exact .inr ⟨mem_inter.mpr ⟨hp,lp⟩,a⟩

lemma activeCases (g : State f L H) (c : Core f L) (bi : i ∈ broken L)
    (u : U ∈ H) (nu : Fresh L U) (loc : Local (owner i) U) (xu : pivot i ∈ U) :
    ShortControl L U ∨ Active L H i U := by
  rcases armCases g c bi u loc (pivotNoChild (broken_pair bi) xu nu loc) with s|a
  · exact .inl s
  · exact .inr ⟨u,nu,loc,xu,a⟩

lemma sumErase {G : Type} [AddCommGroup G] (B : Block) (w : ℕ → G)
    (z : w x = 0) : (∑ t ∈ B.erase x, w t) = ∑ t ∈ B, w t := by
  by_cases h : x ∈ B
  · simpa only [z,add_zero] using sum_erase_add B w h
  · rw [erase_eq_of_notMem h]

open FourHybrid

lemma cleanCases (g : State f L H) (c : Core f L)
    (u : U ∈ H) (cl : p ∈ clean L) (loc : Local p U) (nc : NoChild L p U) :
    ShortControl L U ∨ PairAt L H p U := by
  have hp := clean_sub cl
  let R := (rest L p U).erase (gap p)
  have bad {x} (hx : x ∈ R) : ¬ Covered L x := by
    obtain ⟨ne,hr⟩ := mem_erase.mp hx
    rcases remPoint g u loc hp nc hr with e|⟨j,hj,lj,_⟩|b
    · exact (ne e).elim
    · exact (untouched cl (unchild hj).2 lj).elim
    · exact b
  have s : R ⊆ slots p := by
    intro x hx
    rw [slots,mem_insert,mem_singleton]
    exact ManyLocal.twoPositions c.su hp (intact cl)
      (loc.1 (restSub _ _ _ (mem_erase.mp hx).2)) (bad hx)
  have readR (d : Signal) (gd : Guard L (below p) d) :
      (∑ x ∈ U, d x) = ∑ x ∈ R, d x :=
    (guardSumRest U hp gd (Subset.refl _)).trans
      (sumErase _ d (zeroAtGap cl gd (Subset.refl _))).symm
  rcases R.eq_empty_or_nonempty with e|ht
  · refine .inl ⟨below p,filter_subset _ _,(sizes.2.2 _ hp).trans (by decide),
      (toll_below hp).trans (by decide),?_⟩
    intro d gd
    rw [readR d gd,e,sum_empty]
  have n : R.card ≠ 1 := by
    intro one
    obtain ⟨x,e⟩ := card_eq_one.mp one
    have z : label f (gap p) = 0 := darkFixed g (mem_union_left _ (mem_image_of_mem gap cl))
    have k : (∑ t ∈ R, label f t) = 0 :=
      (sumErase _ _ z).trans (labelRest g u hp)
    rw [e,sum_singleton] at k
    exact ManyLocal.lit c.su c.br (bad (show x ∈ R by rw [e];simp)) k
  have bound : (slots p).card ≤ 2 := (card_insert_le _ _).trans (by simp)
  have := card_pos.mpr ht
  have := card_le_card s
  have e := eq_of_subset_of_card_le s (by omega)
  refine .inr ⟨cl,by omega,?_,?_,?_⟩
  · intro y hy
    obtain ⟨q,hq,lq,rfl⟩ := uncovered c.su (bad (e.symm ▸ hy))
    exact mem_image_of_mem gap (mem_inter.mpr ⟨hq,lq⟩)
  · exact fun y hy => splitWitness g c.su u cl loc nc (mem_erase.mp (e.symm ▸ hy : y ∈ R)).2 hy
  · exact fun d gd => by rw [readR d gd,e]

def OwnCut (L : Block) (H : Family) (i : ℕ) (U : Block) :=
  U ∈ H ∧ Fresh L U ∧ ShortControl L U ∧ AttackLocal i U

def BaseSplit (L : Block) (H : Family) (i : ℕ) (U : Block) :=
  U ∈ H ∧ Fresh L U ∧ Local (base i) U ∧ pivot i ∈ U ∧ PairAt L H (base i) U

def MateCut (L : Block) (H : Family) (i : ℕ) (U : Block) :=
  U ∈ H ∧ Fresh L U ∧ ShortControl L U ∧ Local (owner (mate i)) U

lemma noCleanSlot (pi : i ∈ pairs) (cp : base i ∈ clean L)
    (a : PairAt L H (owner i) U) : False := by
  have e : pivot i ∈ slots (owner i) := by
    rw [slots,mem_insert,mem_singleton]
    exact (ManyLocal.pairIndex pi rfl).imp (congrArg pivot) (congrArg pivot)
  obtain ⟨q,hq,t⟩ := mem_image.mp (a.gaps e)
  have eq := armUnique.1 _ (mem_inter.mp hq).1 _ (baseP pi) t
  exact intact cp (eq ▸ (mem_inter.mp hq).2)

lemma mateShort (g : State f L H) (c : Core f L) (bi : i ∈ broken L)
    (mi : mate i ∉ L) (qn : owner (mate i) ∉ L)
    (u : U ∈ H) (nu : Fresh L U) (loc : Local (owner (mate i)) U)
    (xu : pivot i ∈ U) : MateCut L H i U := by
  have pi := broken_pair bi
  have pm := mateP pi
  have cp := broken_base bi
  have cm : base (mate i) ∈ clean L := by rw [sameBase pi];exact cp
  have xm : pivot (mate i) ∈ U := by rw [pivot_mate pi];exact xu
  have nc := pivotNoChild pm xm nu loc
  refine ⟨u,nu,?_,loc⟩
  by_cases t : owner (mate i) ∈ touched L
  · obtain ⟨j,lj,e⟩ := mem_image.mp t
    have bj := c.healthy qn _ lj e
    have pj := broken_pair bj
    have cov := ManyLocal.twoClean c.su (own _) qn pm pj rfl e
      (fun h => mi (h.symm ▸ lj)) cm (broken_base bj)
    rw [← e] at loc nc cov
    apply armShort g c bj u
    apply eq_empty_of_forall_notMem
    intro x hx
    exact extra_bad g u loc pj (singleOfInj c.su lj) nc hx
      (cov x (loc.1 (restSub _ _ _ (mem_sdiff.mp hx).1)))
  · have cl := mem_sdiff.mpr ⟨own (mate i),t⟩
    exact (cleanCases g c u cl loc nc).resolve_right (noCleanSlot pm cm)

lemma missQ (g : State f L H) (c : Core f L) (miss : Wide.Miss L H i)
    (qn : owner (mate i) ∉ L) : ∃ U, MateCut L H i U := by
  obtain ⟨U,u,nu,loc,s⟩ := Reg.mateCut g c.su miss.1 miss.2.1 qn miss.2.2
  have pi := broken_pair miss.1
  exact ⟨U,mateShort g c miss.1 miss.2.1 qn u nu loc
    (by rw [← pivot_mate pi];exact s (in_pair (mateP pi)).1)⟩

lemma rawCases (g : State f L H) (c : Core f L) (bi : i ∈ broken L) (mi : mate i ∉ L)
    (u : U ∈ H) (nu : Fresh L U) (a : AttackLocal i U) :
    OwnCut L H i U ∨ Active L H i U ∨ BaseSplit L H i U := by
  have h : Hybrid.Hit L i U :=
    .inl (Hybrid.regular g c.su c.br bi (c.children _) u nu a)
  rcases h.sites bi with s|⟨j,bj,e,loc⟩
  · exact .inl ⟨u,nu,smallShort bi s,a⟩
  have pi := broken_pair bi
  have b := armUnique.1 _ (baseP (broken_pair bj)) _ (baseP pi) e
  have eq := (armOptions pi (broken_pair bj) b).resolve_right (fun k => mi (k ▸ broken_lost bj))
  subst j
  rcases loc with lb|lp
  · have nc : NoChild L (base i) U := fun _ hj _ s => gap_miss (baseP pi) hj (s a.1)
    rcases cleanCases g c u (broken_base bi) lb nc with s|k
    · exact .inl ⟨u,nu,s,a⟩
    · exact .inr (.inr ⟨u,nu,lb,a.1,k⟩)
  · rcases activeCases g c bi u nu lp a.1 with s|k
    · exact .inl ⟨u,nu,s,a⟩
    · exact .inr (.inl k)

lemma zCasesLocal (g : State f L H) (c : Core f L) (bi : i ∈ broken L)
    (u : U ∈ H) (ca : ZCandidate L i U) :
    OwnCut L H i U ∨ Active L H i U ∨ Local (owner (mate i)) U := by
  have pi := broken_pair bi
  rcases ca.sites pi with small|b|p|q
  · exact .inl ⟨u,ca.1,smallShort bi small,ca.2.1,
      .inl (small.trans (singleton_subset_iff.mpr (memberGap (baseP pi))))⟩
  · have nc : NoChild L (base i) U := fun _ hj _ s => gap_miss (baseP pi) hj (s ca.2.1)
    rcases cleanCases g c u (broken_base bi) b nc with s|k
    · exact .inl ⟨u,ca.1,s,ca.2.1,.inl b.1⟩
    · obtain ⟨d,nd⟩ := ca.2.2.2.1
      have hd : Yw i d ∈ slots (base i) := by cases d <;> simp [Yw,slots]
      obtain ⟨_,j,_,_,e,_⟩ := k.split _ hd
      exact (nd (weak_at_point e).1).elim
  · rcases activeCases g c bi u ca.1 p ca.2.1 with s|k
    · exact .inl ⟨u,ca.1,s,ca.2.1,.inr p.1⟩
    · exact .inr (.inl k)
  · exact .inr (.inr q)

lemma alternate (g : State f L H) (c : Core f L) (bi : i ∈ broken L) (mi : mate i ∉ L)
    (qn : owner (mate i) ∉ L) :
    ∃ U, OwnCut L H i U ∨ Active L H i U ∨ MateCut L H i U := by
  have pi := broken_pair bi
  have ok : Eligible H L i :=
    ⟨pi,broken_lost bi,g.ret _ (par_rows (baseP pi)) (intact (broken_base bi)),
      g.ret _ (par_rows (own _)) (c.keep bi),g.ret _ (par_rows (own _)) qn⟩
  obtain ⟨U,u,ca,_⟩ := zCandidate_for g c.su ok false
  refine ⟨U,?_⟩
  exact (zCasesLocal g c bi u ca).imp_right (Or.imp_right
    (fun q => mateShort g c bi mi qn u ca.1 q ca.2.1))

lemma twinCases (g : State f L H) (c : Core f L) (bi : i ∈ broken L)
    (lm : mate i ∈ L) (u : U ∈ H) (ca : ZCandidate L i U) :
    OwnCut L H i U ∨ OwnCut L H (mate i) U ∨ Active L H i U ∨ Active L H (mate i) U := by
  rcases zCasesLocal g c bi u ca with a|a|q
  · exact .inl a
  · exact .inr (.inr (.inl a))
  · have x : pivot (mate i) ∈ U := by rw [pivot_mate (broken_pair bi)];exact ca.2.1
    rcases activeCases g c (Hybrid.mateBroken bi lm) u ca.1 q x with h|h
    · exact .inr (.inl ⟨u,ca.1,h,x,.inr q.1⟩)
    · exact .inr (.inr (.inr h))

end TapeRigidity.JD04.FourPlan
end

end

/- FourRank -/
section

/- A short dependence is supported by a single cut, or by two cuts
   with the same reading. Two such local dependencies must share a cut.
   The local budget also fits alongside all missing-parent children. -/

noncomputable section
open Finset BalancedCuts
open scoped Classical
namespace TapeRigidity.JD04.FourPlan

variable {f : ℕ → ℕ} {L U V W : Block} {H Z : Family} {p : ℕ}
  {A B : Block → Prop}

def ShortSame (L U V : Block) :=
  ∃ J : Block, J ⊆ kids ∧ J.card ≤ 60 ∧ toll J ≤ 38 ∧
    ∀ d : Signal, Guard L J d → (∑ x ∈ U, d x) = ∑ x ∈ V, d x

def ShortDep (L : Block) (Z : Family) (U : Block) :=
  ∃ J : Block, J ⊆ kids ∧ J.card ≤ 60 ∧ toll J ≤ 38 ∧
    ∀ d : Signal, Guard L J d → (∀ W ∈ Z, ∑ x ∈ W, d x = 0) → ∑ x ∈ U, d x = 0

def Cost (L : Block) (H : Family) (A : Block → Prop) :=
  ∃ U : Block, ∃ Z : Family, U ∈ H ∧ Fresh L U ∧ A U ∧ U ∉ Z ∧ Z.card ≤ 1 ∧
    (∀ W ∈ Z, W ∈ H ∧ Fresh L W ∧ A W) ∧ ShortDep L Z U

lemma shortSame (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ)) (hp : p ∈ par)
    (u : U ∈ H) (v : V ∈ H) (a : ManySigned.At L H (gap p) U) (b : ManySigned.At L H (gap p) V) :
    ShortSame L U V := by
  obtain ⟨i,pi,sl,cl,lu,e,s,j,hj,rj,ju,uj⟩ := a
  obtain ⟨l,_,ls,_,lv,f',s',k,hk,rk,kv,vk⟩ := b
  obtain ⟨tu,tj⟩ := weak_at_point ju
  obtain ⟨tv,tk⟩ := weak_at_point kv
  have eq := weak_owner_eq g.dom g.free u v lu lv hj hk rj rk tj tk tu tv uj vk
    (weak_split_at hj ju) (weak_split_at hk kv)
  have m : l = i := sl.2 _ ls.1 eq.symm
  subst l
  have e' := child_unique hj hk tj tk
  subst k
  have nest := ManySigned.nested g su hp u v lu lv hj rj ju kv uj vk
  obtain ⟨ga,ta⟩ := weak_sign nest s s'
  have ho := own i
  have hb := baseP pi
  refine ⟨below (owner i) ∪ below (base i),union_subset (filter_subset _ _) (filter_subset _ _),
    (card_union_le _ _).trans (by have := sizes.2.2 _ ho; have := sizes.2.2 _ hb; omega),
    (toll_union _ _).trans (by have := toll_below ho; have := toll_below hb; omega),?_⟩
  intro d gd
  have dp : d (pivot i) = 0 := zeroAtGap cl gd subset_union_right
  rw [guardSumRest U ho gd subset_union_left,guardSumRest V ho gd subset_union_left,
    extraSum pi sl.1 dp,extraSum pi sl.1 dp,e,f']
  simp only [restrictTo,ga,ta]

lemma Cost.single (u : U ∈ H) (nu : Fresh L U) (a : A U)
    (s : ShortControl L U) : Cost L H A := by
  obtain ⟨J,sub,b,t,readU⟩ := s
  exact ⟨U,∅,u,nu,a,notMem_empty _,by simp,by simp,J,sub,b,t,fun d gd _ => readU d gd⟩

lemma Cost.twins (u : U ∈ H) (v : V ∈ H) (nu : Fresh L U) (nv : Fresh L V)
    (a : A U) (b : A V) (ne : U ≠ V) (s : ShortSame L U V) : Cost L H A := by
  obtain ⟨J,sub,c,t,e⟩ := s
  refine ⟨U,{V},u,nu,a,by simpa,by simp,?_,J,sub,c,t,?_⟩
  · intro W h
    obtain rfl := mem_singleton.mp h
    exact ⟨v,nv,b⟩
  · exact fun d gd z => (e d gd).trans (z _ (mem_singleton_self _))

lemma Cost.mono (a : Cost L H A) (h : ∀ U, A U → B U) : Cost L H B := by
  obtain ⟨U,X,u,nu,au,n,c,all,readU⟩ := a
  exact ⟨U,X,u,nu,h _ au,n,c,fun W w =>
    ⟨(all W w).1,(all W w).2.1,h _ (all W w).2.2⟩,readU⟩

lemma ShortDep.modulo {X : Family} (a : ShortDep L X U) (s : X ⊆ Z) : Modulo L Z U := by
  obtain ⟨J,j,c,t,r⟩ := a
  exact ⟨J,j,c,t.trans (by decide),fun d gd z => r d gd (fun _ w => z _ (s w))⟩

lemma Cost.meet (g : State f L H) (a : Cost L H A) (b : Cost L H B) :
    ∃ U ∈ H, A U ∧ B U := by
  obtain ⟨U,X,u,nu,au,ux,cx,hx,readU⟩ := a
  obtain ⟨V,Y,v,nv,bv,vy,cy,hy,readV⟩ := b
  by_contra no
  have small : (X ∪ Y).card ≤ 16 := (card_union_le _ _).trans (by omega)
  have extras : ∀ W ∈ X ∪ Y, W ∈ H ∧ Fresh L W := by
    intro W w
    rcases mem_union.mp w with h|h
    · exact ⟨(hx _ h).1,(hx _ h).2.1⟩
    · exact ⟨(hy _ h).1,(hy _ h).2.1⟩
  have uz : U ∉ X ∪ Y := fun h => (mem_union.mp h).elim ux
    (fun m => no ⟨U,u,au,(hy _ m).2.2⟩)
  have vz : V ∉ X ∪ Y := fun h => (mem_union.mp h).elim
    (fun m => no ⟨V,v,(hx _ m).2.2,bv⟩) vy
  have e := uniqueModulo g small extras u v nu nv uz vz
    (readU.modulo subset_union_left) (readV.modulo subset_union_right)
  exact no ⟨U,u,au,e.symm ▸ bv⟩

def IsWide (U : Block) := ∀ p ∈ par, ¬ U ⊆ row p

def LocalCost (L : Block) (H : Family) := Cost L H (fun U => ∃ p ∈ par, U ⊆ row p)

lemma LocalCost.notShort (g : State f L H) (a : LocalCost L H)
    (w : W ∈ H) (nw : Fresh L W) (wide : IsWide W) (s : ShortControl L W) : False := by
  have b : Cost L H (fun U => U = W) := Cost.single w nw rfl s
  obtain ⟨_,_,⟨p,hp,sub⟩,rfl⟩ := Cost.meet g a b
  exact wide p hp sub

lemma LocalCost.notModulo (g : State f L H) (c : Core f L) (a : LocalCost L H)
    (small : Z.card ≤ 15) (extras : ∀ X ∈ Z, X ∈ H ∧ Fresh L X ∧ IsWide X)
    (w : W ∈ H) (nw : Fresh L W) (wide : IsWide W) (wz : W ∉ Z)
    (s : GapModulo L Z W) : False := by
  obtain ⟨U,X,u,nu,⟨p,hp,pu⟩,ux,cx,hx,J,hj,cj,tj,readU⟩ := a
  have ne : U ≠ W := fun e => wide p hp (e ▸ pu)
  have sz : (X ∪ Z).card ≤ 16 := (card_union_le _ _).trans (by omega)
  have good : ∀ V ∈ X ∪ Z, V ∈ H ∧ Fresh L V := by
    intro V hv
    rcases mem_union.mp hv with h|h
    · exact ⟨(hx _ h).1,(hx _ h).2.1⟩
    · exact ⟨(extras _ h).1,(extras _ h).2.1⟩
  have uo : U ∉ X ∪ Z := fun h => (mem_union.mp h).elim ux
    (fun m => (extras _ m).2.2 p hp pu)
  have wo : W ∉ X ∪ Z := by
    intro h
    obtain ⟨q,hq,sq⟩ := (hx _ ((mem_union.mp h).resolve_right wz)).2.2
    exact wide q hq sq
  have := wideKids_card L
  have := wideKids_toll L
  have := c.m
  obtain ⟨d,gd,z,no⟩ := rankModulo g u w nu nw ne sz good uo wo
    (union_subset hj (wideKids_sub L)) ((card_union_le _ _).trans (by omega))
    ((toll_union _ _).trans (by omega))
  exact no ⟨readU d (gd.mono subset_union_left) (fun _ h => z _ (mem_union_left _ h)),
    s d (gd.mono subset_union_right) (fun _ h => z _ (mem_union_right _ h))⟩

lemma LocalCost.notZero (g : State f L H) (c : Core f L) (a : LocalCost L H)
    (w : W ∈ H) (nw : Fresh L W) (wide : IsWide W) (s : GapZero L W) : False :=
  a.notModulo (Z := ∅) g c (by simp) (by simp) w nw wide (notMem_empty _)
    (fun d gd _ => s d gd)

lemma LocalCost.samePair {q : ℕ} (g : State f L H) (c : Core f L) (a : LocalCost L H)
    (u : U ∈ H) (nu : Fresh L U) (wu : IsWide U) (x : GapPair L U p q)
    (v : V ∈ H) (nv : Fresh L V) (wv : IsWide V) (y : GapPair L V p q) : U = V := by
  by_contra ne
  apply a.notModulo (Z := {V}) g c (by simp) _ u nu wu (by simpa)
    (x.modulo y (mem_singleton_self _))
  intro W h
  obtain rfl := mem_singleton.mp h
  exact ⟨v,nv,wv⟩

end TapeRigidity.JD04.FourPlan
end

end

/- FourShape -/
section

/- The two arms at a common pivot form one choice. The optional
   unrestricted host set is par. A nonempty weak set records the
   missing parents whose gap is a split point. -/

noncomputable section
open Finset BalancedCuts
open scoped Classical
namespace TapeRigidity.JD04.FourPlan

structure Alt where
  i : ℕ
  two : Bool
  weak : Block
  hosts : Block
  carrier : Bool
  free : Bool
deriving DecidableEq

def roots (L : Block) := (broken L).filter fun i => mate i ∉ L ∨ i < mate i

def Alt.arms (a : Alt) : Block := if a.two then {a.i,mate a.i} else {a.i}

def Alt.occ (a : Alt) : Block := insert (base a.i) (a.arms.image owner)

def baseWeak (i : ℕ) : Block := {base (base i + 28),base (base i + 56)}

def mateHosts (K : Block) (i : ℕ) :=
  if owner (mate i) ∈ K then par else {owner (mate i)}

def singleWeak (i : ℕ) : Alt := ⟨i,false,{Matching.near i},par,false,false⟩

def cleanWeak (K : Block) (i : ℕ) : Alt :=
  ⟨i,false,baseWeak i,mateHosts K i,false,false⟩

def carried (K : Block) (i : ℕ) : Alt := ⟨i,false,∅,mateHosts K i,true,false⟩

def twinWeak (i : ℕ) : Alt :=
  ⟨i,true,{Matching.near i,Matching.near (mate i)},par,false,false⟩

def singleFree (i : ℕ) : Alt :=
  ⟨i,false,∅,{base i,owner i},false,true⟩

def twinFree (i j : ℕ) : Alt :=
  ⟨i,true,{Matching.near j},{base i,owner i,owner (mate i)},false,true⟩

def Shape (K : Block) (a : Alt) : Prop :=
  a.i ∈ pairs ∧ (a.two = true → a.i < mate a.i) ∧ Disjoint a.occ K ∧ a.weak ⊆ K ∧
  (a = singleWeak a.i ∨ a = cleanWeak K a.i ∨ a = carried K a.i ∨ a = twinWeak a.i ∨
    a = singleFree a.i ∨ a = twinFree a.i a.i ∨ a = twinFree a.i (mate a.i))

def WeakData (L : Block) (H : Family) (a : Alt) :=
  (∀ p ∈ a.weak, ∃ j ∈ a.arms, Matching.near j = p ∧ ∃ U, Active L H j U) ∨
    (a.two = false ∧ a.weak = baseWeak a.i ∧ ∃ U, BaseSplit L H a.i U)

def Used (L : Block) (a : Alt) (U : Block) :=
  (∃ j ∈ a.arms, RawHybrid.Hit L j U) ∧ ∃ p ∈ a.hosts, U ⊆ row p

structure Valid (L : Block) (H : Family) (a : Alt) : Prop where
  root : a.i ∈ roots L
  twin : a.two = true ↔ mate a.i ∈ L
  shape : Shape (par ∩ L) a
  failed : a.carrier = true → Wide.Miss L H a.i
  split : WeakData L H a
  used : a.free = true → Cost L H (Used L a)
  other : a.free = false → a.hosts ≠ par →
    owner (mate a.i) ∈ a.hosts ∧ ∃ U, MateCut L H a.i U

variable {f : ℕ → ℕ} {L U V : Block} {H : Family} {i j p : ℕ} {a b : Alt}

lemma Alt.first (a : Alt) : a.i ∈ a.arms := by
  unfold Alt.arms
  split <;> simp

lemma Valid.sub (v : Valid L H a) : a.arms ⊆ broken L := by
  have bi := (mem_filter.mp v.root).1
  intro j hj
  unfold Alt.arms at hj
  split at hj
  · rename_i t
    rcases mem_insert.mp hj with rfl|h
    · exact bi
    · rw [mem_singleton.mp h]
      exact Hybrid.mateBroken bi (v.twin.mp t)
  · rwa [mem_singleton.mp hj]

lemma Valid.baseEq (v : Valid L H a) (hj : j ∈ a.arms) : base j = base a.i := by
  unfold Alt.arms at hj
  split at hj
  · rcases mem_insert.mp hj with e|e
    · rw [e]
    · rw [mem_singleton.mp e,sameBase v.shape.1]
  · rw [mem_singleton.mp hj]

lemma root_order (r : i ∈ roots L) (m : mate i ∈ L) : i < mate i :=
  (mem_filter.mp r).2.resolve_left (fun n => n m)

lemma root_unique (ra : i ∈ roots L) (rb : j ∈ roots L) (eq : base i = base j) : i = j := by
  have bi := (mem_filter.mp ra).1
  have bj := (mem_filter.mp rb).1
  have pi := broken_pair bi
  rcases armOptions pi (broken_pair bj) eq.symm with e|e
  · exact e.symm
  have ij := root_order ra (e ▸ broken_lost bj)
  have ji := root_order rb (by rw [e,mate2 pi];exact broken_lost bi)
  rw [e,mate2 pi] at ji
  omega

lemma Valid.disjoint (c : Core f L) (v : Valid L H a) (w : Valid L H b)
    (ne : a.i ≠ b.i) : Disjoint a.occ b.occ := by
  have na := broken_base (mem_filter.mp v.root).1
  have nb := broken_base (mem_filter.mp w.root).1
  have diff : base a.i ≠ base b.i := fun e => ne (root_unique v.root w.root e)
  apply disjoint_left.mpr
  intro p ha hb
  rcases mem_insert.mp ha with e|e <;> rcases mem_insert.mp hb with t|t
  · exact diff (e.symm.trans t)
  · obtain ⟨j,hj,m⟩ := mem_image.mp t
    exact untouched na (m.trans e) (broken_lost (w.sub hj))
  · obtain ⟨j,hj,m⟩ := mem_image.mp e
    exact untouched nb (m.trans t) (broken_lost (v.sub hj))
  · obtain ⟨i,hi,s⟩ := mem_image.mp e
    obtain ⟨j,hj,t⟩ := mem_image.mp t
    have eq := c.su (broken_lost (v.sub hi)) (broken_lost (w.sub hj)) (s.trans t.symm)
    exact diff ((v.baseEq hi).symm.trans ((congrArg base eq).trans (w.baseEq hj)))

lemma Valid.hosts (v : Valid L H a) : a.hosts ⊆ par := by
  have pi := v.shape.1
  obtain ⟨_,_,_,_,h⟩ := v.shape
  have m : mateHosts (par ∩ L) a.i ⊆ par := by
    unfold mateHosts
    split
    · exact Subset.refl _
    · exact singleton_subset_iff.mpr (own _)
  have t : ({base a.i,owner a.i,owner (mate a.i)} : Block) ⊆ par :=
    insert_subset (baseP pi) (insert_subset (own _) (singleton_subset_iff.mpr (own _)))
  rcases h with h|h|h|h|h|h|h
  · rw [h];exact Subset.refl _
  · rw [h];exact m
  · rw [h];exact m
  · rw [h];exact Subset.refl _
  · rw [h];exact insert_subset (baseP pi) (singleton_subset_iff.mpr (own _))
  · rw [h];exact t
  · rw [h];exact t

lemma Valid.cost (v : Valid L H a) (restricted : a.free = true ∨ a.hosts ≠ par) :
    Cost L H (fun U => ∃ p ∈ a.hosts, U ⊆ row p) := by
  by_cases h : a.free = true
  · exact (v.used h).mono (fun _ u => u.2)
  obtain ⟨m,U,u,nu,z,l⟩ := v.other (Bool.eq_false_iff.mpr h) (restricted.resolve_left h)
  exact Cost.single u nu ⟨_,m,l.1⟩ z

lemma Valid.localCost (v : Valid L H a) (restricted : a.free = true ∨ a.hosts ≠ par) :
    LocalCost L H := by
  apply (v.cost restricted).mono
  rintro U ⟨p,hp,s⟩
  exact ⟨p,v.hosts hp,s⟩

lemma Valid.freeUnique (g : State f L H) (c : Core f L)
    (v : Valid L H a) (w : Valid L H b) (fa : a.free = true) (fb : b.free = true) :
    a.i = b.i := by
  obtain ⟨_,_,⟨⟨i,hi,ca⟩,_⟩,⟨⟨j,hj,cb⟩,_⟩⟩ := Cost.meet g (v.used fa) (w.used fb)
  have bi := v.sub hi
  have bj := w.sub hj
  have eq := RawHybrid.common c.su bi bj ca cb
  have e := armUnique.1 _ (baseP (broken_pair bi)) _ (baseP (broken_pair bj)) eq
  exact root_unique v.root w.root ((v.baseEq hi).symm.trans (e.trans (w.baseEq hj)))

lemma Valid.hostAgree (g : State f L H) (v : Valid L H a) (w : Valid L H b)
    (h : a.free = false) (r : a.hosts ≠ par) : owner (mate a.i) ∈ b.hosts := by
  obtain ⟨p,U,u,nu,ctrl,l⟩ := v.other h r
  by_cases e : b.hosts = par
  · rw [e]
    exact own _
  have one : Cost L H (fun V => V = U) := Cost.single u nu rfl ctrl
  obtain ⟨_,_,rfl,q,hq,s⟩ := Cost.meet g one (w.cost (.inr e))
  exact (l.2 q (w.hosts hq) s) ▸ hq

lemma equalLabel {v w : ℕ → JG11.K} (h : v + w = 0) : v = w := by
  have add : ∀ a b : JG11.K, a + b = 0 → a = b := by decide +kernel
  exact funext (fun n => add _ _ (congrFun h n))

lemma Active.trace (c : Core f L) (bi : i ∈ broken L) (a : Active L H i U) :
    extra L i U = {gap (Matching.near i)} ∧
      (gap (owner i) ∈ U ↔ tip i ∉ U) := by
  obtain ⟨_,_,l,_,_,j,_,sl,_,m,e,s,_⟩ := a
  have eq := c.su sl.1 (broken_lost bi) (l.2 _ (own j) m.1)
  subst j
  exact ⟨e,s⟩

lemma Active.labels (g : State f L H) (c : Core f L) (bi : i ∈ broken L)
    (a : Active L H i U) :
    label f (gap (owner i)) = label f (gap (Matching.near i)) := by
  have pi := broken_pair bi
  have li := broken_lost bi
  have cl := broken_base bi
  have z : label f (pivot i) = 0 := darkFixed g (mem_union_left _ (mem_image_of_mem gap cl))
  have eq := labelRest g a.1 (own i)
  obtain ⟨e,s⟩ := a.trace c bi
  rw [extraSum pi li z,e,sum_singleton] at eq
  have same := equalLabel (labelBalance g pi (singleOfInj c.su li) cl)
  symm
  by_cases b : tip i ∈ U
  · have n : gap (owner i) ∉ U := fun m => s.mp m b
    rw [same]
    exact equalLabel (by simpa only [restrictTo,ite_eq_right n,ite_eq_left b,zero_add] using eq)
  · exact equalLabel (by simpa only [restrictTo,ite_eq_left (s.mpr b),ite_eq_right b,add_zero] using eq)

open FourHybrid

lemma BaseSplit.restEq (g : State f L H) (c : Core f L) (bi : i ∈ broken L)
    (a : BaseSplit L H i U) :
    (rest L (base i) U).erase (pivot i) = slots (base i) := by
  have cp := broken_base bi
  have hp := clean_sub cp
  obtain ⟨u,_,loc,xu,k⟩ := a
  have nc : NoChild L (base i) U := fun _ hj _ s => gap_miss hp hj (s xu)
  apply Subset.antisymm
  · intro x hx
    obtain ⟨ne,hr⟩ := mem_erase.mp hx
    have bad : ¬ Covered L x := by
      rcases remPoint g u loc hp nc hr with e|⟨j,hj,lj,_⟩|b
      · exact (ne e).elim
      · exact (untouched cp (unchild hj).2 lj).elim
      · exact b
    rw [slots,mem_insert,mem_singleton]
    exact ManyLocal.twoPositions c.su hp (intact cp) (loc.1 (restSub _ _ _ hr)) bad
  · intro x hx
    obtain ⟨_,j,hj,_,e,_⟩ := k.split _ hx
    obtain ⟨xx,xj⟩ := weak_at_point e
    refine mem_erase.mpr ⟨fun h => gap_miss hp hj (show pivot i ∈ row j from h ▸ xj),mem_sdiff.mpr ⟨xx,?_⟩⟩
    intro w
    obtain ⟨l,hl,xl⟩ := mem_biUnion.mp w
    have eq := child_unique (mem_filter.mp hl).1 hj xl xj
    subst l
    exact weak_split_at hj e (mem_filter.mp hl).2.2

lemma BaseSplit.labels (g : State f L H) (c : Core f L) (bi : i ∈ broken L)
    (a : BaseSplit L H i U) :
    label f (pivot (base i+28)) = label f (pivot (base i+56)) := by
  have z : label f (pivot i) = 0 :=
    darkFixed g (mem_union_left _ (mem_image_of_mem gap (broken_base bi)))
  have h := (sumErase (rest L (base i) U) _ z).trans (labelRest g a.1 (baseP (broken_pair bi)))
  rw [a.restEq g c bi,slots] at h
  by_cases e : pivot (base i+28) = pivot (base i+56)
  · exact congrArg (label f) e
  rw [sum_pair e] at h
  exact equalLabel h

end TapeRigidity.JD04.FourPlan
end

end

/- FourValid -/
section

/- Select one valid alternative at each pivot. For a surviving mate
   the adaptive test rules out splitting both slots at the base.
   Two missing arms have two distinct adaptive witnesses. -/

noncomputable section
open Finset BalancedCuts
open scoped Classical
namespace TapeRigidity.JD04.FourPlan

variable {f : ℕ → ℕ} {L U V : Block} {H : Family} {i j p q : ℕ} {a : Alt}

lemma BaseSplit.sub (bi : i ∈ broken L) (a : BaseSplit L H i U) : baseWeak i ⊆ par ∩ L := by
  have k := a.2.2.2.2
  have h := mem_range.mp (baseP (broken_pair bi))
  have get {j : ℕ} (e : j = base i + 28 ∨ j = base i + 56) :
      base j ∈ par ∩ L := by
    have pj : j ∈ pairs := mem_Ico.mpr (by omega)
    have m : pivot j ∈ FourHybrid.slots (base i) := by
      rw [FourHybrid.slots,mem_insert,mem_singleton]
      exact e.imp (congrArg pivot) (congrArg pivot)
    obtain ⟨p,hp,t⟩ := mem_image.mp (k.gaps m)
    exact (armUnique.1 _ (mem_inter.mp hp).1 _ (baseP pj) t) ▸ hp
  exact insert_subset (get (.inl rfl)) (singleton_subset_iff.mpr (get (.inr rfl)))

lemma build (c : Core f L) (ra : a.i ∈ roots L)
    (tw : a.two = true ↔ mate a.i ∈ L)
    (kind : a = singleWeak a.i ∨ a = cleanWeak (par ∩ L) a.i ∨
      a = carried (par ∩ L) a.i ∨ a = twinWeak a.i ∨
      a = singleFree a.i ∨ a = twinFree a.i a.i ∨ a = twinFree a.i (mate a.i))
    (fail : a.carrier = true → Wide.Miss L H a.i)
    (splitA : WeakData L H a)
    (used : a.free = true → Cost L H (Used L a))
    (other : a.free = false → a.hosts ≠ par →
      owner (mate a.i) ∈ a.hosts ∧ ∃ U, MateCut L H a.i U) : Valid L H a := by
  have bi := (mem_filter.mp ra).1
  refine ⟨ra,tw,⟨broken_pair bi,fun h => root_order ra (tw.mp h),?_,?_,kind⟩,
    fail,splitA,used,other⟩
  · apply disjoint_left.mpr
    intro p hp m
    have l := (mem_inter.mp m).2
    rcases mem_insert.mp hp with e|h
    · exact intact (broken_base bi) (e ▸ l)
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      have bj : j ∈ broken L := by
        unfold Alt.arms at hj
        split at hj
        · rename_i t
          rcases mem_insert.mp hj with e|e
          · rw [e];exact bi
          · rw [mem_singleton.mp e]
            exact Hybrid.mateBroken bi (tw.mp t)
        · rw [mem_singleton.mp hj]
          exact bi
      exact c.keep bj l
  · rcases splitA with d|⟨_,e,U,u⟩
    · intro p hp
      obtain ⟨j,_,rfl,U,_,_,_,_,m,_⟩ := d p hp
      exact m
    · rw [e]
      exact u.sub bi

lemma ownCost (hj : j ∈ a.arms) (hb : base j ∈ a.hosts) (hp : owner j ∈ a.hosts)
    (h : OwnCut L H j U) : Cost L H (Used L a) := by
  obtain ⟨u,nu,ctrl,atU⟩ := h
  refine Cost.single u nu ⟨⟨j,hj,.inl ⟨nu,atU⟩⟩,?_⟩ ctrl
  rcases atU.2 with b|p
  · exact ⟨_,hb,b⟩
  · exact ⟨_,hp,p⟩

lemma activeUsed (hj : j ∈ a.arms) (hp : owner j ∈ a.hosts)
    (h : Active L H j U) : Used L a U := by
  obtain ⟨_,nu,l,x,_⟩ := h
  exact ⟨⟨j,hj,.inl ⟨nu,x,.inr l.1⟩⟩,_,hp,l.1⟩

lemma duplicateCost (g : State f L H) (c : Core f L) (hj : j ∈ a.arms)
    (hp : owner j ∈ a.hosts) (x : Active L H j U) (y : Active L H j V) (ne : U ≠ V) :
    Cost L H (Used L a) := by
  have sx := x.2.2.2.2
  have sy := y.2.2.2.2
  exact Cost.twins x.1 y.1 x.2.1 y.2.1 (activeUsed hj hp x) (activeUsed hj hp y) ne
    (shortSame g c.su (mem_inter.mp sx.1).1 x.1 y.1 sx.2 sy.2)

lemma validSingle (c : Core f L) (r : i ∈ roots L) (mi : mate i ∉ L)
    (h : OwnCut L H i U) : Valid L H (singleFree i) := by
  refine build c r (by simp [singleFree,mi]) (by exact .inr (.inr (.inr (.inr (.inl rfl)))))
    (by simp [singleFree]) (.inl (by simp [singleFree])) ?_ (by simp [singleFree])
  exact fun _ => ownCost (Alt.first _) (mem_insert_self _ _)
    (mem_insert_of_mem (mem_singleton_self _)) h

lemma validWeak (c : Core f L) (r : i ∈ roots L) (mi : mate i ∉ L)
    (h : Active L H i U) : Valid L H (singleWeak i) := by
  refine build c r (by simp [singleWeak,mi]) (.inl rfl) (by simp [singleWeak])
    (.inl ?_) (by simp [singleWeak]) (by simp [singleWeak])
  intro p m
  exact ⟨i,Alt.first _,(mem_singleton.mp m).symm,U,h⟩

lemma validBase (c : Core f L) (r : i ∈ roots L) (mi : mate i ∉ L)
    (h : BaseSplit L H i U)
    (q : owner (mate i) ∉ L → ∃ V, MateCut L H i V) :
    Valid L H (cleanWeak (par ∩ L) i) := by
  refine build c r (by simp [cleanWeak,mi]) (.inr (.inl rfl)) (by simp [cleanWeak])
    (.inr ⟨rfl,rfl,U,h⟩) (by simp [cleanWeak]) ?_
  intro _ n
  have nq : owner (mate i) ∉ L := by
    intro a
    exact n (ite_eq_left (mem_inter.mpr ⟨own _,a⟩))
  exact ⟨by simp [cleanWeak,mateHosts,nq],q nq⟩

lemma validFailed (g : State f L H) (c : Core f L) (r : i ∈ roots L)
    (m : Wide.Miss L H i) : Valid L H (carried (par ∩ L) i) := by
  refine build c r (by simp [carried,m.2.1]) (.inr (.inr (.inl rfl))) (fun _ => m)
    (.inl (by simp [carried])) (by simp [carried]) ?_
  intro _ n
  have nq : owner (mate i) ∉ L := by
    intro a
    exact n (ite_eq_left (mem_inter.mpr ⟨own _,a⟩))
  exact ⟨by simp [carried,mateHosts,nq],missQ g c m nq⟩

lemma chooseSingle (g : State f L H) (c : Core f L) (r : i ∈ roots L)
    (mi : mate i ∉ L) : ∃ a : Alt, a.i = i ∧ Valid L H a := by
  have bi := (mem_filter.mp r).1
  by_cases localExists : ∃ U ∈ H, Fresh L U ∧ AttackLocal i U
  · obtain ⟨U,u,nu,h⟩ := localExists
    rcases rawCases g c bi mi u nu h with a|a|b
    · exact ⟨_,rfl,validSingle c r mi a⟩
    · exact ⟨_,rfl,validWeak c r mi a⟩
    · by_cases q : owner (mate i) ∈ L
      · exact ⟨_,rfl,validBase c r mi b (fun n => (n q).elim)⟩
      obtain ⟨V,a|a|a⟩ := alternate g c bi mi q
      · exact ⟨_,rfl,validSingle c r mi a⟩
      · exact ⟨_,rfl,validWeak c r mi a⟩
      · exact ⟨_,rfl,validBase c r mi b (fun _ => ⟨V,a⟩)⟩
  · exact ⟨_,rfl,validFailed g c r ⟨bi,mi,localExists⟩⟩

lemma validTwins (c : Core f L) (r : i ∈ roots L) (mi : mate i ∈ L)
    (x : Active L H i U) (y : Active L H (mate i) V) : Valid L H (twinWeak i) := by
  refine build c r (by simp [twinWeak,mi]) (.inr (.inr (.inr (.inl rfl)))) (by simp [twinWeak])
    (.inl ?_) (by simp [twinWeak]) (by simp [twinWeak])
  intro p m
  rcases mem_insert.mp m with e|e
  · exact ⟨i,Alt.first _,e.symm,U,x⟩
  · exact ⟨mate i,by simp [Alt.arms,twinWeak],(mem_singleton.mp e).symm,V,y⟩

lemma validPaid (c : Core f L) (r : i ∈ roots L) (mi : mate i ∈ L)
    (hj : j = i ∨ j = mate i) (h : Active L H j U)
    (z : Cost L H (Used L (twinFree i j))) : Valid L H (twinFree i j) := by
  refine build c r (by simp [twinFree,mi]) ?_ (by simp [twinFree])
    (.inl ?_) (fun _ => z) (by simp [twinFree])
  · right; right; right; right; right
    exact hj.imp (fun e => congrArg (twinFree i) e) (fun e => congrArg (twinFree i) e)
  · intro p m
    exact ⟨j,by simpa only [Alt.arms,twinFree,ite_true,mem_insert,mem_singleton] using hj,
      (mem_singleton.mp m).symm,U,h⟩

lemma twinOwnCost (pi : i ∈ pairs)
    (a : OwnCut L H i U ∨ OwnCut L H (mate i) U) (j : ℕ) :
    Cost L H (Used L (twinFree i j)) := by
  rcases a with a|a
  · exact ownCost (Alt.first _) (by simp [twinFree]) (by simp [twinFree]) a
  · exact ownCost (by simp [Alt.arms,twinFree]) (by simp [twinFree,sameBase pi])
      (by simp [twinFree]) a

lemma selectPaid (c : Core f L) (r : i ∈ roots L) (mi : mate i ∈ L)
    (a : OwnCut L H i U ∨ OwnCut L H (mate i) U)
    (h : Active L H i V ∨ Active L H (mate i) V) :
    ∃ a : Alt, a.i = i ∧ Valid L H a := by
  have pi := broken_pair (mem_filter.mp r).1
  rcases h with h|h
  · exact ⟨_,rfl,validPaid c r mi (.inl rfl) h (twinOwnCost pi a i)⟩
  · exact ⟨_,rfl,validPaid c r mi (.inr rfl) h (twinOwnCost pi a (mate i))⟩

lemma ownShort (a : OwnCut L H i U ∨ OwnCut L H (mate i) U) : Controlled L U := by
  rcases a with a|a <;> exact a.2.2.1.controlled

lemma chooseDouble (g : State f L H) (c : Core f L) (r : i ∈ roots L)
    (mi : mate i ∈ L) : ∃ a : Alt, a.i = i ∧ Valid L H a := by
  have bi := (mem_filter.mp r).1
  have ok := Hybrid.doubleEligible g c.su bi mi
  obtain ⟨U,u,cu,_⟩ := zCandidate_for g c.su ok false
  obtain ⟨V,v,ne,cv⟩ := zPair_forces_two g c.su ok mi u
  have pick {X} (hx : X ∈ H) (cx : ZCandidate L i X) :
      (OwnCut L H i X ∨ OwnCut L H (mate i) X) ∨
        Active L H i X ∨ Active L H (mate i) X := by
    rcases twinCases g c bi mi hx cx with t|t|t
    · exact .inl (.inl t)
    · exact .inl (.inr t)
    · exact .inr t
  rcases pick u cu with a|a <;> rcases pick v cv with b|b
  · exact (ne (uniqueControlled g v u cv.1 cu.1 (ownShort b) (ownShort a))).elim
  · exact selectPaid c r mi a b
  · exact selectPaid c r mi b a
  · rcases a with a|a <;> rcases b with b|b
    · refine ⟨twinFree i i,rfl,validPaid c r mi (.inl rfl) a ?_⟩
      exact duplicateCost g c (Alt.first _) (by simp [twinFree]) b a ne
    · exact ⟨_,rfl,validTwins c r mi a b⟩
    · exact ⟨_,rfl,validTwins c r mi b a⟩
    · refine ⟨twinFree i (mate i),rfl,validPaid c r mi (.inr rfl) a ?_⟩
      exact duplicateCost g c (by simp [twinFree,Alt.arms]) (by simp [twinFree]) b a ne

theorem chooseAlt (g : State f L H) (c : Core f L) (r : i ∈ roots L) :
    ∃ a : Alt, a.i = i ∧ Valid L H a := by
  by_cases mi : mate i ∈ L
  · exact chooseDouble g c r mi
  · exact chooseSingle g c r mi

end TapeRigidity.JD04.FourPlan
end

end

/- FourPlan -/
section

/- The choices cover exactly the six missing arms. Distinct choices
   cannot split a common gap because their possible hosts are disjoint.
   The local rank allowance gives one common permitted host. -/

noncomputable section
open Finset BalancedCuts
open scoped Classical
namespace TapeRigidity.JD04.FourPlan

variable {f : ℕ → ℕ} {L U V : Block} {H : Family} {i j p q : ℕ}
  {a b : Alt} {S : Finset Alt}

lemma BaseSplit.splitAt (x : BaseSplit L H i U) (m : p ∈ baseWeak i) :
    FourHybrid.SplitAt H (base i) (gap p) U := by
  apply x.2.2.2.2.split
  rw [FourHybrid.slots,mem_insert,mem_singleton]
  rw [baseWeak,mem_insert,mem_singleton] at m
  exact m.imp (congrArg gap) (congrArg gap)

lemma BaseSplit.size (x : BaseSplit L H i U) : (baseWeak i).card = 2 := by
  have e : (baseWeak i).image gap = FourHybrid.slots (base i) := by
    simp [baseWeak,FourHybrid.slots,pivot]
  have upper : (baseWeak i).card ≤ 2 := (card_insert_le _ _).trans (by simp)
  have h : ((baseWeak i).image gap).card ≤ (baseWeak i).card := card_image_le
  rw [e,x.2.2.2.2.two] at h
  omega

lemma Active.splitAt (x : Active L H i U) :
    FourHybrid.SplitAt H (owner i) (gap (Matching.near i)) U := by
  obtain ⟨_,_,l,_,_,j,_,_,_,m,_,_,e⟩ := x
  have eq := l.2 _ (own _) m.1
  rw [eq] at e
  exact ⟨l,e⟩

lemma Valid.active (v : Valid L H a) (h : ¬ (a.two = false ∧ a.weak.card = 2))
    (m : p ∈ a.weak) : ∃ j ∈ a.arms, Matching.near j = p ∧ ∃ U, Active L H j U := by
  rcases v.split with d|⟨t,e,_,b⟩
  · exact d p m
  · exact (h ⟨t,by rw [e,b.size]⟩).elim

lemma Valid.baseSplit (v : Valid L H a) (t : a.two = false) (w : a.weak.card = 2) :
    a.weak = baseWeak a.i ∧ ∃ U, BaseSplit L H a.i U := by
  rcases v.split with d|⟨_,e,b⟩
  · have s : a.weak ⊆ {Matching.near a.i} := by
      intro p hp
      obtain ⟨j,hj,rfl,_⟩ := d p hp
      have e : j = a.i := by simpa [Alt.arms,t] using hj
      rw [e]
      exact mem_singleton_self _
    have b := card_le_card s
    rw [w,card_singleton] at b
    omega
  · exact ⟨e,b⟩

lemma Valid.address (v : Valid L H a) (m : p ∈ a.weak) :
    ∃ q ∈ a.occ, ∃ U ∈ H, FourHybrid.SplitAt H q (gap p) U := by
  rcases v.split with d|⟨_,e,U,b⟩
  · obtain ⟨j,hj,rfl,U,x⟩ := d p m
    exact ⟨owner j,mem_insert_of_mem (mem_image_of_mem owner hj),U,x.1,x.splitAt⟩
  · exact ⟨base a.i,mem_insert_self _ _,U,b.1,b.splitAt (e ▸ m)⟩

lemma Valid.weakDisjoint (g : State f L H) (c : Core f L)
    (v : Valid L H a) (w : Valid L H b) (ne : a.i ≠ b.i) :
    Disjoint a.weak b.weak := by
  apply disjoint_left.mpr
  intro p hp hq
  obtain ⟨q,qm,U,u,x⟩ := v.address hp
  obtain ⟨r,rm,V,z,y⟩ := w.address hq
  have e := FourHybrid.hostEq g u z x y
  exact disjoint_left.mp (v.disjoint c w ne) qm (e.symm ▸ rm)

lemma Valid.labelAt (g : State f L H) (c : Core f L)
    (v : Valid L H a) (m : p ∈ a.weak) :
    (∃ i ∈ a.arms, Matching.near i = p ∧ label f (gap (owner i)) = label f (gap p)) ∨
    (a.two = false ∧ a.weak = baseWeak a.i ∧
      label f (pivot (base a.i+28)) = label f (pivot (base a.i+56))) := by
  rcases v.split with d|⟨t,e,U,b⟩
  · obtain ⟨i,hi,rfl,_,x⟩ := d p m
    exact .inl ⟨i,hi,rfl,x.labels g c (v.sub hi)⟩
  · exact .inr ⟨t,e,b.labels g c (mem_filter.mp v.root).1⟩

structure Plan (L : Block) (H : Family) (S : Finset Alt) : Prop where
  valid : ∀ a ∈ S, Valid L H a
  cover : S.biUnion Alt.arms = broken L
  count : ∑ a ∈ S, a.arms.card = 6
  separate : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint a.occ b.occ
  gaps : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint a.weak b.weak
  free : (S.filter fun a => a.free = true).card ≤ 1
  host : ∃ q ∈ par, ∀ a ∈ S, q ∈ a.hosts

lemma commonHost (g : State f L H) (all : ∀ a ∈ S, Valid L H a)
    (unique : ∀ a ∈ S, ∀ b ∈ S, a.free = true → b.free = true → a = b) :
    ∃ p ∈ par, ∀ a ∈ S, p ∈ a.hosts := by
  by_cases h : ∃ a ∈ S, a.free = false ∧ a.hosts ≠ par
  · obtain ⟨a,ha,n,w⟩ := h
    exact ⟨_,own _,fun b hb => (all _ ha).hostAgree g (all _ hb) n w⟩
  have forced {a : Alt} (ha : a ∈ S) (r : a.hosts ≠ par) : a.free = true :=
    Bool.eq_true_of_not_eq_false (fun e => h ⟨a,ha,e,r⟩)
  by_cases k : ∃ a ∈ S, a.hosts ≠ par
  · obtain ⟨a,ha,r⟩ := k
    obtain ⟨_,_,_,_,⟨p,hp,_⟩,_⟩ := (all _ ha).cost (.inr r)
    have pm := (all _ ha).hosts hp
    refine ⟨p,pm,?_⟩
    intro b hb
    by_cases e : b.hosts = par
    · rw [e];exact pm
    · rw [← unique _ ha _ hb (forced ha r) (forced hb e)]
      exact hp
  · refine ⟨0,by decide,?_⟩
    intro a ha
    rw [show a.hosts = par from by_contra fun n => k ⟨a,ha,n⟩]
    decide

lemma assemble (g : State f L H) (c : Core f L) (all : ∀ a ∈ S, Valid L H a)
    (inj : Set.InjOn Alt.i (↑S : Set Alt)) (cover : S.biUnion Alt.arms = broken L) :
    Plan L H S := by
  have ne {a b : Alt} (ha : a ∈ S) (hb : b ∈ S) (d : a ≠ b) : a.i ≠ b.i :=
    fun e => d (inj ha hb e)
  have sep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint a.occ b.occ :=
    fun _ ha _ hb d => (all _ ha).disjoint c (all _ hb) (ne ha hb d)
  have ds : Set.PairwiseDisjoint (↑S : Set Alt) Alt.arms := by
    intro a ha b hb d
    apply disjoint_left.mpr
    intro i hi hj
    exact disjoint_left.mp (sep _ ha _ hb d)
      (mem_insert_of_mem (mem_image_of_mem owner hi)) (mem_insert_of_mem (mem_image_of_mem owner hj))
  have unique : ∀ a ∈ S, ∀ b ∈ S, a.free = true → b.free = true → a = b :=
    fun _ ha _ hb fa fb => inj ha hb ((all _ ha).freeUnique g c (all _ hb) fa fb)
  refine ⟨all,cover,?_,sep,fun _ ha _ hb d =>
    (all _ ha).weakDisjoint g c (all _ hb) (ne ha hb d),?_,commonHost g all unique⟩
  · rw [← card_biUnion ds,cover,c.size]
  · apply card_le_one.mpr
    intro a ha b hb
    exact unique _ (mem_filter.mp ha).1 _ (mem_filter.mp hb).1
      (mem_filter.mp ha).2 (mem_filter.mp hb).2

theorem plan (g : State f L H) (m : (par ∩ L).card = 4) :
    ∃ S : Finset Alt, Plan L H S := by
  have c := core g m
  have choose : ∀ i ∈ roots L, ∃ a : Alt, a.i = i ∧ Valid L H a :=
    fun _ h => chooseAlt g c h
  have : Nonempty Alt := ⟨singleFree 0⟩
  choose! D e v using choose
  let S := (roots L).image D
  have all : ∀ a ∈ S, Valid L H a := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact v _ hi
  have inj : Set.InjOn Alt.i (↑S : Set Alt) := by
    intro a ha b hb t
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    rw [e _ hi,e _ hj] at t
    exact congrArg D t
  refine ⟨S,assemble g c all inj ?_⟩
  apply Subset.antisymm
  · intro i hi
    obtain ⟨a,ha,m⟩ := mem_biUnion.mp hi
    exact (all _ ha).sub m
  · intro i bi
    by_cases r : i ∈ roots L
    · refine mem_biUnion.mpr ⟨D i,mem_image_of_mem D r,?_⟩
      have h := (D i).first
      rw [e i r] at h
      exact h
    have mi : mate i ∈ L := by_contra fun n => r (mem_filter.mpr ⟨bi,.inl n⟩)
    have pi := broken_pair bi
    have bm := Hybrid.mateBroken bi mi
    have lt : mate i < i := by
      rcases lt_trichotomy i (mate i) with l|d|l
      · exact (r (mem_filter.mpr ⟨bi,.inr l⟩)).elim
      · exact (own_ne pi (congrArg owner d)).elim
      · exact l
    have rm : mate i ∈ roots L :=
      mem_filter.mpr ⟨bm,.inr (by rw [mate2 pi];exact lt)⟩
    have t := (v _ rm).twin.mpr (by rw [e _ rm,mate2 pi];exact broken_lost bi)
    refine mem_biUnion.mpr ⟨D _,mem_image_of_mem D rm,?_⟩
    rw [Alt.arms,ite_eq_left t,e _ rm,mate2 pi]
    simp

lemma Plan.localCost (s : Plan L H S) {a : Alt} (ha : a ∈ S)
    (r : a.free = true ∨ a.hosts ≠ par) : LocalCost L H := (s.valid _ ha).localCost r

lemma Plan.owners (s : Plan L H S) (c : Core f L) :
    touched L = (par ∩ L) ∪ (S.biUnion Alt.arms).image owner := by
  rw [s.cover]
  have eq : (par ∩ L).image owner = par ∩ L := by
    apply Subset.antisymm
    · intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      rw [own_par (mem_inter.mp hj).1]
      exact hj
    · intro i hi
      exact mem_image.mpr ⟨i,hi,own_par (mem_inter.mp hi).1⟩
  exact (congrArg (Finset.image owner) c.losses).trans (by rw [image_union,eq])

end TapeRigidity.JD04.FourPlan
end

end

/- Packet -/
section

noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04


namespace Wide

/- Only the low 3,654 positions are needed for two and three lost
   parents. Each arm records the positions with at least one or both
   overlaps, the possible other parents on its unambiguous face, and
   four points that can witness two faces having the same orientation. -/
def low : ℕ := 2 ^ 3654 - 1

def focus (i : ℕ) : ℕ := low &&& invert (missing (base i) ||| missing (owner i))

def hot (i : ℕ) := focus i &&& (risk missing i false ||| risk missing i true)

def cold (i : ℕ) := focus i &&& (risk missing i false &&& risk missing i true)

def brightSide (i : ℕ) (s : Bool) :=
  hot i &&& invert (risk missing i s)

def watch (q : ℕ) := if q = 30 then 148 else if q = 31 then 147 else if q = 32 then 161 else 4

def recordAt (i : ℕ) (s : Bool) (q : ℕ) :=
  brightSide i s &&& (if q < 30 then invert (join (ban i s) (entries (q-2)))
    else ban i s (watch q))

def stats (i q : ℕ) : ℕ :=
  if q = 0 then hot i else if q = 1 then cold i
  else recordAt i false q ||| recordAt i true q

def Correct (D : ℕ → ℕ → ℕ) (i : ℕ) := ∀ q ∈ range 34, D i q = stats i q

instance (D : ℕ → ℕ → ℕ) (i : ℕ) : Decidable (Correct D i) := by
  unfold Correct
  infer_instance

end Wide

end TapeRigidity.JD04
end

end

/- High -/
section

noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04


namespace Wide

/- A residual gap must not already have been ruled out, or lie on
   the mandatory whole row. Two potential residual gaps are needed
   for a nonzero reading, by the stripe condition. -/
def leftAt (i : ℕ) (s : Bool) (p : ℕ) :=
  missing p &&& invert (ban i s (gap p) ||| spread (anchor i s) (gap p))

def hazard (i : ℕ) (s : Bool) :=
  risk missing i s ||| clash (leftAt i s) (List.range 28)

def anyHazard (i : ℕ) :=
  hazard i false ||| hazard i true

def bothHazard (i : ℕ) :=
  hazard i false &&& hazard i true

def dataAt (i q : ℕ) :=
  if q < 34 then stats i q else if q = 34 then anyHazard i else bothHazard i

def Verified (D : ℕ → ℕ → ℕ) (i : ℕ) := ∀ q ∈ range 36, D i q = dataAt i q

instance (D : ℕ → ℕ → ℕ) (i : ℕ) : Decidable (Verified D i) := by
  unfold Verified
  infer_instance

lemma Verified.lower {D : ℕ → ℕ → ℕ} {i : ℕ} (h : Verified D i) : Correct D i := by
  intro q hq
  have u := mem_range.mp hq
  rw [h q (mem_range.mpr (by omega)),dataAt,ite_eq_left u]

end Wide

end TapeRigidity.JD04
end

end

/- Narrow -/
section

/- When the possible gap support has size at most one, no gap survives.
   The signal argument then only needs children actually in the cover. -/

noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04

variable {f : ℕ → ℕ} {L J T U A B X : Block} {H : Family} {p q : ℕ}

lemma Decomp.noGap (h : Decomp L U J T) (g : State f L H)
    (su : Set.InjOn owner (↑L : Set ℕ)) (br : ∀ i ∈ touched L, label f (gap i) ≠ 0)
    (u : U ∈ H) (m : T.card ≤ 1) : T = ∅ := by
  have := not_one_gap br h.gaps (h.silent g su u)
  exact card_eq_zero.mp (by omega)

lemma Decomp.fewGaps (h : Decomp L U J T) (g : State f L H)
    (su : Set.InjOn owner (↑L : Set ℕ)) (br : ∀ i ∈ touched L, label f (gap i) ≠ 0)
    (u : U ∈ H) (sub : T ⊆ B) (m : B.card ≤ 2) : T = ∅ ∨ T = B := by
  by_cases a : T.card ≤ 1
  · exact .inl (h.noGap g su br u a)
  · exact .inr (eq_of_subset_of_card_le sub (by omega))

lemma Decomp.emptyReading (h : Decomp L U J T) (su : Set.InjOn owner (↑L : Set ℕ))
    (dom : U ⊆ pts) (e : T = ∅) (d : Signal) (gd : Guard L (J ∩ kids) d) :
    ∑ x ∈ U, d x = 0 := by
  have z (i : ℕ) (hi : i ∈ J) : ∑ x ∈ row i, d x = 0 := by
    rcases mem_union.mp (h.rows hi) with a|a
    · exact gd.parents _ (mem_sdiff.mp a).1 (mem_sdiff.mp a).2
    · exact gd.children _ (mem_inter.mpr ⟨hi,wideKids_sub L a⟩) (wideKid_kept su a)
  have total : ∑ x ∈ J.biUnion row ∪ T.image gap, d x = 0 := by
    rw [e,image_empty,union_empty,sum_biUnion h.disjoint,sum_eq_zero z]
  rcases h.face with a|a
  · rwa [a]
  rw [← a,sum_sdiff_eq_sub dom,gd.total,zero_sub,neg_eq_zero] at total
  exact total

lemma kid_toll (J : Block) : toll (J ∩ kids) ≤ (J ∩ kids).card * 4 := by
  exact (sum_le_card_nsmul _ (fun i => mass (row i)) 4
    (fun _ hi => toll_child (mem_inter.mp hi).2)).trans (by rw [smul_eq_mul])

lemma Decomp.emptyControlled (h : Decomp L U J T) (su : Set.InjOn owner (↑L : Set ℕ))
    (dom : U ⊆ pts) (e : T = ∅) (m : (J ∩ kids).card ≤ 14) : Controlled L U := by
  have := kid_toll J
  exact ⟨J ∩ kids,inter_subset_right,by omega,by omega,h.emptyReading su dom e⟩

lemma Decomp.emptyShort (h : Decomp L U J T) (su : Set.InjOn owner (↑L : Set ℕ))
    (dom : U ⊆ pts) (e : T = ∅) (m : (J ∩ kids).card ≤ 9) : ShortControl L U := by
  have := kid_toll J
  exact ⟨J ∩ kids,inter_subset_right,by omega,by omega,h.emptyReading su dom e⟩

namespace Wide

lemma controlledWithin (g : State f L H)
    (su : Set.InjOn owner (↑L : Set ℕ)) (br : ∀ i ∈ touched L, label f (gap i) ≠ 0)
    (u : U ∈ H) (h : X = U ∨ X = pts \ U)
    (dis : Set.PairwiseDisjoint (↑A : Set ℕ) row) (sub : B ⊆ par ∩ L)
    (cover : ∀ x ∈ X, (∃ p ∈ B, x = gap p) ∨
      ∃ i ∈ A, i ∈ carrierRows L ∧ x ∈ row i ∧ row i ⊆ X)
    (gaps : B.card ≤ 1) (childs : (A ∩ kids).card ≤ 14) : Controlled L U := by
  obtain ⟨J,T,a,b,c,_⟩ := makeDecompCore h dis sub cover
  exact a.emptyControlled su (mem_powerset.mp (g.dom u))
    (a.noGap g su br u ((card_le_card b).trans gaps))
    ((card_le_card (inter_subset_inter c (Subset.refl _))).trans childs)

lemma shortWithin (g : State f L H)
    (su : Set.InjOn owner (↑L : Set ℕ)) (br : ∀ i ∈ touched L, label f (gap i) ≠ 0)
    (u : U ∈ H) (h : X = U ∨ X = pts \ U)
    (dis : Set.PairwiseDisjoint (↑A : Set ℕ) row) (sub : B ⊆ par ∩ L)
    (cover : ∀ x ∈ X, (∃ p ∈ B, x = gap p) ∨
      ∃ i ∈ A, i ∈ carrierRows L ∧ x ∈ row i ∧ row i ⊆ X)
    (gaps : B.card ≤ 1) (childs : (A ∩ kids).card ≤ 9) : ShortControl L U := by
  obtain ⟨J,T,a,b,c,_⟩ := makeDecompCore h dis sub cover
  exact a.emptyShort su (mem_powerset.mp (g.dom u))
    (a.noGap g su br u ((card_le_card b).trans gaps))
    ((card_le_card (inter_subset_inter c (Subset.refl _))).trans childs)

lemma pairWithin (g : State f L H)
    (su : Set.InjOn owner (↑L : Set ℕ)) (br : ∀ i ∈ touched L, label f (gap i) ≠ 0)
    (u : U ∈ H) (h : X = U ∨ X = pts \ U)
    (dis : Set.PairwiseDisjoint (↑A : Set ℕ) row) (sub : B ⊆ par ∩ L)
    (cover : ∀ x ∈ X, (∃ p ∈ B, x = gap p) ∨
      ∃ i ∈ A, i ∈ carrierRows L ∧ x ∈ row i ∧ row i ⊆ X)
    (gaps : B.card ≤ 2) (ne : p ≠ q)
    (e : B = {p,q} ∨ ((par ∩ L) \ B) = {p,q}) : Tracked L p {q} U := by
  obtain ⟨J,T,a,b⟩ := makeDecompWithin h dis sub cover
  have us := mem_powerset.mp (g.dom u)
  rcases a.fewGaps g su br u b gaps with z|rfl
  · exact .inr (.inl (a.gapZero su us (.inl z)))
  · exact .inr (.inr ⟨q,mem_singleton_self _,a.gapPair su us ne e⟩)

end Wide

end TapeRigidity.JD04
end

end

/- HighSound -/
section

noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04


namespace Wide
open FourPlan
variable {f : ℕ → ℕ} {L K J U V : Block} {H : Family} {p q r i j k x y t : ℕ}

variable {s : Bool} {M : ℕ → ℕ → ℕ}

def restGaps (L : Block) (k i : ℕ) (s : Bool) :=
  (par ∩ L).filter (fun p => (leftAt i s p).testBit k = true)

lemma restSmall (k i : ℕ) (s : Bool)
    (n : ¬ (hazard i s).testBit k = true) : (restGaps L k i s).card ≤ 1 := by
  apply card_le_one.mpr
  intro p hp q hq
  obtain ⟨z,tp⟩ := mem_filter.mp hp
  obtain ⟨w,tq⟩ := mem_filter.mp hq
  by_contra d
  apply n
  rw [hazard,Nat.testBit_or,Bool.or_eq_true]
  exact .inr (clashAt (List.mem_range.mpr (mem_range.mp (mem_inter.mp z).1))
    (List.mem_range.mpr (mem_range.mp (mem_inter.mp w).1)) d tp tq)

lemma Tagged.zero (u : Tagged L H i s U) (g : State f L H) (c : Core f L)
    (m : Miss L H i) (l : Lane L k) (n : ¬ (hazard i s).testBit k = true) :
    GapZero L U := by
  have side := face_eq U (pivot i)
  have pi := broken_pair m.1
  have good : ¬ (risk missing i s).testBit k = true := by
    rw [hazard,Nat.testBit_or,Bool.or_eq_true] at n
    exact fun h => n (.inl h)
  have clear := u.clear g c.su l
  obtain ⟨_,onX,_⟩ := side_data g c.su u.mem u.wide side
  have dj : Set.PairwiseDisjoint (↑(possible k (ban i s)) : Set ℕ) row :=
    errors_disjoint good
  suffices cover : ∀ x ∈ face pts U (pivot i), (∃ p ∈ restGaps L k i s, x = gap p) ∨
      ∃ j ∈ possible k (ban i s), j ∈ carrierRows L ∧ x ∈ row j ∧ row j ⊆ face pts U (pivot i) by
    obtain ⟨J,T,d,b⟩ := makeDecompWithin side dj (filter_subset _ _) cover
    have h := d.noGap g c.su c.br u.mem ((card_le_card b).trans (restSmall k i s n))
    exact d.gapZero c.su (mem_powerset.mp (g.dom u.mem)) (.inl h)
  intro x hx
  rcases errors_cover l onX clear good x hx with ⟨p,hp,rfl⟩|a
  · by_cases e : (anchor i s).testBit (gap p) = true
    · have w := anchorPar pi s
      have z := m.keep c.su
      have h := anchorKept z.1 z.2 s
      have ac : anchorIndex i s ∈ carrierRows L := mem_carrierRows.mpr (.inl ⟨w,h⟩)
      have a := u.pos
      rw [anchorRow pi] at a
      have t : gap p ∈ row (anchorIndex i s) := List.mem_toFinset.mpr ((from_bits ..).mp e)
      refine .inr ⟨_,mem_filter.mpr ⟨par_rows w,?_⟩,ac,t,a⟩
      rw [allowed,Nat.testBit_and,Bool.and_eq_true,l.live _ (par_rows w),l.neg,joinAt]
      refine ⟨ac,?_⟩
      rintro ⟨y,hy,ey⟩
      exact clear _ (a (row_targets (par_rows w) ▸ List.mem_toFinset.mpr hy)) ey
    · refine .inl ⟨p,mem_filter.mpr ⟨hp,?_⟩,rfl⟩
      rw [leftAt,Nat.testBit_and,Bool.and_eq_true,l.code _ (mem_inter.mp hp).1,
        l.neg,Nat.testBit_or,Bool.or_eq_true,l.positive]
      exact ⟨hp,fun z => z.elim (clear _ hx) e⟩
  · exact .inr a

lemma Miss.hazards (m : Miss L H i) (g : State f L H) (c : Core f L)
    (l : Lane L k) (v : Verified M i) :
    (M i 34).testBit k = true ∧ (LocalCost L H → (M i 35).testBit k = true) := by
  obtain ⟨U,V,u,w,d⟩ := m.tags g c.su
  have a : M i 34 = anyHazard i := v 34 (by decide)
  have b : M i 35 = bothHazard i := v 35 (by decide)
  rw [a,b,anyHazard,bothHazard,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Bool.and_eq_true]
  constructor
  · by_contra h
    have hu := u.zero g c m l (fun z => h (.inl z))
    have hv := w.zero g c m l (fun z => h (.inr z))
    exact d (uniqueGapModulo (Z:=∅) g c.m.le (by simp) (by simp) u.mem w.mem u.fresh w.fresh
      (notMem_empty _) (notMem_empty _) (.inr (fun d gd _ => hu d gd))
      (.inr (fun d gd _ => hv d gd)))
  intro h
  constructor
  · by_contra z
    exact h.notZero g c u.mem u.fresh u.wide (u.zero g c m l z)
  · by_contra z
    exact h.notZero g c w.mem w.fresh w.wide (w.zero g c m l z)

end Wide

end TapeRigidity.JD04
end

end

/- HighProbe -/
section

/- At a lone possible zero reading, four probe points suffice to
   distinguish the orientation. The other same-side parent, if any,
   is determined by the arm and its orientation. Index 28 means no
   other parent. Both assertions are checked against the lane masks. -/

noncomputable section
open Finset BalancedCuts
namespace TapeRigidity.JD04.Wide

def probe4 (q : ℕ) := if q = 0 then 148 else if q = 1 then 47 else if q = 2 then 24 else 1

def live4 (i : ℕ) :=
  missing (owner (mate i)) &&& invert (missing (base i) ||| missing (owner i)) &&& invert low

def zeroSide (i : ℕ) (s : Bool) :=
  live4 i &&& hazard i (!s) &&& invert (hazard i s)

def zeroProbe (i x : ℕ) :=
  (zeroSide i false &&& ban i false x) ||| (zeroSide i true &&& ban i true x)

def extraRow (i : ℕ) (s : Bool) : ℕ :=
  if s then
    match i with
    | 76 => 27
    | 77 => 14
    | 78 => 15
    | 79 => 16
    | 81 => 18
    | 82 => 19
    | _ => 28
  else
    match i with
    | 56 => 26
    | 58 => 21
    | 61 => 24
    | 62 => 25
    | 70 => 12
    | 71 => 13
    | 72 => 7
    | 74 => 9
    | 75 => 10
    | 82 => 17
    | 83 => 18
    | _ => 28

def otherAllowed (i : ℕ) (s : Bool) (p : ℕ) :=
  if p = owner i ∨ p = base i ∨ p = extraRow i s then 0
  else invert (missing p ||| join (ban i s) (entries p))

def badSide (i : ℕ) (s : Bool) :=
  zeroSide i s &&& join (otherAllowed i s) (List.range 28)

def badRows (i : ℕ) := badSide i false ||| badSide i true

def ProbeVerified (D : ℕ → ℕ → ℕ) (i : ℕ) :=
  (∀ q ∈ range 4, D i (36+q) = zeroProbe i (probe4 q)) ∧ badRows i = 0

instance (D : ℕ → ℕ → ℕ) (i : ℕ) : Decidable (ProbeVerified D i) := by
  unfold ProbeVerified
  infer_instance

def owesZero (D : ℕ → ℕ → ℕ) (i : ℕ) :=
  live4 i &&& D i 34 &&& invert (D i 35)

def sharedProbe (D : ℕ → ℕ → ℕ) (i j : ℕ) :=
  join (fun q => D i (36+q) &&& D j (36+q)) (List.range 4)

def ProbePairs (D : ℕ → ℕ → ℕ) :=
  ∀ i ∈ pairs, ∀ j ∈ pairs, i < j →
    owner i ≠ owner j → owner i ≠ base j → base i ≠ owner j → base i ≠ base j →
    ¬ (i = 75 ∧ j = 82) →
    (owesZero D i &&& owesZero D j &&& invert (sharedProbe D i j)) = 0

instance (D : ℕ → ℕ → ℕ) : Decidable (ProbePairs D) := by
  unfold ProbePairs
  infer_instance

end TapeRigidity.JD04.Wide
end

end
