import Conjectures.TriangleLogSaving.Og04.Sparse
import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Complete
import Conjectures.TriangleLogSaving.Og04.Propagation
import Conjectures.TriangleLogSaving.Og04.LocalReadings

/- Specialization of JD04, FourPlan (wcwishson). Only the recovery-dependent
   arguments change. The original finite certificates are imported unchanged. -/

section
noncomputable section
open Finset BalancedCuts
open scoped Classical
namespace TapeRigidity.JD04.Matching
variable {f : ℕ → ℕ} {L U V T : Block} {H C Z : Family} {i j p q y : ℕ}

lemma saturate_tests (g : TestState f L H) (su : Set.InjOn owner (↑L : Set ℕ))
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
    refine FourHybrid.rankOn_tests g su (erase_subset _ _) good ?_
    intro U hu
    by_cases c : Controlled L U
    · exact .inl c
    obtain ⟨x,hx,r⟩ := (all U hu).resolve_left c
    by_cases e : x = gap p
    · subst x
      rw [FourHybrid.ReadAt,ite_eq_right (FourHybrid.brightTag br h)] at r
      rcases r with a|⟨q,a,_⟩
      · exact (none ⟨U,hu,c,a⟩).elim
      · exact (tight.not_ge (FourHybrid.pairRank_tests g su br good all (good _ hu).1 a)).elim
    · exact .inr ⟨x,mem_erase.mpr ⟨e,hx⟩,r⟩
  rw [card_erase_add_one ht] at reduced
  exact tight.not_ge (reduced.trans (RawHybrid.tagBound_tests g))

lemma matched_tests (g : TestState f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (br : ∀ q ∈ touched L, label f (gap q) ≠ 0) (sub : T ⊆ broken L)
    (singles : ∀ i ∈ T, mate i ∉ L → ∃ U ∈ H, Fresh L U ∧ AttackLocal i U)
    (closed : ∀ i ∈ T, mate i ∈ L → mate i ∈ T)
    (tight : (par ∩ L).card + ((broken L).card - 6) < T.card + Z.card)
    (extra : ∀ W ∈ Z, W ∈ H ∧ Fresh L W ∧ (∀ q ∈ par, ¬ W ⊆ row q) ∧ Controlled L W)
    (hp : p ∈ par) (lp : p ∈ L) : Supplies L T H p := by
  obtain ⟨D,hD,inj⟩ := RawHybrid.assign_tests g su sub singles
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
      exact FourHybrid.outcome_tests g su br (sub hi) (hD _ hi).1 (hD _ hi).2
    · exact .inl (extra _ h).2.2.2
  rw [← size] at tight
  obtain ⟨U,hu,n,a⟩ := saturate_tests g su br good all tight hp lp
  have ih := (mem_union.mp hu).resolve_right (fun h => n (extra _ h).2.2.2)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ih
  obtain ⟨j,hj,e,l,x⟩ := supplier su sub closed hp lp hi (hD _ hi).2 a
  exact ⟨j,hj,e,D i,(hD _ hi).1,(hD _ hi).2.fresh,n,a,l,x⟩

theorem regular_tests (g : TestState f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (br : ∀ q ∈ touched L, label f (gap q) ≠ 0) (sub : T ⊆ broken L)
    (singles : ∀ i ∈ T, mate i ∉ L → ∃ U ∈ H, Fresh L U ∧ AttackLocal i U)
    (closed : ∀ i ∈ T, mate i ∈ L → mate i ∈ T)
    (tight : (par ∩ L).card + ((broken L).card - 6) < T.card)
    (hp : p ∈ par) (lp : p ∈ L) : Supplies L T H p := by
  exact matched_tests (Z := ∅) g su br sub singles closed (by simpa using tight) (by simp) hp lp

theorem withWide_tests {W : Block} (g : TestState f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (br : ∀ q ∈ touched L, label f (gap q) ≠ 0) (sub : T ⊆ broken L)
    (singles : ∀ i ∈ T, mate i ∉ L → ∃ U ∈ H, Fresh L U ∧ AttackLocal i U)
    (closed : ∀ i ∈ T, mate i ∈ L → mate i ∈ T)
    (tight : (par ∩ L).card + ((broken L).card - 6) ≤ T.card)
    (w : W ∈ H) (nw : Fresh L W) (wide : ∀ q ∈ par, ¬ W ⊆ row q) (ctrl : Controlled L W)
    (hp : p ∈ par) (lp : p ∈ L) : Supplies L T H p := by
  refine matched_tests (Z := {W}) g su br sub singles closed (by simpa using tight) ?_ hp lp
  intro U hu
  obtain rfl := mem_singleton.mp hu
  exact ⟨w,nw,wide,ctrl⟩

end TapeRigidity.JD04.Matching
end
end
section
noncomputable section
open Finset BalancedCuts
open scoped Classical
namespace TapeRigidity.JD04.Reg
variable {f : ℕ → ℕ} {L U V T W : Block} {H : Family} {i j p q : ℕ}

lemma mateCut_tests (g : TestState f L H) (su : Set.InjOn owner (↑L : Set ℕ))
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
  obtain ⟨U,u,ca,_⟩ := zCandidate_for_tests g su ok false
  have loc : Local (owner (mate i)) U := by
    rcases ca.sites pi with s|b|p|q
    · have ub : U ⊆ row (base i) := s.trans (singleton_subset_iff.mpr (memberGap (baseP pi)))
      exact (noLocal ⟨U,u,ca.1,ca.2.1,.inl ub⟩).elim
    · exact (noLocal ⟨U,u,ca.1,ca.2.1,.inl b.1⟩).elim
    · exact (noLocal ⟨U,u,ca.1,ca.2.1,.inr p.1⟩).elim
    · exact q
  exact ⟨U,u,ca.1,loc,zMateRow_tests g su pi cp mi u ca loc⟩

lemma extra_tests (g : TestState f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (br : ∀ p ∈ touched L, label f (gap p) ≠ 0)
    (bi : i ∈ broken L) (mi : mate i ∉ L) (qn : owner (mate i) ∉ L)
    (qr : ∀ j ∈ L, owner j = owner (mate i) → j ∈ broken L)
    (noLocal : ¬ ∃ U ∈ H, Fresh L U ∧ AttackLocal i U) :
    ∃ U ∈ H, Fresh L U ∧ Local (owner (mate i)) U ∧ Controlled L U := by
  obtain ⟨U,u,nu,loc,sub⟩ := mateCut_tests g su bi mi qn noLocal
  have pi := broken_pair bi
  have pm := mateP pi
  have cm : base (mate i) ∈ clean L := by rw [sameBase pi];exact broken_base bi
  refine ⟨U,u,nu,loc,?_⟩
  exact ManyLocal.mateCase_tests g su br pm cm qn
    (fun _ l e => ⟨broken_pair (qr _ l e),broken_base (qr _ l e)⟩)
    (fun l => (mi l).elim) u loc (sub (in_pair pm).1)

lemma noWide_tests (g : TestState f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (br : ∀ p ∈ touched L, label f (gap p) ≠ 0)
    (bi : i ∈ broken L) (mi : mate i ∉ L) (qn : owner (mate i) ∉ L)
    (qr : ∀ j ∈ L, owner j = owner (mate i) → j ∈ broken L)
    (noLocal : ¬ ∃ U ∈ H, Fresh L U ∧ AttackLocal i U)
    (w : W ∈ H) (nw : Fresh L W) (wide : ∀ p ∈ par, ¬ W ⊆ row p) (ctrl : Controlled L W) :
    False := by
  obtain ⟨U,u,nu,loc,c⟩ := extra_tests g su br bi mi qn qr noLocal
  have eq := uniqueControlled_tests g w u nw nu ctrl c
  exact wide _ (own _) (eq.symm ▸ loc.1)

lemma unique_tests (g : TestState f L H)
    (u : U ∈ H) (nu : Fresh L U) (lu : Local p U) (cu : Controlled L U)
    (v : V ∈ H) (nv : Fresh L V) (lv : Local q V) (cv : Controlled L V)
    (hp : p ∈ par) : p = q :=
  lv.2 _ hp ((uniqueControlled_tests g u v nu nv cu cv) ▸ lu.1)

lemma atMostOne_tests (g : TestState f L H) (many : 3 ≤ (par ∩ L).card) : (exceptions L).card ≤ 1 := by
  obtain ⟨_,_,_,_,_,b⟩ := manySplit_tests g (by omega)
  have := budget L
  have := g.ten
  omega

lemma regularOwner_tests (g : TestState f L H) (many : 3 ≤ (par ∩ L).card)
    (qn : q ∉ L) (ln : p ∉ L) (pq : p ≠ q) :
    (∀ j ∈ L, owner j = q → j ∈ broken L) ∨
      (∀ j ∈ L, owner j = p → j ∈ broken L) := by
  by_cases h : q ∈ touched (exceptions L)
  · have small : (touched (exceptions L)).card ≤ 1 := card_image_le.trans (atMostOne_tests g many)
    exact .inr (normal ln (fun a => pq (card_le_one.mp small _ a _ h)))
  · exact .inl (normal qn h)

end TapeRigidity.JD04.Reg
end
end
section
noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04
namespace Wide
variable {f : ℕ → ℕ} {L K J U V : Block} {H : Family} {p q r i j k x y t : ℕ}

lemma faceSide_tests (g : TestState f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (u : U ∈ H) (wide : ∀ s ∈ par, ¬ U ⊆ row s) :
    OnSide L U ∧ OnSide L (pts \ U) := by
  constructor
  · intro x hx
    have xd := mem_powerset.mp (g.dom u) hx
    simpa only [face,ite_eq_left hx] using support_tests g su u wide xd
  · intro x hx
    obtain ⟨xd,n⟩ := mem_sdiff.mp hx
    simpa only [face,ite_eq_right n] using support_tests g su u wide xd

end Wide
end TapeRigidity.JD04
end
end
section
noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04
namespace Wide
variable {f : ℕ → ℕ} {L K J U V : Block} {H : Family} {p q r i j k x y t : ℕ}
variable {a b : ℕ} {X : Block} {s : Bool}

lemma side_data_tests (g : TestState f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (u : U ∈ H) (wide : ∀ q ∈ par, ¬ U ⊆ row q)
    (side : X = U ∨ X = pts \ U) :
    X ⊆ pts ∧ OnSide L X ∧ OnSide L (pts \ X) := by
  obtain ⟨a,b⟩ := faceSide_tests g su u wide
  have d := mem_powerset.mp (g.dom u)
  rcases side with rfl|rfl
  · exact ⟨d,a,b⟩
  · exact ⟨sdiff_subset,b,by rw [opposite d];exact a⟩

lemma Tagged.clear_tests (c : Tagged L H i s U) (g : TestState f L H)
    (su : Set.InjOn owner (↑L : Set ℕ)) (h : Lane L k) :
    Clear k (ban i s) (face pts U (pivot i)) := by
  obtain ⟨d,e,b⟩ := side_data_tests g su c.mem c.wide (face_eq U (pivot i))
  exact propagation h d e b c.pos c.neg 4

lemma Tagged.decomp_tests (c : Tagged L H i s U) (g : TestState f L H)
    (su : Set.InjOn owner (↑L : Set ℕ)) (h : Lane L k)
    (good : ¬ (risk missing i s).testBit k = true) :
    ∃ J T, Decomp L U J T := by
  have side := face_eq U (pivot i)
  obtain ⟨_,e,_⟩ := side_data_tests g su c.mem c.wide side
  exact makeDecomp side (errors_disjoint good) (errors_cover h e (c.clear_tests g su h) good)

lemma Tagged.controlled_tests (c : Tagged L H i s U) (g : TestState f L H)
    (su : Set.InjOn owner (↑L : Set ℕ)) (br : ∀ p ∈ touched L, label f (gap p) ≠ 0)
    (m : (par ∩ L).card ≤ 3) (h : Lane L k)
    (good : ¬ (risk missing i s).testBit k = true) : Controlled L U := by
  obtain ⟨_,_,d⟩ := c.decomp_tests g su h good
  exact d.controlled_tests g su br c.mem m

end Wide
end TapeRigidity.JD04
end
end
section
noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04
namespace Wide
variable {f : ℕ → ℕ} {L K J U V : Block} {H : Family} {p q r i j k x y t : ℕ}

lemma count_failures_tests (g : TestState f L H) (lo : 2 ≤ (par ∩ L).card) :
    5 ≤ (par ∩ L).card + (failures L H).card ∧
    (FreeWide L H → 6 ≤ (par ∩ L).card + (failures L H).card) := by
  obtain ⟨_,su,_,br,_,many⟩ := manySplit_tests g lo
  have z := card_le_card (failures_sub (H := H) (L := L))
  have k := card_sdiff_of_subset (failures_sub (H := H) (L := L))
  have a := FourHybrid.bound_tests g su br sdiff_subset (local_of_rest (L := L) (H := H))
  refine ⟨by omega,?_⟩
  rintro ⟨W,w,n,r,c⟩
  have b := FourHybrid.boundWide_tests g su br sdiff_subset (local_of_rest (L := L) (H := H)) w n r c
  omega

lemma Miss.tags_tests (a : Miss L H i) (g : TestState f L H) (su : Set.InjOn owner (↑L : Set ℕ)) :
    ∃ U V, Tagged L H i false U ∧ Tagged L H i true V ∧ U ≠ V := by
  have pi := broken_pair a.1
  have li := broken_lost a.1
  obtain ⟨kb,kp⟩ := a.keep su
  obtain ⟨U,u,V,v,W,_,c,d,_,t⟩ := (attack_minima_tests g pi li kb kp a.2.1).resolve_left a.2.2
  obtain ⟨wu,pu,nu⟩ := carrier_seed (s:=false) pi li kb kp c
  obtain ⟨wv,pv,nv⟩ := carrier_seed (s:=true) pi li kb kp d
  exact ⟨U,V,⟨u,c.1,wu,pu,nu⟩,⟨v,d.1,wv,pv,nv⟩,t.1⟩

end Wide
end TapeRigidity.JD04
end
end
section
noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04
variable {f : ℕ → ℕ} {L J K U V T W Q : Block} {H C Z : Family} {p q : ℕ}

lemma uniqueGapModulo_tests (g : TestState f L H) (m : (par ∩ L).card ≤ 4)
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
    obtain ⟨d,gd,z,no⟩ := rankModulo_tests g ha hb na nb ne small extras az bz
      (union_subset ks (wideKids_sub L)) ((card_union_le _ _).trans (by omega))
      ((toll_union _ _).trans (by omega))
    exact no ⟨ke d (gd.mono subset_union_left),gb d (gd.mono subset_union_right) z⟩
  rcases cu with su|gu <;> rcases cv with sv|gv
  · exact uniqueControlled_tests g hu hv nu nv su.controlled sv.controlled
  · exact mixed hu hv nu nv uZ vZ su gv
  · exact (mixed hv hu nv nu vZ uZ sv gu).symm
  · by_contra ne
    obtain ⟨d,gd,z,no⟩ := rankModulo_tests g hu hv nu nv ne small extras uZ vZ
      (wideKids_sub L) (by omega) (by omega)
    exact no ⟨gu d gd z,gv d gd z⟩

end TapeRigidity.JD04
end
end
section
noncomputable section
open Finset BalancedCuts
open scoped Classical
namespace TapeRigidity.JD04.FourPlan
variable {f : ℕ → ℕ} {L U V T : Block} {H : Family} {i j p q x : ℕ}

theorem core_tests (g : TestState f L H) (m : (par ∩ L).card = 4) : Core f L := by
  obtain ⟨ten,su,_,br,_,many⟩ := manySplit_tests g (by omega)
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
    mem_filter.mpr ⟨fixed_sub L h,darkFixed_tests g h⟩
  exact ⟨m,size,losses,su,br,(eq_of_subset_of_card_le sub (by omega)).symm⟩

lemma armShort_tests (g : TestState f L H) (c : Core f L) (bi : i ∈ broken L)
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
    darkFixed_tests g (mem_union_left _ (mem_image_of_mem gap cl))
  have eq : gap (owner i) ∈ V ↔ tip i ∈ V := by
    have a := labelRest_tests g u hp
    rw [sumTriple pi sub z] at a
    have b := labelBalance_tests g pi sl cl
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

lemma armCases_tests (g : TestState f L H) (c : Core f L) (bi : i ∈ broken L)
    (u : U ∈ H) (loc : Local (owner i) U) (nc : NoChild L (owner i) U) :
    ShortControl L U ∨ Matching.near i ∈ par ∩ L ∧
      ManySigned.At L H (gap (Matching.near i)) U := by
  have pi := broken_pair bi
  have sl := singleOfInj c.su (broken_lost bi)
  have cp := broken_base bi
  have bad {x} (hx : x ∈ extra L i U) := extra_bad_tests g u loc pi sl nc hx
  have inR {x} (hx : x ∈ extra L i U) := loc.1 (restSub _ _ _ (mem_sdiff.mp hx).1)
  rcases (extra L i U).eq_empty_or_nonempty with e|⟨t,ht⟩
  · exact .inl (armShort_tests g c bi u e)
  have bt := bad ht
  have single : extra L i U = {t} := by
    apply Subset.antisymm _ (singleton_subset_iff.mpr ht)
    exact fun x hx => mem_singleton.mpr (ManySigned.unique c.su pi sl cp (inR hx) (bad hx) (inR ht) bt)
  have a : ManySigned.At L H t U :=
    ⟨i,pi,sl,cp,loc,single,signedSide_tests g u pi sl cp single (ManyLocal.lit c.su c.br bt),
      ManySigned.witness_tests g c.su pi sl cp u loc nc (mem_sdiff.mp ht).1 bt⟩
  obtain ⟨p,hp,lp,rfl⟩ := uncovered c.su bt
  rw [Matching.location bi sl hp lp (inR ht)]
  exact .inr ⟨mem_inter.mpr ⟨hp,lp⟩,a⟩

lemma activeCases_tests (g : TestState f L H) (c : Core f L) (bi : i ∈ broken L)
    (u : U ∈ H) (nu : Fresh L U) (loc : Local (owner i) U) (xu : pivot i ∈ U) :
    ShortControl L U ∨ Active L H i U := by
  rcases armCases_tests g c bi u loc (pivotNoChild (broken_pair bi) xu nu loc) with s|a
  · exact .inl s
  · exact .inr ⟨u,nu,loc,xu,a⟩

open FourHybrid

lemma cleanCases_tests (g : TestState f L H) (c : Core f L)
    (u : U ∈ H) (cl : p ∈ clean L) (loc : Local p U) (nc : NoChild L p U) :
    ShortControl L U ∨ PairAt L H p U := by
  have hp := clean_sub cl
  let R := (rest L p U).erase (gap p)
  have bad {x} (hx : x ∈ R) : ¬ Covered L x := by
    obtain ⟨ne,hr⟩ := mem_erase.mp hx
    rcases remPoint_tests g u loc hp nc hr with e|⟨j,hj,lj,_⟩|b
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
    have z : label f (gap p) = 0 := darkFixed_tests g (mem_union_left _ (mem_image_of_mem gap cl))
    have k : (∑ t ∈ R, label f t) = 0 :=
      (sumErase _ _ z).trans (labelRest_tests g u hp)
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
  · exact fun y hy => splitWitness_tests g c.su u cl loc nc (mem_erase.mp (e.symm ▸ hy : y ∈ R)).2 hy
  · exact fun d gd => by rw [readR d gd,e]

lemma mateShort_tests (g : TestState f L H) (c : Core f L) (bi : i ∈ broken L)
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
    apply armShort_tests g c bj u
    apply eq_empty_of_forall_notMem
    intro x hx
    exact extra_bad_tests g u loc pj (singleOfInj c.su lj) nc hx
      (cov x (loc.1 (restSub _ _ _ (mem_sdiff.mp hx).1)))
  · have cl := mem_sdiff.mpr ⟨own (mate i),t⟩
    exact (cleanCases_tests g c u cl loc nc).resolve_right (noCleanSlot pm cm)

lemma missQ_tests (g : TestState f L H) (c : Core f L) (miss : Wide.Miss L H i)
    (qn : owner (mate i) ∉ L) : ∃ U, MateCut L H i U := by
  obtain ⟨U,u,nu,loc,s⟩ := Reg.mateCut_tests g c.su miss.1 miss.2.1 qn miss.2.2
  have pi := broken_pair miss.1
  exact ⟨U,mateShort_tests g c miss.1 miss.2.1 qn u nu loc
    (by rw [← pivot_mate pi];exact s (in_pair (mateP pi)).1)⟩

lemma rawCases_tests (g : TestState f L H) (c : Core f L) (bi : i ∈ broken L) (mi : mate i ∉ L)
    (u : U ∈ H) (nu : Fresh L U) (a : AttackLocal i U) :
    OwnCut L H i U ∨ Active L H i U ∨ BaseSplit L H i U := by
  have h : Hybrid.Hit L i U :=
    .inl (Hybrid.regular_tests g c.su c.br bi (c.children _) u nu a)
  rcases h.sites bi with s|⟨j,bj,e,loc⟩
  · exact .inl ⟨u,nu,smallShort bi s,a⟩
  have pi := broken_pair bi
  have b := armUnique.1 _ (baseP (broken_pair bj)) _ (baseP pi) e
  have eq := (armOptions pi (broken_pair bj) b).resolve_right (fun k => mi (k ▸ broken_lost bj))
  subst j
  rcases loc with lb|lp
  · have nc : NoChild L (base i) U := fun _ hj _ s => gap_miss (baseP pi) hj (s a.1)
    rcases cleanCases_tests g c u (broken_base bi) lb nc with s|k
    · exact .inl ⟨u,nu,s,a⟩
    · exact .inr (.inr ⟨u,nu,lb,a.1,k⟩)
  · rcases activeCases_tests g c bi u nu lp a.1 with s|k
    · exact .inl ⟨u,nu,s,a⟩
    · exact .inr (.inl k)

lemma zCasesLocal_tests (g : TestState f L H) (c : Core f L) (bi : i ∈ broken L)
    (u : U ∈ H) (ca : ZCandidate L i U) :
    OwnCut L H i U ∨ Active L H i U ∨ Local (owner (mate i)) U := by
  have pi := broken_pair bi
  rcases ca.sites pi with small|b|p|q
  · exact .inl ⟨u,ca.1,smallShort bi small,ca.2.1,
      .inl (small.trans (singleton_subset_iff.mpr (memberGap (baseP pi))))⟩
  · have nc : NoChild L (base i) U := fun _ hj _ s => gap_miss (baseP pi) hj (s ca.2.1)
    rcases cleanCases_tests g c u (broken_base bi) b nc with s|k
    · exact .inl ⟨u,ca.1,s,ca.2.1,.inl b.1⟩
    · obtain ⟨d,nd⟩ := ca.2.2.2.1
      have hd : Yw i d ∈ slots (base i) := by cases d <;> simp [Yw,slots]
      obtain ⟨_,j,_,_,e,_⟩ := k.split _ hd
      exact (nd (weak_at_point e).1).elim
  · rcases activeCases_tests g c bi u ca.1 p ca.2.1 with s|k
    · exact .inl ⟨u,ca.1,s,ca.2.1,.inr p.1⟩
    · exact .inr (.inl k)
  · exact .inr (.inr q)

lemma alternate_tests (g : TestState f L H) (c : Core f L) (bi : i ∈ broken L) (mi : mate i ∉ L)
    (qn : owner (mate i) ∉ L) :
    ∃ U, OwnCut L H i U ∨ Active L H i U ∨ MateCut L H i U := by
  have pi := broken_pair bi
  have ok : Eligible H L i :=
    ⟨pi,broken_lost bi,g.ret _ (par_rows (baseP pi)) (intact (broken_base bi)),
      g.ret _ (par_rows (own _)) (c.keep bi),g.ret _ (par_rows (own _)) qn⟩
  obtain ⟨U,u,ca,_⟩ := zCandidate_for_tests g c.su ok false
  refine ⟨U,?_⟩
  exact (zCasesLocal_tests g c bi u ca).imp_right (Or.imp_right
    (fun q => mateShort_tests g c bi mi qn u ca.1 q ca.2.1))

lemma twinCases_tests (g : TestState f L H) (c : Core f L) (bi : i ∈ broken L)
    (lm : mate i ∈ L) (u : U ∈ H) (ca : ZCandidate L i U) :
    OwnCut L H i U ∨ OwnCut L H (mate i) U ∨ Active L H i U ∨ Active L H (mate i) U := by
  rcases zCasesLocal_tests g c bi u ca with a|a|q
  · exact .inl a
  · exact .inr (.inr (.inl a))
  · have x : pivot (mate i) ∈ U := by rw [pivot_mate (broken_pair bi)];exact ca.2.1
    rcases activeCases_tests g c (Hybrid.mateBroken bi lm) u ca.1 q x with h|h
    · exact .inr (.inl ⟨u,ca.1,h,x,.inr q.1⟩)
    · exact .inr (.inr (.inr h))

end TapeRigidity.JD04.FourPlan
end
end
section
noncomputable section
open Finset BalancedCuts
open scoped Classical
namespace TapeRigidity.JD04.FourPlan
variable {f : ℕ → ℕ} {L U V W : Block} {H Z : Family} {p : ℕ}
  {A B : Block → Prop}

lemma shortSame_tests (g : TestState f L H) (su : Set.InjOn owner (↑L : Set ℕ)) (hp : p ∈ par)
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
  have nest := ManySigned.nested_tests g su hp u v lu lv hj rj ju kv uj vk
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

lemma Cost.meet_tests (g : TestState f L H) (a : Cost L H A) (b : Cost L H B) :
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
  have e := uniqueModulo_tests g small extras u v nu nv uz vz
    (readU.modulo subset_union_left) (readV.modulo subset_union_right)
  exact no ⟨U,u,au,e.symm ▸ bv⟩

lemma LocalCost.notShort_tests (g : TestState f L H) (a : LocalCost L H)
    (w : W ∈ H) (nw : Fresh L W) (wide : IsWide W) (s : ShortControl L W) : False := by
  have b : Cost L H (fun U => U = W) := Cost.single w nw rfl s
  obtain ⟨_,_,⟨p,hp,sub⟩,rfl⟩ := Cost.meet_tests g a b
  exact wide p hp sub

lemma LocalCost.notModulo_tests (g : TestState f L H) (c : Core f L) (a : LocalCost L H)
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
  obtain ⟨d,gd,z,no⟩ := rankModulo_tests g u w nu nw ne sz good uo wo
    (union_subset hj (wideKids_sub L)) ((card_union_le _ _).trans (by omega))
    ((toll_union _ _).trans (by omega))
  exact no ⟨readU d (gd.mono subset_union_left) (fun _ h => z _ (mem_union_left _ h)),
    s d (gd.mono subset_union_right) (fun _ h => z _ (mem_union_right _ h))⟩

lemma LocalCost.notZero_tests (g : TestState f L H) (c : Core f L) (a : LocalCost L H)
    (w : W ∈ H) (nw : Fresh L W) (wide : IsWide W) (s : GapZero L W) : False :=
  a.notModulo_tests (Z := ∅) g c (by simp) (by simp) w nw wide (notMem_empty _)
    (fun d gd _ => s d gd)

lemma LocalCost.samePair_tests {q : ℕ} (g : TestState f L H) (c : Core f L) (a : LocalCost L H)
    (u : U ∈ H) (nu : Fresh L U) (wu : IsWide U) (x : GapPair L U p q)
    (v : V ∈ H) (nv : Fresh L V) (wv : IsWide V) (y : GapPair L V p q) : U = V := by
  by_contra ne
  apply a.notModulo_tests (Z := {V}) g c (by simp) _ u nu wu (by simpa)
    (x.modulo y (mem_singleton_self _))
  intro W h
  obtain rfl := mem_singleton.mp h
  exact ⟨v,nv,wv⟩

end TapeRigidity.JD04.FourPlan
end
end
section
noncomputable section
open Finset BalancedCuts
open scoped Classical
namespace TapeRigidity.JD04.FourPlan
variable {f : ℕ → ℕ} {L U V : Block} {H : Family} {i j p : ℕ} {a b : Alt}

lemma Valid.freeUnique_tests (g : TestState f L H) (c : Core f L)
    (v : Valid L H a) (w : Valid L H b) (fa : a.free = true) (fb : b.free = true) :
    a.i = b.i := by
  obtain ⟨_,_,⟨⟨i,hi,ca⟩,_⟩,⟨⟨j,hj,cb⟩,_⟩⟩ := Cost.meet_tests g (v.used fa) (w.used fb)
  have bi := v.sub hi
  have bj := w.sub hj
  have eq := RawHybrid.common c.su bi bj ca cb
  have e := armUnique.1 _ (baseP (broken_pair bi)) _ (baseP (broken_pair bj)) eq
  exact root_unique v.root w.root ((v.baseEq hi).symm.trans (e.trans (w.baseEq hj)))

lemma Valid.hostAgree_tests (g : TestState f L H) (v : Valid L H a) (w : Valid L H b)
    (h : a.free = false) (r : a.hosts ≠ par) : owner (mate a.i) ∈ b.hosts := by
  obtain ⟨p,U,u,nu,ctrl,l⟩ := v.other h r
  by_cases e : b.hosts = par
  · rw [e]
    exact own _
  have one : Cost L H (fun V => V = U) := Cost.single u nu rfl ctrl
  obtain ⟨_,_,rfl,q,hq,s⟩ := Cost.meet_tests g one (w.cost (.inr e))
  exact (l.2 q (w.hosts hq) s) ▸ hq

lemma Active.labels_tests (g : TestState f L H) (c : Core f L) (bi : i ∈ broken L)
    (a : Active L H i U) :
    label f (gap (owner i)) = label f (gap (Matching.near i)) := by
  have pi := broken_pair bi
  have li := broken_lost bi
  have cl := broken_base bi
  have z : label f (pivot i) = 0 := darkFixed_tests g (mem_union_left _ (mem_image_of_mem gap cl))
  have eq := labelRest_tests g a.1 (own i)
  obtain ⟨e,s⟩ := a.trace c bi
  rw [extraSum pi li z,e,sum_singleton] at eq
  have same := equalLabel (labelBalance_tests g pi (singleOfInj c.su li) cl)
  symm
  by_cases b : tip i ∈ U
  · have n : gap (owner i) ∉ U := fun m => s.mp m b
    rw [same]
    exact equalLabel (by simpa only [restrictTo,ite_eq_right n,ite_eq_left b,zero_add] using eq)
  · exact equalLabel (by simpa only [restrictTo,ite_eq_left (s.mpr b),ite_eq_right b,add_zero] using eq)

open FourHybrid

lemma BaseSplit.restEq_tests (g : TestState f L H) (c : Core f L) (bi : i ∈ broken L)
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
      rcases remPoint_tests g u loc hp nc hr with e|⟨j,hj,lj,_⟩|b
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

lemma BaseSplit.labels_tests (g : TestState f L H) (c : Core f L) (bi : i ∈ broken L)
    (a : BaseSplit L H i U) :
    label f (pivot (base i+28)) = label f (pivot (base i+56)) := by
  have z : label f (pivot i) = 0 :=
    darkFixed_tests g (mem_union_left _ (mem_image_of_mem gap (broken_base bi)))
  have h := (sumErase (rest L (base i) U) _ z).trans (labelRest_tests g a.1 (baseP (broken_pair bi)))
  rw [a.restEq_tests g c bi,slots] at h
  by_cases e : pivot (base i+28) = pivot (base i+56)
  · exact congrArg (label f) e
  rw [sum_pair e] at h
  exact equalLabel h

end TapeRigidity.JD04.FourPlan
end
end
section
noncomputable section
open Finset BalancedCuts
open scoped Classical
namespace TapeRigidity.JD04.FourPlan
variable {f : ℕ → ℕ} {L U V : Block} {H : Family} {i j p q : ℕ} {a : Alt}

lemma duplicateCost_tests (g : TestState f L H) (c : Core f L) (hj : j ∈ a.arms)
    (hp : owner j ∈ a.hosts) (x : Active L H j U) (y : Active L H j V) (ne : U ≠ V) :
    Cost L H (Used L a) := by
  have sx := x.2.2.2.2
  have sy := y.2.2.2.2
  exact Cost.twins x.1 y.1 x.2.1 y.2.1 (activeUsed hj hp x) (activeUsed hj hp y) ne
    (shortSame_tests g c.su (mem_inter.mp sx.1).1 x.1 y.1 sx.2 sy.2)

lemma validFailed_tests (g : TestState f L H) (c : Core f L) (r : i ∈ roots L)
    (m : Wide.Miss L H i) : Valid L H (carried (par ∩ L) i) := by
  refine build c r (by simp [carried,m.2.1]) (.inr (.inr (.inl rfl))) (fun _ => m)
    (.inl (by simp [carried])) (by simp [carried]) ?_
  intro _ n
  have nq : owner (mate i) ∉ L := by
    intro a
    exact n (ite_eq_left (mem_inter.mpr ⟨own _,a⟩))
  exact ⟨by simp [carried,mateHosts,nq],missQ_tests g c m nq⟩

lemma chooseSingle_tests (g : TestState f L H) (c : Core f L) (r : i ∈ roots L)
    (mi : mate i ∉ L) : ∃ a : Alt, a.i = i ∧ Valid L H a := by
  have bi := (mem_filter.mp r).1
  by_cases localExists : ∃ U ∈ H, Fresh L U ∧ AttackLocal i U
  · obtain ⟨U,u,nu,h⟩ := localExists
    rcases rawCases_tests g c bi mi u nu h with a|a|b
    · exact ⟨_,rfl,validSingle c r mi a⟩
    · exact ⟨_,rfl,validWeak c r mi a⟩
    · by_cases q : owner (mate i) ∈ L
      · exact ⟨_,rfl,validBase c r mi b (fun n => (n q).elim)⟩
      obtain ⟨V,a|a|a⟩ := alternate_tests g c bi mi q
      · exact ⟨_,rfl,validSingle c r mi a⟩
      · exact ⟨_,rfl,validWeak c r mi a⟩
      · exact ⟨_,rfl,validBase c r mi b (fun _ => ⟨V,a⟩)⟩
  · exact ⟨_,rfl,validFailed_tests g c r ⟨bi,mi,localExists⟩⟩

lemma chooseDouble_tests (g : TestState f L H) (c : Core f L) (r : i ∈ roots L)
    (mi : mate i ∈ L) : ∃ a : Alt, a.i = i ∧ Valid L H a := by
  have bi := (mem_filter.mp r).1
  have ok := Hybrid.doubleEligible_tests g c.su bi mi
  obtain ⟨U,u,cu,_⟩ := zCandidate_for_tests g c.su ok false
  obtain ⟨V,v,ne,cv⟩ := zPair_forces_two_tests g c.su ok mi u
  have pick {X} (hx : X ∈ H) (cx : ZCandidate L i X) :
      (OwnCut L H i X ∨ OwnCut L H (mate i) X) ∨
        Active L H i X ∨ Active L H (mate i) X := by
    rcases twinCases_tests g c bi mi hx cx with t|t|t
    · exact .inl (.inl t)
    · exact .inl (.inr t)
    · exact .inr t
  rcases pick u cu with a|a <;> rcases pick v cv with b|b
  · exact (ne (uniqueControlled_tests g v u cv.1 cu.1 (ownShort b) (ownShort a))).elim
  · exact selectPaid c r mi a b
  · exact selectPaid c r mi b a
  · rcases a with a|a <;> rcases b with b|b
    · refine ⟨twinFree i i,rfl,validPaid c r mi (.inl rfl) a ?_⟩
      exact duplicateCost_tests g c (Alt.first _) (by simp [twinFree]) b a ne
    · exact ⟨_,rfl,validTwins c r mi a b⟩
    · exact ⟨_,rfl,validTwins c r mi b a⟩
    · refine ⟨twinFree i (mate i),rfl,validPaid c r mi (.inr rfl) a ?_⟩
      exact duplicateCost_tests g c (by simp [twinFree,Alt.arms]) (by simp [twinFree]) b a ne

theorem chooseAlt_tests (g : TestState f L H) (c : Core f L) (r : i ∈ roots L) :
    ∃ a : Alt, a.i = i ∧ Valid L H a := by
  by_cases mi : mate i ∈ L
  · exact chooseDouble_tests g c r mi
  · exact chooseSingle_tests g c r mi

end TapeRigidity.JD04.FourPlan
end
end
section
noncomputable section
open Finset BalancedCuts
open scoped Classical
namespace TapeRigidity.JD04.FourPlan
variable {f : ℕ → ℕ} {L U V : Block} {H : Family} {i j p q : ℕ}
  {a b : Alt} {S : Finset Alt}

lemma Valid.weakDisjoint_tests (g : TestState f L H) (c : Core f L)
    (v : Valid L H a) (w : Valid L H b) (ne : a.i ≠ b.i) :
    Disjoint a.weak b.weak := by
  apply disjoint_left.mpr
  intro p hp hq
  obtain ⟨q,qm,U,u,x⟩ := v.address hp
  obtain ⟨r,rm,V,z,y⟩ := w.address hq
  have e := FourHybrid.hostEq_tests g u z x y
  exact disjoint_left.mp (v.disjoint c w ne) qm (e.symm ▸ rm)

lemma commonHost_tests (g : TestState f L H) (all : ∀ a ∈ S, Valid L H a)
    (unique : ∀ a ∈ S, ∀ b ∈ S, a.free = true → b.free = true → a = b) :
    ∃ p ∈ par, ∀ a ∈ S, p ∈ a.hosts := by
  by_cases h : ∃ a ∈ S, a.free = false ∧ a.hosts ≠ par
  · obtain ⟨a,ha,n,w⟩ := h
    exact ⟨_,own _,fun b hb => (all _ ha).hostAgree_tests g (all _ hb) n w⟩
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

lemma assemble_tests (g : TestState f L H) (c : Core f L) (all : ∀ a ∈ S, Valid L H a)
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
    fun _ ha _ hb fa fb => inj ha hb ((all _ ha).freeUnique_tests g c (all _ hb) fa fb)
  refine ⟨all,cover,?_,sep,fun _ ha _ hb d =>
    (all _ ha).weakDisjoint_tests g c (all _ hb) (ne ha hb d),?_,commonHost_tests g all unique⟩
  · rw [← card_biUnion ds,cover,c.size]
  · apply card_le_one.mpr
    intro a ha b hb
    exact unique _ (mem_filter.mp ha).1 _ (mem_filter.mp hb).1
      (mem_filter.mp ha).2 (mem_filter.mp hb).2

theorem plan_tests (g : TestState f L H) (m : (par ∩ L).card = 4) :
    ∃ S : Finset Alt, Plan L H S := by
  have c := core_tests g m
  have choose : ∀ i ∈ roots L, ∃ a : Alt, a.i = i ∧ Valid L H a :=
    fun _ h => chooseAlt_tests g c h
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
  refine ⟨S,assemble_tests g c all inj ?_⟩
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

end TapeRigidity.JD04.FourPlan
end
end
section
noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04
variable {f : ℕ → ℕ} {L J T U A B X : Block} {H : Family} {p q : ℕ}

lemma Decomp.noGap_tests (h : Decomp L U J T) (g : TestState f L H)
    (su : Set.InjOn owner (↑L : Set ℕ)) (br : ∀ i ∈ touched L, label f (gap i) ≠ 0)
    (u : U ∈ H) (m : T.card ≤ 1) : T = ∅ := by
  have := not_one_gap br h.gaps (h.silent_tests g su u)
  exact card_eq_zero.mp (by omega)

lemma Decomp.fewGaps_tests (h : Decomp L U J T) (g : TestState f L H)
    (su : Set.InjOn owner (↑L : Set ℕ)) (br : ∀ i ∈ touched L, label f (gap i) ≠ 0)
    (u : U ∈ H) (sub : T ⊆ B) (m : B.card ≤ 2) : T = ∅ ∨ T = B := by
  by_cases a : T.card ≤ 1
  · exact .inl (h.noGap_tests g su br u a)
  · exact .inr (eq_of_subset_of_card_le sub (by omega))

namespace Wide

lemma controlledWithin_tests (g : TestState f L H)
    (su : Set.InjOn owner (↑L : Set ℕ)) (br : ∀ i ∈ touched L, label f (gap i) ≠ 0)
    (u : U ∈ H) (h : X = U ∨ X = pts \ U)
    (dis : Set.PairwiseDisjoint (↑A : Set ℕ) row) (sub : B ⊆ par ∩ L)
    (cover : ∀ x ∈ X, (∃ p ∈ B, x = gap p) ∨
      ∃ i ∈ A, i ∈ carrierRows L ∧ x ∈ row i ∧ row i ⊆ X)
    (gaps : B.card ≤ 1) (childs : (A ∩ kids).card ≤ 14) : Controlled L U := by
  obtain ⟨J,T,a,b,c,_⟩ := makeDecompCore h dis sub cover
  exact a.emptyControlled su (mem_powerset.mp (g.dom u))
    (a.noGap_tests g su br u ((card_le_card b).trans gaps))
    ((card_le_card (inter_subset_inter c (Subset.refl _))).trans childs)

lemma pairWithin_tests (g : TestState f L H)
    (su : Set.InjOn owner (↑L : Set ℕ)) (br : ∀ i ∈ touched L, label f (gap i) ≠ 0)
    (u : U ∈ H) (h : X = U ∨ X = pts \ U)
    (dis : Set.PairwiseDisjoint (↑A : Set ℕ) row) (sub : B ⊆ par ∩ L)
    (cover : ∀ x ∈ X, (∃ p ∈ B, x = gap p) ∨
      ∃ i ∈ A, i ∈ carrierRows L ∧ x ∈ row i ∧ row i ⊆ X)
    (gaps : B.card ≤ 2) (ne : p ≠ q)
    (e : B = {p,q} ∨ ((par ∩ L) \ B) = {p,q}) : Tracked L p {q} U := by
  obtain ⟨J,T,a,b⟩ := makeDecompWithin h dis sub cover
  have us := mem_powerset.mp (g.dom u)
  rcases a.fewGaps_tests g su br u b gaps with z|rfl
  · exact .inr (.inl (a.gapZero su us (.inl z)))
  · exact .inr (.inr ⟨q,mem_singleton_self _,a.gapPair su us ne e⟩)

end Wide
end TapeRigidity.JD04
end
end
section
noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04
namespace Wide
open FourPlan
variable {f : ℕ → ℕ} {L K J U V : Block} {H : Family} {p q r i j k x y t : ℕ}
variable {s : Bool} {M : ℕ → ℕ → ℕ}

lemma Tagged.zero_tests (u : Tagged L H i s U) (g : TestState f L H) (c : Core f L)
    (m : Miss L H i) (l : Lane L k) (n : ¬ (hazard i s).testBit k = true) :
    GapZero L U := by
  have side := face_eq U (pivot i)
  have pi := broken_pair m.1
  have good : ¬ (risk missing i s).testBit k = true := by
    rw [hazard,Nat.testBit_or,Bool.or_eq_true] at n
    exact fun h => n (.inl h)
  have clear_tests := u.clear_tests g c.su l
  obtain ⟨_,onX,_⟩ := side_data_tests g c.su u.mem u.wide side
  have dj : Set.PairwiseDisjoint (↑(possible k (ban i s)) : Set ℕ) row :=
    errors_disjoint good
  suffices cover : ∀ x ∈ face pts U (pivot i), (∃ p ∈ restGaps L k i s, x = gap p) ∨
      ∃ j ∈ possible k (ban i s), j ∈ carrierRows L ∧ x ∈ row j ∧ row j ⊆ face pts U (pivot i) by
    obtain ⟨J,T,d,b⟩ := makeDecompWithin side dj (filter_subset _ _) cover
    have h := d.noGap_tests g c.su c.br u.mem ((card_le_card b).trans (restSmall k i s n))
    exact d.gapZero c.su (mem_powerset.mp (g.dom u.mem)) (.inl h)
  intro x hx
  rcases errors_cover l onX clear_tests good x hx with ⟨p,hp,rfl⟩|a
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
      exact clear_tests _ (a (row_targets (par_rows w) ▸ List.mem_toFinset.mpr hy)) ey
    · refine .inl ⟨p,mem_filter.mpr ⟨hp,?_⟩,rfl⟩
      rw [leftAt,Nat.testBit_and,Bool.and_eq_true,l.code _ (mem_inter.mp hp).1,
        l.neg,Nat.testBit_or,Bool.or_eq_true,l.positive]
      exact ⟨hp,fun z => z.elim (clear_tests _ hx) e⟩
  · exact .inr a

lemma Miss.hazards_tests (m : Miss L H i) (g : TestState f L H) (c : Core f L)
    (l : Lane L k) (v : Verified M i) :
    (M i 34).testBit k = true ∧ (LocalCost L H → (M i 35).testBit k = true) := by
  obtain ⟨U,V,u,w,d⟩ := m.tags_tests g c.su
  have a : M i 34 = anyHazard i := v 34 (by decide)
  have b : M i 35 = bothHazard i := v 35 (by decide)
  rw [a,b,anyHazard,bothHazard,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Bool.and_eq_true]
  constructor
  · by_contra h
    have hu := u.zero_tests g c m l (fun z => h (.inl z))
    have hv := w.zero_tests g c m l (fun z => h (.inr z))
    exact d (uniqueGapModulo_tests (Z:=∅) g c.m.le (by simp) (by simp) u.mem w.mem u.fresh w.fresh
      (notMem_empty _) (notMem_empty _) (.inr (fun d gd _ => hu d gd))
      (.inr (fun d gd _ => hv d gd)))
  intro h
  constructor
  · by_contra z
    exact h.notZero_tests g c u.mem u.fresh u.wide (u.zero_tests g c m l z)
  · by_contra z
    exact h.notZero_tests g c w.mem w.fresh w.wide (w.zero_tests g c m l z)

end Wide
end TapeRigidity.JD04
end
end
