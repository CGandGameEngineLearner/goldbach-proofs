import Conjectures.TriangleLogSaving.Og04.Sparse
import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Complete
import Conjectures.TriangleLogSaving.Og04.LocalReadings
import Conjectures.TriangleLogSaving.Og04.RowControl

/- Specialization of JD04, Propagation (wcwishson). Only the recovery-dependent
   arguments change. The original finite certificates are imported unchanged. -/

section
noncomputable section
open Finset BalancedCuts
open scoped Classical
namespace TapeRigidity.JD04.Hybrid
variable {f : ℕ → ℕ} {L U V T : Block} {H : Family} {i j p q x : ℕ}

lemma regular_tests (g : TestState f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (br : ∀ p ∈ touched L, label f (gap p) ≠ 0)
    (bi : i ∈ broken L) (reg : ∀ j ∈ below (owner (mate i)), j ∈ L → j ∈ broken L)
    (u : U ∈ H) (nu : Fresh L U) (a : AttackLocal i U) : LocalAt L i U := by
  have pi := broken_pair bi
  have li := broken_lost bi
  have cp := broken_base bi
  refine ⟨nu,a,?_⟩
  intro ub uc
  have force {y : ℕ} (hy : y ∈ U) (ne : y ≠ pivot i) :
      ∃ j ∈ broken L, owner j = owner (mate i) ∧ y = tip j := by
    have cov : Covered L y := by
      by_contra b
      obtain ⟨p,hp,_,e⟩ := uncovered su b
      exact sharedNotGap pi ub uc hy ne hp e
    obtain ⟨j,hj,lj,yj⟩ := sharedLost_tests g pi (fun _ h l => su l li (unchild h).2)
      u a.1 ub uc hy ne cov
    have bj := reg _ hj lj
    have pj := broken_pair bj
    rw [pair_row pj,mem_insert,mem_singleton] at yj
    exact ⟨j,bj,(unchild hj).2,yj.resolve_left (sharedNotGap pi ub uc hy ne (baseP pj))⟩
  intro y hy
  rw [mem_singleton]
  by_contra ne
  obtain ⟨j,bj,e,yj⟩ := force hy ne
  have eq : U = {pivot i,y} := by
    refine Subset.antisymm ?_ (insert_subset a.1 (singleton_subset_iff.mpr hy))
    intro z hz
    rw [mem_insert,mem_singleton]
    apply or_iff_not_imp_left.mpr
    intro nz
    obtain ⟨k,bk,h,zk⟩ := force hz nz
    rw [zk,su (broken_lost bk) (broken_lost bj) (h.trans e.symm),yj]
  have zx : label f (pivot i) = 0 := darkFixed_tests g (mem_union_left _ (mem_image_of_mem gap cp))
  have z := g.laws _ u
  rw [eq,sum_pair (Ne.symm ne),zx,zero_add,yj] at z
  have bal := labelBalance_tests g (broken_pair bj) (singleOfInj su (broken_lost bj)) (broken_base bj)
  apply br (owner j) (mem_image_of_mem owner (broken_lost bj))
  simpa only [z,add_zero] using bal

lemma doubleEligible_tests (g : TestState f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (bi : i ∈ broken L) (lm : mate i ∈ L) : Eligible H L i := by
  have pi := broken_pair bi
  have li := broken_lost bi
  exact ⟨pi,li,g.ret _ (par_rows (baseP pi)) (intact (broken_base bi)),
    g.ret _ (par_rows (own _)) (parentIntact pi (singleOfInj su li)),
    g.ret _ (par_rows (own _)) (parentIntact (mateP pi) (singleOfInj su lm))⟩

end TapeRigidity.JD04.Hybrid
end
end
section
noncomputable section
open Finset BalancedCuts
open scoped Classical
namespace TapeRigidity.JD04.RawHybrid
variable {f : ℕ → ℕ} {L U V T : Block} {H : Family} {i j p x y : ℕ}

lemma double_tests (g : TestState f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (bi : i ∈ broken L) (u : U ∈ H) (a : Hit L i U)
    (ub : U ⊆ row (owner i)) (uc : U ⊆ row (owner (mate i)))
    (large : ¬ U ⊆ {pivot i}) :
    ∃ y ∈ blank (label f), pivot i ≠ y ∧ U = {pivot i,y} := by
  have pi := broken_pair bi
  have li := broken_lost bi
  have force {t : ℕ} (ht : t ∈ U) (ne : t ≠ pivot i) :
      ∃ j ∈ below (owner (mate i)), j ∈ L ∧ t ∈ row j := by
    have cov : Covered L t := by
      by_contra b
      obtain ⟨p,hp,_,e⟩ := uncovered su b
      exact sharedNotGap pi ub uc ht ne hp e
    exact sharedLost_tests g pi (fun _ h l => su l li (unchild h).2) u a.piv ub uc ht ne cov
  obtain ⟨y,hy,ny⟩ := not_subset.mp large
  rw [mem_singleton] at ny
  obtain ⟨j,hj,lj,yj⟩ := force hy ny
  have eq : U = {pivot i,y} := by
    refine Subset.antisymm ?_ (insert_subset a.piv (singleton_subset_iff.mpr hy))
    intro z hz
    rw [mem_insert,mem_singleton]
    apply or_iff_not_imp_left.mpr
    intro nz
    obtain ⟨k,hk,lk,zk⟩ := force hz nz
    have e := su lk lj ((unchild hk).2.trans (unchild hj).2.symm)
    subst k
    exact transversal (unchild hj).1 (own i)
      (fun e => own_ne pi ((unchild hj).2.symm.trans e).symm) zk (ub hz) yj (ub hy)
  have zx : label f (pivot i) = 0 :=
    darkFixed_tests g (mem_union_left _ (mem_image_of_mem gap (broken_base bi)))
  have z := g.laws _ u
  rw [eq,sum_pair (Ne.symm ny),zx,zero_add] at z
  exact ⟨y,mem_filter.mpr ⟨mem_powerset.mp (g.dom u) hy,z⟩,Ne.symm ny,eq⟩

lemma tagBound_tests (g : TestState f L H) :
    (tags f L).card ≤ (par ∩ L).card + ((broken L).card - 6) := by
  have sub : fixed L ⊆ blank (label f) := fun _ h =>
    mem_filter.mpr ⟨fixed_sub L h,darkFixed_tests g h⟩
  have c := fixed_count L
  have b := smallBlank g.image g.inj
  have t : (touched L).card ≤ L.card := card_image_le
  have ten := g.ten
  have s := card_sdiff_add_card_eq_card sub
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le (by omega))

lemma assign_tests (g : TestState f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (sub : T ⊆ broken L) (singles : ∀ i ∈ T, mate i ∉ L → ∃ U ∈ H, Fresh L U ∧ AttackLocal i U) :
    ∃ D : ℕ → Block, (∀ i ∈ T, D i ∈ H ∧ Hit L i (D i)) ∧ Set.InjOn D (↑T : Set ℕ) := by
  let S := T.filter fun i => mate i ∈ L
  have ok : ∀ i ∈ S, Eligible H L i := fun i hi =>
    Hybrid.doubleEligible_tests g su (sub (mem_filter.mp hi).1) (mem_filter.mp hi).2
  obtain ⟨C,hC,sep⟩ := ManySigned.assign_tests g su ok
  have pick : ∀ i ∈ T, ∃ U ∈ H, Hit L i U ∧ (i ∈ S → U = C i) := by
    intro i hi
    by_cases lm : mate i ∈ L
    · have hs : i ∈ S := mem_filter.mpr ⟨hi,lm⟩
      exact ⟨C i,(hC _ hs).1,.inr ⟨lm,(hC _ hs).2⟩,fun _ => rfl⟩
    · obtain ⟨U,u,a⟩ := singles _ hi lm
      exact ⟨U,u,.inl a,fun hs => (lm (mem_filter.mp hs).2).elim⟩
  choose! D hD aD eD using pick
  refine ⟨D,fun i hi => ⟨hD _ hi,aD _ hi⟩,?_⟩
  intro i hi j hj eq
  have bi := sub hi
  have bj := sub hj
  have pi := broken_pair bi
  have pj := broken_pair bj
  have piv := common su bi bj (aD i hi) (eq.symm ▸ aD j hj)
  have e := armUnique.1 _ (baseP pj) _ (baseP pi) piv.symm
  rcases armOptions pi pj e with h|h
  · exact h.symm
  have mi : mate i ∈ L := h ▸ broken_lost bj
  have mj : mate j ∈ L := by rw [h,mate2 pi];exact broken_lost bi
  have si : i ∈ S := mem_filter.mpr ⟨hi,mi⟩
  have sj : j ∈ S := mem_filter.mpr ⟨hj,mj⟩
  rw [eD _ hi si,eD _ hj sj] at eq
  exact sep i si j sj eq piv

end TapeRigidity.JD04.RawHybrid
end
end
section
open Finset BalancedCuts
namespace TapeRigidity.JD04
variable {D A B U V : Block} {H : Family} {x z t : ℕ}
variable {f : ℕ → ℕ} {L C : Block} {i y : ℕ}

lemma min_carrier_tests (g : TestState f L H) (fork : Fork pts H A B C x)
    (pair : C = {x,z}) (za : z ∉ A) (zb : z ∉ B)
    (none : ∀ T ∈ H, Fresh L T → x ∈ T → T ⊆ A ∨ T ⊆ B → False)
    (u : U ∈ H) (nu : Fresh L U) (yb : y ∈ B) (seed : Carries x A y z U) :
    ∃ V ∈ H, FullCarrier L A B x z V ∧ y ∉ face pts V x := by
  classical
  let F (T : Block) := face pts T x
  let K := H.filter fun T => Fresh L T ∧ A ⊆ F T ∧ z ∉ F T ∧ ¬ B ⊆ F T
  have inK : U ∈ K :=
    mem_filter.mpr ⟨u,nu,seed.1,seed.2.2,fun e => seed.2.1 (e yb)⟩
  obtain ⟨V,vK,minimum⟩ := exists_min_image K (fun T => (F T).card) ⟨U,inK⟩
  obtain ⟨v,nv,av,zv,bv⟩ := mem_filter.mp vK
  have ah := fork.rows.1
  have bh := fork.rows.2.1
  have ch := fork.rows.2.2
  have cp : ({x,z} : Block) ∈ H := pair ▸ ch
  have xb := fork.top.2.1
  have xa := fork.top.1
  have fb : F B = B := by simp [F,face,xb]
  have sub {S} (hs : S ∈ H) := mem_powerset.mp (g.dom hs)
  obtain ⟨a,aa,ab,_⟩ := fork.left
  have ext {S} (ns : ¬ B ⊆ F S) : ∃ w ∈ pts, w ≠ z ∧ w ∉ F S := by
    obtain ⟨w,wb,ws⟩ := not_subset.mp ns
    exact ⟨w,sub bh wb,fun e => zb (e ▸ wb),ws⟩
  have below {T} (tK : T ∈ K) : F V ⊆ F T := by
    obtain ⟨t,_,at',zt,bt⟩ := mem_filter.mp tK
    have e : F V ⊆ F T ∨ F T ⊆ F V := by
      apply face_chain g.dom g.free bh v t cp
      · change z ∉ F B
        rwa [fb]
      · exact zv
      · exact zt
      · exact ⟨a,sub ah aa,fun eq => za (eq ▸ aa),show a ∉ F B by rwa [fb]⟩
      · exact ext bv
      · exact ext bt
      · change ¬ F B ⊆ F V
        rwa [fb]
      · change ¬ F V ⊆ F B
        rw [fb]
        exact fun h => ab (h (av aa))
      · change ¬ F B ⊆ F T
        rwa [fb]
      · change ¬ F T ⊆ F B
        rw [fb]
        exact fun h => ab (h (at' aa))
    exact e.elim id fun h => (eq_of_subset_of_card_le h (minimum _ tK)).symm.subset
  refine ⟨V,v,⟨nv,av,zv,?_⟩,fun h => seed.2.1 (below inK h)⟩
  intro t ht
  obtain ⟨tb,ta,test⟩ := ht
  have zd : z ∈ pts := sub cp (by simp)
  have xt : x ≠ t := fun e => ta (e ▸ xa)
  have xz : x ≠ z := fun e => za (e ▸ xa)
  have tz : t ≠ z := fun e => zb (e ▸ tb)
  obtain ⟨S,sh,sep⟩ := g.recov.separate ah (sub ah xa) (sub bh tb) zd xt xz tz
  obtain ⟨ne,s⟩ := mem_erase.mp sh
  have sn : Fresh L S := by
    intro k hk lk eq
    subst S
    exact ne (test _ hk lk sep)
  have tc : t ∉ C := by simp [pair,xt.symm,tz]
  have zc : z ∈ C := by simp [pair]
  rcases fork_turn_tests g fork s sep tb ta tc zc za zb with ⟨xs,sa|sb|sc⟩|carry
  · exact (none _ s sn xs (.inl sa)).elim
  · exact (none _ s sn xs (.inr sb)).elim
  · have zs : z ∉ S := by
      rcases sep with h|h
      · exact h.2.2
      · exact (h.1 xs).elim
    apply (none _ s sn xs (.inl ?_)).elim
    intro r rs
    have d := sc rs
    rw [pair,mem_insert,mem_singleton] at d
    rw [d.resolve_right (fun e => zs (e ▸ rs))]
    exact xa
  · have sk : S ∈ K :=
      mem_filter.mpr ⟨s,sn,carry.1,carry.2.2,fun h => carry.2.1 (h tb)⟩
    exact fun h => carry.2.1 (below sk h)

/-- The two parent carriers may be chosen simultaneously minimal.
    The third carrier still contains the whole surviving arm. -/
theorem attack_minima_tests (g : TestState f L H) (pi : i ∈ pairs) (li : i ∈ L)
    (kb : base i ∉ L) (kp : owner i ∉ L) (km : mate i ∉ L) :
    (∃ U ∈ H, Fresh L U ∧ AttackLocal i U) ∨
      ∃ U ∈ H, ∃ V ∈ H, ∃ W ∈ H,
        FullCarrier L (row (base i)) (row (owner i)) (pivot i) (tip (mate i)) U ∧
        FullCarrier L (row (owner i)) (row (base i)) (pivot i) (tip (mate i)) V ∧
        Fresh L W ∧ AttackTriple i (attackA i) (attackB i) U V W := by
  by_cases loc : ∃ U ∈ H, Fresh L U ∧ AttackLocal i U
  · exact .inl loc
  right
  obtain ⟨U,u,V,v,W,w,nu,nv,nw,_,_,_,ru,rv,rw'⟩ :=
    (attack_three_tests g pi li kb kp km).resolve_left loc
  obtain ⟨_,ab,ap,am,bp,bb,bm,cm,cb,cp,_⟩ := attackTestAll _ pi
  have ib := par_rows (baseP pi)
  have ip := par_rows (own i)
  have im := kids_rows (pair_kid (mateP pi))
  have xb : pivot i ∈ row (base i) := memberGap (baseP pi)
  have xp := in_owner pi
  have e := pair_row (mateP pi)
  rw [pivot_mate pi] at e
  have xm : pivot i ∈ row (mate i) := by simp [e]
  have sz := (sizes.1 _ (baseP pi)).2
  have sp := (sizes.1 _ (own i)).2
  have sm := (sizes.2.1 _ (pair_kid (mateP pi))).2
  have h : Fork pts H (row (base i)) (row (owner i)) (row (mate i)) (pivot i) :=
    ⟨⟨g.ret _ ib kb,g.ret _ ip kp,g.ret _ im km⟩,⟨xb,xp,xm⟩,
      ⟨_,ab,ap,am⟩,⟨_,bp,bb,bm⟩,⟨_,cm,cb,cp⟩,by omega⟩
  have h' : Fork pts H (row (owner i)) (row (base i)) (row (mate i)) (pivot i) :=
    ⟨⟨g.ret _ ip kp,g.ret _ ib kb,g.ret _ im km⟩,⟨xp,xb,xm⟩,
      ⟨_,bp,bb,bm⟩,⟨_,ab,ap,am⟩,⟨_,cm,cp,cb⟩,by omega⟩
  obtain ⟨M,m,cm',om⟩ := min_carrier_tests g h e cb cp
    (fun T t nt x s => loc ⟨T,t,nt,x,s⟩) u nu bp ru
  obtain ⟨N,n,cn',on'⟩ := min_carrier_tests g h' e cp cb
    (fun T t nt x s => loc ⟨T,t,nt,x,s.symm⟩) v nv ab ⟨rv.1,rv.2.2,rv.2.1⟩
  refine ⟨M,m,N,n,W,w,cm',cn',nw,?_,?_,?_,
    ⟨cm'.2.1,om,cm'.2.2.1⟩,⟨cn'.2.1,cn'.2.2.1,on'⟩,rw'⟩
  · intro eq
    exact on' (eq ▸ cm'.2.1 ab)
  · intro eq
    exact rw'.2.1 (eq ▸ cm'.2.1 ab)
  · intro eq
    exact rw'.2.2 (eq ▸ cn'.2.1 bp)

end TapeRigidity.JD04
end
section
noncomputable section
open Finset BalancedCuts
open scoped Classical
namespace TapeRigidity.JD04.FourHybrid
variable {f : ℕ → ℕ} {L U V T : Block} {H : Family} {i j p q x y : ℕ}

lemma hostEq_tests (g : TestState f L H) (u : U ∈ H) (v : V ∈ H)
    (a : SplitAt H p y U) (b : SplitAt H q y V) : p = q := by
  obtain ⟨lu,i,hi,ri,iu,ui⟩ := a
  obtain ⟨lv,j,hj,rj,jv,vj⟩ := b
  obtain ⟨yu,yi⟩ := weak_at_point iu
  obtain ⟨yv,yj⟩ := weak_at_point jv
  exact weak_owner_eq g.dom g.free u v lu lv hi hj ri rj yi yj yu yv ui vj
    (weak_split_at hi iu) (weak_split_at hj jv)

lemma exclusion_tests (g : TestState f L H) (u : U ∈ H) (v : V ∈ H)
    (a : PairAt L H p U) (h : y ∈ slots p) (b : ManySigned.At L H y V) : False := by
  obtain ⟨i,_,sl,_,lv,_,_,e⟩ := b
  have eq := hostEq_tests g v u (p := owner i) ⟨lv,e⟩ (a.split _ h)
  exact untouched a.host eq sl.1

lemma pairSame_tests (g : TestState f L H) (u : U ∈ H) (v : V ∈ H)
    (a : PairAt L H p U) (hy : y ∈ slots p) (b : PairAt L H q V) (ky : y ∈ slots q) :
    SameReading L U V := by
  have eq := hostEq_tests g u v (a.split _ hy) (b.split _ ky)
  subst q
  have hp := clean_sub a.host
  exact ⟨below p,filter_subset _ _,(sizes.2.2 _ hp).trans (by decide),
    (toll_below hp).trans (by decide),fun d gd => (a.readPair d gd).trans (b.readPair d gd).symm⟩

lemma brightSame_tests (g : TestState f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (hy : y ∈ (par ∩ L).image gap) (u : U ∈ H) (v : V ∈ H)
    (a : BrightAt L H y U) (b : BrightAt L H y V) : SameReading L U V := by
  rcases a with a|⟨p,a,h⟩ <;> rcases b with b|⟨q,b,k⟩
  · obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    exact ManySigned.same_tests g su (mem_inter.mp hp).1 u v a b
  · exact (exclusion_tests g v u b k a).elim
  · exact (exclusion_tests g u v a h b).elim
  · exact pairSame_tests g u v a h b k

lemma splitWitness_tests (g : TestState f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (u : U ∈ H) (cl : p ∈ clean L) (loc : Local p U) (nc : NoChild L p U)
    (hy : y ∈ rest L p U) (sy : y ∈ slots p) : SplitAt H p y U := by
  obtain ⟨j,pj,rfl,rfl⟩ := slotChild (clean_sub cl) sy
  have hj := child (pair_kid pj)
  have n : j ∉ L := untouched cl rfl
  have tipCov : Covered L (tip j) := by
    by_contra b
    obtain ⟨q,hq,_,e⟩ := uncovered su b
    exact gap_tip hq pj e.symm
  have rj := g.ret _ (kids_rows (pair_kid pj)) n
  refine ⟨loc,j,hj,rj,?_,nc _ hj n⟩
  have yj := (in_pair pj).1
  refine Subset.antisymm ?_
    (singleton_subset_iff.mpr (mem_inter.mpr ⟨restSub _ _ _ hy,yj⟩))
  intro z hz
  obtain ⟨zu,zj⟩ := mem_inter.mp hz
  rw [pair_row pj,mem_insert,mem_singleton] at zj
  rw [mem_singleton]
  rcases zj with e|rfl
  · exact e
  · have sub := nesting_tests g u loc hj n (nc _ hj n) (in_pair pj).2 zu tipCov
    exact ((mem_sdiff.mp hy).2 (mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨hj,n,sub⟩,yj⟩)).elim

lemma cleanOutcome_tests (g : TestState f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (br : ∀ q ∈ touched L, label f (gap q) ≠ 0)
    (u : U ∈ H) (cl : p ∈ clean L) (loc : Local p U) (xu : gap p ∈ U) :
    Controlled L U ∨ PairAt L H p U := by
  have hp := clean_sub cl
  have nc : NoChild L p U := fun _ hj _ s => gap_miss hp hj (s xu)
  let R := (rest L p U).erase (gap p)
  have gp : gap p ∈ rest L p U := by
    refine mem_sdiff.mpr ⟨xu,?_⟩
    intro e
    obtain ⟨j,hj,h⟩ := mem_biUnion.mp e
    exact gap_miss hp (mem_filter.mp hj).1 h
  have bad {x} (hx : x ∈ R) : ¬ Covered L x := by
    obtain ⟨ne,hr⟩ := mem_erase.mp hx
    rcases remPoint_tests g u loc hp nc hr with e|⟨j,hj,lj,_⟩|b
    · exact (ne e).elim
    · exact (untouched cl (unchild hj).2 lj).elim
    · exact b
  have s : R ⊆ slots p := by
    intro x hx
    rw [slots,mem_insert,mem_singleton]
    exact ManyLocal.twoPositions su hp (intact cl)
      (loc.1 (restSub _ _ _ (mem_erase.mp hx).2)) (bad hx)
  have readR (d : Signal) (gd : Guard L (below p) d) :
      (∑ x ∈ U, d x) = ∑ x ∈ R, d x := by
    have k := sum_erase_add _ d gp
    rw [zeroAtGap cl gd (Subset.refl _),add_zero] at k
    exact (guardSumRest U hp gd (Subset.refl _)).trans k.symm
  rcases R.eq_empty_or_nonempty with e|ht
  · refine .inl ⟨below p,filter_subset _ _,(sizes.2.2 _ hp).trans (by decide),
      (toll_below hp).trans (by decide),?_⟩
    intro d gd
    rw [readR d gd,e,sum_empty]
  have n : R.card ≠ 1 := by
    intro one
    obtain ⟨x,e⟩ := card_eq_one.mp one
    have k : (∑ t ∈ R, label f t) + label f (gap p) = 0 :=
      (sum_erase_add _ _ gp).trans (labelRest_tests g u hp)
    have z : label f (gap p) = 0 := darkFixed_tests g (mem_union_left _ (mem_image_of_mem gap cl))
    rw [e,sum_singleton,z,add_zero] at k
    exact ManyLocal.lit su br (bad (show x ∈ R by rw [e];simp)) k
  have c : (slots p).card ≤ 2 := (card_insert_le _ _).trans (by simp)
  have := card_pos.mpr ht
  have := card_le_card s
  have e := eq_of_subset_of_card_le s (by omega)
  refine .inr ⟨cl,by omega,?_,?_,?_⟩
  · intro y hy
    obtain ⟨q,hq,lq,rfl⟩ := uncovered su (bad (e.symm ▸ hy))
    exact mem_image_of_mem gap (mem_inter.mpr ⟨hq,lq⟩)
  · exact fun y hy => splitWitness_tests g su u cl loc nc (mem_erase.mp (e.symm ▸ hy : y ∈ R)).2 hy
  · exact fun d gd => by rw [readR d gd,e]

open RawHybrid

lemma sameOn_tests (g : TestState f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (hy : y ∈ tags f L) (u : U ∈ H) (v : V ∈ H)
    (a : ReadAt f L H y U) (b : ReadAt f L H y V) : SameReading L U V := by
  by_cases z : label f y = 0
  · rw [ReadAt,ite_eq_left z] at a b
    exact darkSame a b
  rw [ReadAt,ite_eq_right z] at a b
  rcases mem_union.mp hy with h|h
  · exact brightSame_tests g su h u v a b
  · exact (z (mem_filter.mp (mem_sdiff.mp h).1).2).elim

lemma outcome_tests (g : TestState f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (br : ∀ p ∈ touched L, label f (gap p) ≠ 0)
    (bi : i ∈ broken L) (u : U ∈ H) (a : Hit L i U) :
    Controlled L U ∨ ∃ y ∈ tags f L, ReadAt f L H y U := by
  rcases a.cases with m|⟨ub,uc,n⟩
  · rcases m.sites bi with s|⟨j,bj,e,l⟩
    · have fx : pivot i ∈ fixed L := mem_union_left _ (mem_image_of_mem gap (broken_base bi))
      exact .inl (controlledFixed (s.trans (singleton_subset_iff.mpr fx))
        (show U ⊆ {pivot i,pivot i} from fun _ h => mem_insert_of_mem (s h)))
    have xj : pivot j ∈ U := e.symm ▸ a.piv
    rcases l with b|p
    · rcases cleanOutcome_tests g su br u (broken_base bj) b xj with c|h
      · exact .inl c
      · exact .inr ⟨_,pairTag br h (mem_insert_self _ _)⟩
    · have pj := broken_pair bj
      rcases ManySigned.broken_tests g su br pj (broken_lost bj) (broken_base bj) u p
        (pivotNoChild pj xj a.fresh p) with c|⟨q,hq,k⟩
      · exact .inl c
      · have h : gap q ∈ (par ∩ L).image gap := mem_image_of_mem gap hq
        refine .inr ⟨gap q,mem_union_left _ h,?_⟩
        rw [ReadAt,ite_eq_right (brightTag br h)]
        exact .inl k
  · obtain ⟨y,hy,ne,e⟩ := RawHybrid.double_tests g su bi u a ub uc n
    have fx : pivot i ∈ fixed L := mem_union_left _ (mem_image_of_mem gap (broken_base bi))
    by_cases fy : y ∈ fixed L
    · rw [e]
      exact .inl (controlledFixed (insert_subset fx (singleton_subset_iff.mpr fy)) (Subset.refl _))
    · refine .inr ⟨y,mem_union_right _ (mem_sdiff.mpr ⟨hy,fy⟩),?_⟩
      rw [ReadAt,ite_eq_left (mem_filter.mp hy).2]
      exact ⟨pivot i,fx,ne,e⟩

lemma rankOn_tests {C : Family} {E : Block} (g : TestState f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (esub : E ⊆ tags f L) (good : ∀ U ∈ C, U ∈ H ∧ Fresh L U)
    (all : ∀ U ∈ C, Controlled L U ∨ ∃ y ∈ E, ReadAt f L H y U) : C.card ≤ E.card + 1 := by
  have sm : E.card ≤ 16 := by
    have cap := (card_le_card esub).trans (tagBound_tests g)
    have m : (par ∩ L).card ≤ L.card := card_le_card inter_subset_right
    have b : (broken L).card ≤ L.card := card_le_card inter_subset_right
    have := g.ten
    omega
  obtain ⟨Z,size,_,agree⟩ := ManySigned.cover_tests (C := fun U => U ∈ C) g sm good all
    (fun _ hy _ _ x y => sameOn_tests g su (esub hy) (good _ x).1 (good _ y).1)
  obtain ⟨X,_,rep⟩ := oneRep (fun U => U ∈ C ∧ U ∉ Z)
  have incl : C ⊆ insert X Z := by
    intro U hu
    by_cases z : U ∈ Z
    · exact mem_insert_of_mem z
    obtain ⟨cx,nx⟩ := rep _ ⟨hu,z⟩
    exact mem_insert.mpr (.inl (agree _ _ hu cx z nx))
  exact (card_le_card incl).trans ((card_insert_le _ _).trans (Nat.succ_le_succ size))

lemma rank_tests {C : Family} (g : TestState f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (good : ∀ U ∈ C, U ∈ H ∧ Fresh L U)
    (all : ∀ U ∈ C, Controlled L U ∨ ∃ y ∈ tags f L, ReadAt f L H y U) :
    C.card ≤ (par ∩ L).card + 1 + ((broken L).card - 6) := by
  have h := rankOn_tests g su (Subset.refl _) good all
  have t := tagBound_tests g
  omega

lemma pairRank_tests {C : Family} (g : TestState f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (br : ∀ q ∈ touched L, label f (gap q) ≠ 0)
    (good : ∀ U ∈ C, U ∈ H ∧ Fresh L U)
    (all : ∀ U ∈ C, Controlled L U ∨ ∃ y ∈ tags f L, ReadAt f L H y U)
    (v : V ∈ H) (a : PairAt L H p V) :
    C.card ≤ (par ∩ L).card + ((broken L).card - 6) := by
  obtain ⟨x,xp,y,yp,ne⟩ := one_lt_card.mp (show 1 < (slots p).card by rw [a.two];decide)
  have hx := (pairTag br a xp).1
  have h : C.card ≤ ((tags f L).erase x).card + 1 := by
    apply rankOn_tests g su (erase_subset _ _) good
    intro U hu
    rcases all U hu with c|⟨z,hz,r⟩
    · exact .inl c
    by_cases e : z = x
    · subst z
      rw [ReadAt,ite_eq_right (brightTag br (a.gaps xp))] at r
      rcases r with b|⟨q,b,xq⟩
      · exact (exclusion_tests g v (good U hu).1 a xp b).elim
      have eq := hostEq_tests g v (good U hu).1 (a.split _ xp) (b.split _ xq)
      subst q
      obtain ⟨yt,ry⟩ := pairTag br b yp
      exact .inr ⟨y,mem_erase.mpr ⟨ne.symm,yt⟩,ry⟩
    · exact .inr ⟨z,mem_erase.mpr ⟨e,hz⟩,r⟩
  rw [card_erase_add_one hx] at h
  exact h.trans (tagBound_tests g)

lemma family_tests (g : TestState f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (br : ∀ p ∈ touched L, label f (gap p) ≠ 0)
    (sub : T ⊆ broken L)
    (singles : ∀ i ∈ T, mate i ∉ L → ∃ U ∈ H, Fresh L U ∧ AttackLocal i U) :
    ∃ C : Family, C.card = T.card ∧
      (∀ U ∈ C, U ∈ H ∧ Fresh L U) ∧
      (∀ U ∈ C, Controlled L U ∨ ∃ y ∈ tags f L, ReadAt f L H y U) ∧
      (∀ U ∈ C, ∃ p ∈ par, U ⊆ row p) := by
  obtain ⟨D,hD,inj⟩ := assign_tests g su sub singles
  refine ⟨T.image D,card_image_of_injOn inj,?_,?_,?_⟩
  · intro U hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    exact ⟨(hD _ hi).1,(hD _ hi).2.fresh⟩
  · intro U hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    exact outcome_tests g su br (sub hi) (hD _ hi).1 (hD _ hi).2
  · intro U hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    exact (hD _ hi).2.host (sub hi)

theorem bound_tests (g : TestState f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (br : ∀ p ∈ touched L, label f (gap p) ≠ 0)
    (sub : T ⊆ broken L)
    (singles : ∀ i ∈ T, mate i ∉ L → ∃ U ∈ H, Fresh L U ∧ AttackLocal i U) :
    T.card ≤ (par ∩ L).card + 1 + ((broken L).card - 6) := by
  obtain ⟨C,size,good,all,_⟩ := family_tests g su br sub singles
  rw [← size]
  exact rank_tests g su good all

theorem boundWide_tests {W : Block} (g : TestState f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (br : ∀ p ∈ touched L, label f (gap p) ≠ 0)
    (sub : T ⊆ broken L)
    (singles : ∀ i ∈ T, mate i ∉ L → ∃ U ∈ H, Fresh L U ∧ AttackLocal i U)
    (w : W ∈ H) (nw : Fresh L W) (wide : ∀ p ∈ par, ¬ W ⊆ row p) (ctrl : Controlled L W) :
    T.card ≤ (par ∩ L).card + ((broken L).card - 6) := by
  obtain ⟨C,size,good,all,host⟩ := family_tests g su br sub singles
  have n : W ∉ C := by
    intro h
    obtain ⟨p,hp,s⟩ := host _ h
    exact wide p hp s
  have r : (insert W C).card ≤ (par ∩ L).card + 1 + ((broken L).card - 6) := by
    apply rank_tests g su
    · intro U hu
      rcases mem_insert.mp hu with rfl|h
      · exact ⟨w,nw⟩
      · exact good _ h
    · intro U hu
      rcases mem_insert.mp hu with rfl|h
      · exact .inl ctrl
      · exact all _ h
  rw [card_insert_of_notMem n,size] at r
  omega

end TapeRigidity.JD04.FourHybrid
end
end
