import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.LocalReadings
import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.RowControl

/- Hybrid -/
section

/- Single lost arms use a cut in their own parent or at their clean base.
   Two lost arms at one pivot instead use two distinct adaptive cuts.
   In either case a cut has capacity one. -/

noncomputable section
open Finset BalancedCuts
open scoped Classical
namespace TapeRigidity.JD04.Hybrid

variable {f : ℕ → ℕ} {L U V T : Block} {H : Family} {i j p q x : ℕ}

def LocalAt (L : Block) (i : ℕ) (U : Block) :=
  Fresh L U ∧ AttackLocal i U ∧
    (U ⊆ row (owner i) → U ⊆ row (owner (mate i)) → U ⊆ {pivot i})

def Hit (L : Block) (i : ℕ) (U : Block) :=
  LocalAt L i U ∨ mate i ∈ L ∧ ZCandidate L i U

lemma regular (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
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
    obtain ⟨j,hj,lj,yj⟩ := sharedLost g pi (fun _ h l => su l li (unchild h).2)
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
  have zx : label f (pivot i) = 0 := darkFixed g (mem_union_left _ (mem_image_of_mem gap cp))
  have z := g.laws _ u
  rw [eq,sum_pair (Ne.symm ne),zx,zero_add,yj] at z
  have bal := labelBalance g (broken_pair bj) (singleOfInj su (broken_lost bj)) (broken_base bj)
  apply br (owner j) (mem_image_of_mem owner (broken_lost bj))
  simpa only [z,add_zero] using bal

lemma missing (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (br : ∀ p ∈ touched L, label f (gap p) ≠ 0)
    (bi : i ∈ broken L) (lost : owner (mate i) ∈ L)
    (u : U ∈ H) (nu : Fresh L U) (a : AttackLocal i U) : LocalAt L i U := by
  apply regular g su br bi _ u nu a
  intro j hj lj
  have e := su lj lost ((unchild hj).2.trans (own_par (own _)).symm)
  have low : 28 ≤ j := (mem_Ico.mp (unchild hj).1).1
  exact (Nat.not_le_of_lt (mem_range.mp (own (mate i))) (e ▸ low)).elim

lemma cleanReading (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (u : U ∈ H) (cl : p ∈ clean L) (loc : Local p U) (xu : gap p ∈ U) :
    ∃ B ⊆ par ∩ L, B.card ≤ 2 ∧ (∑ q ∈ B, label f (gap q)) = 0 ∧
      ∀ d : Signal, Guard L (below p) d → (∑ x ∈ U, d x) = ∑ q ∈ B, d (gap q) := by
  have hp := clean_sub cl
  have nc : NoChild L p U := fun _ hj _ s => gap_miss hp hj (s xu)
  let R := rest L p U
  let B := (par ∩ L).filter fun q => gap q ∈ R
  have sub : B ⊆ par ∩ L := filter_subset _ _
  have inj : Set.InjOn gap (↑B : Set ℕ) :=
    fun q hq r hr => armUnique.1 _ (mem_inter.mp (sub hq)).1 _ (mem_inter.mp (sub hr)).1
  have gp : gap p ∈ R := by
    refine mem_sdiff.mpr ⟨xu,?_⟩
    intro e
    obtain ⟨j,hj,h⟩ := mem_biUnion.mp e
    exact gap_miss hp (mem_filter.mp hj).1 h
  have eq : B.image gap = R.erase (gap p) := by
    ext x
    rw [mem_image,mem_erase]
    constructor
    · rintro ⟨q,hq,rfl⟩
      obtain ⟨h,hr⟩ := mem_filter.mp hq
      obtain ⟨qm,ql⟩ := mem_inter.mp h
      exact ⟨fun e => intact cl ((armUnique.1 _ qm _ hp e) ▸ ql),hr⟩
    · rintro ⟨ne,hr⟩
      rcases remPoint g u loc hp nc hr with e|⟨j,hj,lj,_⟩|b
      · exact (ne e).elim
      · exact (untouched cl (unchild hj).2 lj).elim
      · obtain ⟨q,hq,lq,rfl⟩ := uncovered su b
        exact ⟨q,mem_filter.mpr ⟨mem_inter.mpr ⟨hq,lq⟩,hr⟩,rfl⟩
  have few : B.image gap ⊆ {pivot (p+28),pivot (p+56)} := by
    intro x hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
    obtain ⟨h,hr⟩ := mem_filter.mp hq
    obtain ⟨qm,ql⟩ := mem_inter.mp h
    rw [mem_insert,mem_singleton]
    exact ManyLocal.gapPositions p hp q qm (fun e => intact cl (e ▸ ql))
      (loc.1 (restSub _ _ _ hr))
  have sumEq {G : Type} [AddCommGroup G] (w : ℕ → G) (z : w (gap p) = 0) :
      (∑ x ∈ R, w x) = ∑ q ∈ B, w (gap q) := by
    rw [← sum_image inj,eq]
    have k := sum_erase_add _ w gp
    rw [z,add_zero] at k
    exact k.symm
  refine ⟨B,sub,?_,?_,?_⟩
  · rw [← card_image_of_injOn inj]
    exact (card_le_card few).trans ((card_insert_le _ _).trans (by simp))
  · rw [← sumEq (label f) (darkFixed g (mem_union_left _ (mem_image_of_mem gap cl)))]
    exact labelRest g u hp
  · intro d gd
    exact (guardSumRest U hp gd (Subset.refl _)).trans
      (sumEq d (zeroAtGap cl gd (Subset.refl _)))

lemma cleanSmall (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (br : ∀ p ∈ touched L, label f (gap p) ≠ 0) (hm : (par ∩ L).card ≤ 3)
    (u : U ∈ H) (cl : p ∈ clean L) (loc : Local p U) (xu : gap p ∈ U) :
    Controlled L U := by
  obtain ⟨B,sub,few,z,readB⟩ := cleanReading g su u cl loc xu
  have hp := clean_sub cl
  by_cases e : B = ∅
  · refine ⟨below p,filter_subset _ _,(sizes.2.2 _ hp).trans (by decide),
      (toll_below hp).trans (by decide),?_⟩
    intro d gd
    rw [readB d gd,e,sum_empty]
  have a := not_one_gap br sub z
  have b := not_one_gap br (T := (par ∩ L) \ B) sdiff_subset (by
    rw [sum_sdiff_eq_sub sub,label_gap_total g su,z,sub_zero])
  have n := card_pos.mpr (nonempty_iff_ne_empty.mpr e)
  have c := card_sdiff_add_card_eq_card sub
  have eq := eq_of_subset_of_card_le sub (by omega)
  refine ⟨below p ∪ wideKids L,union_subset (filter_subset _ _) (wideKids_sub L),
    (card_union_le _ _).trans ?_,(toll_union _ _).trans ?_,?_⟩
  · have := sizes.2.2 _ hp
    have := wideKids_card L
    omega
  · have := toll_below hp
    have := wideKids_toll L
    omega
  intro d gd
  rw [readB d (gd.mono subset_union_left),eq]
  exact signal_gap_total su (gd.mono subset_union_right)

lemma mateBroken (bi : i ∈ broken L) (lm : mate i ∈ L) : mate i ∈ broken L := by
  have pi := broken_pair bi
  exact mem_inter.mpr ⟨mem_filter.mpr ⟨mateP pi,by rw [sameBase pi];exact broken_base bi⟩,lm⟩

lemma Hit.fresh (a : Hit L i U) : Fresh L U := a.elim (fun h => h.1) (fun h => h.2.1)

lemma Hit.piv (a : Hit L i U) : pivot i ∈ U := a.elim (fun h => h.2.1.1) (fun h => h.2.2.1)

lemma Hit.sites (bi : i ∈ broken L) (a : Hit L i U) :
    U ⊆ {pivot i} ∨ ∃ j ∈ broken L, pivot j = pivot i ∧
      (Local (base j) U ∨ Local (owner j) U) := by
  have pi := broken_pair bi
  rcases a with ⟨_,⟨xu,s⟩,both⟩|⟨lm,ca⟩
  · by_cases small : U ⊆ {pivot i}
    · exact .inl small
    refine .inr ⟨i,bi,rfl,?_⟩
    have left (b : U ⊆ row (base i)) (p : U ⊆ row (owner i)) : False :=
      small (fun _ hx => mem_singleton.mpr (privateEdge pi (b hx) (p hx)))
    have right (b : U ⊆ row (base i)) (p : U ⊆ row (owner (mate i))) : False := by
      apply small
      intro y hy
      rw [mem_singleton,← pivot_mate pi]
      exact privateEdge (mateP pi) (by rw [sameBase pi];exact b hy) (p hy)
    have pick {q} (hq : q ∈ par) (sub : U ⊆ row q) :
        q = base i ∨ q = owner i ∨ q = owner (mate i) := by
      have h := stems_mem.mpr ⟨hq,sub xu⟩
      simpa only [pivotStems pi,mem_insert,mem_singleton] using h
    rcases s with b|p
    · refine .inl ⟨b,?_⟩
      intro q hq h
      rcases pick hq h with e|e|e
      · exact e
      · exact (left b (e ▸ h)).elim
      · exact (right b (e ▸ h)).elim
    · refine .inr ⟨p,?_⟩
      intro q hq h
      rcases pick hq h with e|e|e
      · exact (left (e ▸ h) p).elim
      · exact e
      · exact (small (both p (e ▸ h))).elim
  · rcases ca.sites pi with e|b|p|q
    · exact .inl e
    · exact .inr ⟨i,bi,rfl,.inl b⟩
    · exact .inr ⟨i,bi,rfl,.inr p⟩
    · exact .inr ⟨mate i,mateBroken bi lm,pivot_mate pi,.inr q⟩

lemma common (su : Set.InjOn owner (↑L : Set ℕ)) (bi : i ∈ broken L)
    (bj : j ∈ broken L) (a : Hit L i U) (b : Hit L j U) : pivot i = pivot j := by
  rcases a.sites bi with m|⟨k,bk,ki,lk⟩
  · exact (mem_singleton.mp (m b.piv)).symm
  rcases b.sites bj with m|⟨l,bl,lj,ll⟩
  · exact mem_singleton.mp (m a.piv)
  rw [← ki,← lj]
  rcases lk with bk'|ok <;> rcases ll with bl'|ol
  · exact congrArg gap (bl'.2 _ (baseP (broken_pair bk)) bk'.1)
  · exact (untouched (broken_base bk) (bk'.2 _ (own l) ol.1) (broken_lost bl)).elim
  · exact (untouched (broken_base bl) (bl'.2 _ (own k) ok.1) (broken_lost bk)).elim
  · exact congrArg pivot (su (broken_lost bk) (broken_lost bl) (ol.2 _ (own k) ok.1))

lemma outcome (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (br : ∀ p ∈ touched L, label f (gap p) ≠ 0) (hm : (par ∩ L).card ≤ 3)
    (bi : i ∈ broken L) (u : U ∈ H) (a : Hit L i U) :
    Controlled L U ∨ ∃ p ∈ par ∩ L, ManySigned.At L H (gap p) U := by
  rcases a.sites bi with m|⟨j,bj,e,l⟩
  · have fx : pivot i ∈ fixed L := mem_union_left _ (mem_image_of_mem gap (broken_base bi))
    exact .inl (controlledFixed (m.trans (singleton_subset_iff.mpr fx))
      (show U ⊆ {pivot i,pivot i} from fun _ h => mem_insert_of_mem (m h)))
  have xj : pivot j ∈ U := e.symm ▸ a.piv
  rcases l with b|p
  · exact .inl (cleanSmall g su br hm u (broken_base bj) b xj)
  · have pj := broken_pair bj
    exact ManySigned.broken g su br pj (broken_lost bj) (broken_base bj) u p
      (pivotNoChild pj xj a.fresh p)

lemma doubleEligible (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (bi : i ∈ broken L) (lm : mate i ∈ L) : Eligible H L i := by
  have pi := broken_pair bi
  have li := broken_lost bi
  exact ⟨pi,li,g.ret _ (par_rows (baseP pi)) (intact (broken_base bi)),
    g.ret _ (par_rows (own _)) (parentIntact pi (singleOfInj su li)),
    g.ret _ (par_rows (own _)) (parentIntact (mateP pi) (singleOfInj su lm))⟩

lemma assign (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (sub : T ⊆ broken L) (singles : ∀ i ∈ T, mate i ∉ L → ∃ U ∈ H, LocalAt L i U) :
    ∃ D : ℕ → Block, (∀ i ∈ T, D i ∈ H ∧ Hit L i (D i)) ∧ Set.InjOn D (↑T : Set ℕ) := by
  let S := T.filter fun i => mate i ∈ L
  have ok : ∀ i ∈ S, Eligible H L i := fun i hi =>
    doubleEligible g su (sub (mem_filter.mp hi).1) (mem_filter.mp hi).2
  obtain ⟨C,hC,sep⟩ := ManySigned.assign g su ok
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

lemma rank (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    {D : ℕ → Block} (hD : ∀ i ∈ T, D i ∈ H ∧ Hit L i (D i))
    (inj : Set.InjOn D (↑T : Set ℕ))
    (outcomes : ∀ i ∈ T, Controlled L (D i) ∨
      ∃ p ∈ par ∩ L, ManySigned.At L H (gap p) (D i)) :
    T.card ≤ (par ∩ L).card + 1 := by
  let C := fun X => X ∈ T.image D
  have good : ∀ X, C X → X ∈ H ∧ Fresh L X := by
    intro X hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact ⟨(hD _ hi).1,(hD _ hi).2.fresh⟩
  have all : ∀ X, C X → Controlled L X ∨ ∃ p ∈ par ∩ L, ManySigned.At L H (gap p) X := by
    intro X hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact outcomes _ hi
  have sm : (par ∩ L).card ≤ 16 :=
    (card_le_card inter_subset_right).trans (g.ten.trans (by decide))
  obtain ⟨Z,size,_,agree⟩ := ManySigned.cover (A := fun p => ManySigned.At L H (gap p))
    g sm good all (fun _ hp _ _ x y =>
      ManySigned.same g su (mem_inter.mp hp).1 (good _ x).1 (good _ y).1)
  obtain ⟨X,_,rep⟩ := oneRep (fun U => C U ∧ U ∉ Z)
  have incl : T.image D ⊆ insert X Z := by
    intro U hu
    by_cases z : U ∈ Z
    · exact mem_insert_of_mem z
    obtain ⟨cx,nx⟩ := rep _ ⟨hu,z⟩
    exact mem_insert.mpr (.inl (agree _ _ hu cx z nx))
  rw [← card_image_of_injOn inj]
  exact (card_le_card incl).trans ((card_insert_le _ _).trans (Nat.succ_le_succ size))

theorem bound (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (br : ∀ p ∈ touched L, label f (gap p) ≠ 0) (hm : (par ∩ L).card ≤ 3)
    (sub : T ⊆ broken L) (singles : ∀ i ∈ T, mate i ∉ L → ∃ U ∈ H, LocalAt L i U) :
    T.card ≤ (par ∩ L).card + 1 := by
  obtain ⟨D,hD,inj⟩ := assign g su sub singles
  exact rank g su hD inj (fun i hi => outcome g su br hm (sub hi) (hD i hi).1 (hD i hi).2)

end TapeRigidity.JD04.Hybrid
end

end

/- RawHybrid -/
section

/- A cut in both arm owners besides the pivot is a two point cut.
   Its second point is dark and accounts for at most one reading
   independently of how many different arms can use it. -/

noncomputable section
open Finset BalancedCuts
open scoped Classical
namespace TapeRigidity.JD04.RawHybrid

variable {f : ℕ → ℕ} {L U V T : Block} {H : Family} {i j p x y : ℕ}

def Hit (L : Block) (i : ℕ) (U : Block) :=
  (Fresh L U ∧ AttackLocal i U) ∨ mate i ∈ L ∧ ZCandidate L i U

lemma Hit.fresh (a : Hit L i U) : Fresh L U := a.elim (fun h => h.1) (fun h => h.2.1)

lemma Hit.piv (a : Hit L i U) : pivot i ∈ U := a.elim (fun h => h.2.1) (fun h => h.2.2.1)

lemma Hit.cases (a : Hit L i U) :
    Hybrid.Hit L i U ∨ U ⊆ row (owner i) ∧ U ⊆ row (owner (mate i)) ∧ ¬ U ⊆ {pivot i} := by
  rcases a with ⟨nu,b⟩|h
  · by_cases ok : U ⊆ row (owner i) → U ⊆ row (owner (mate i)) → U ⊆ {pivot i}
    · exact .inl (.inl ⟨nu,b,ok⟩)
    · push Not at ok
      exact .inr ok
  · exact .inl (.inr h)

lemma common (su : Set.InjOn owner (↑L : Set ℕ)) (bi : i ∈ broken L)
    (bj : j ∈ broken L) (a : Hit L i U) (b : Hit L j U) : pivot i = pivot j := by
  rcases a.cases with m|⟨p,q,_⟩
  · rcases b.cases with n|⟨p,q,_⟩
    · exact Hybrid.common su bi bj m n
    · exact noPivot j (broken_pair bj) _ (baseP (broken_pair bi)) (p a.piv) (q a.piv)
  · exact (noPivot i (broken_pair bi) _ (baseP (broken_pair bj)) (p b.piv) (q b.piv)).symm

lemma double (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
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
    exact sharedLost g pi (fun _ h l => su l li (unchild h).2) u a.piv ub uc ht ne cov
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
    darkFixed g (mem_union_left _ (mem_image_of_mem gap (broken_base bi)))
  have z := g.laws _ u
  rw [eq,sum_pair (Ne.symm ny),zx,zero_add] at z
  exact ⟨y,mem_filter.mpr ⟨mem_powerset.mp (g.dom u) hy,z⟩,Ne.symm ny,eq⟩

def DarkAt (L : Block) (y : ℕ) (U : Block) :=
  ∃ z ∈ fixed L, z ≠ y ∧ U = {z,y}

lemma darkSame (a : DarkAt L y U) (b : DarkAt L y V) : SameReading L U V := by
  obtain ⟨z,hz,zy,rfl⟩ := a
  obtain ⟨t,ht,ty,rfl⟩ := b
  obtain ⟨I,hi,ci,ti,zi⟩ := keepFixed hz
  obtain ⟨J,hj,cj,tj,zj⟩ := keepFixed ht
  refine ⟨I ∪ J,union_subset hi hj,(card_union_le _ _).trans (by omega),
    (toll_union _ _).trans (by omega),?_⟩
  intro d gd
  rw [sum_pair zy,sum_pair ty,zi d (gd.mono subset_union_left),zj d (gd.mono subset_union_right)]

def tags (f : ℕ → ℕ) (L : Block) :=
  ((par ∩ L).image gap) ∪ (blank (label f) \ fixed L)

def ReadAt (f : ℕ → ℕ) (L : Block) (H : Family) (y : ℕ) (U : Block) :=
  if label f y = 0 then DarkAt L y U else ManySigned.At L H y U

lemma tagBound (g : State f L H) :
    (tags f L).card ≤ (par ∩ L).card + ((broken L).card - 6) := by
  have sub : fixed L ⊆ blank (label f) := fun _ h =>
    mem_filter.mpr ⟨fixed_sub L h,darkFixed g h⟩
  have c := fixed_count L
  have b := smallBlank g.image g.inj
  have t : (touched L).card ≤ L.card := card_image_le
  have ten := g.ten
  have s := card_sdiff_add_card_eq_card sub
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le (by omega))

lemma same (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (hy : y ∈ tags f L) (u : U ∈ H) (v : V ∈ H)
    (a : ReadAt f L H y U) (b : ReadAt f L H y V) : SameReading L U V := by
  by_cases z : label f y = 0
  · rw [ReadAt,ite_eq_left z] at a b
    exact darkSame a b
  rw [ReadAt,ite_eq_right z] at a b
  rcases mem_union.mp hy with h|h
  · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    exact ManySigned.same g su (mem_inter.mp hp).1 u v a b
  · exact (z (mem_filter.mp (mem_sdiff.mp h).1).2).elim

lemma outcome (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (br : ∀ p ∈ touched L, label f (gap p) ≠ 0) (hm : (par ∩ L).card ≤ 3)
    (bi : i ∈ broken L) (u : U ∈ H) (a : Hit L i U) :
    Controlled L U ∨ ∃ y ∈ tags f L, ReadAt f L H y U := by
  rcases a.cases with m|⟨ub,uc,n⟩
  · rcases Hybrid.outcome g su br hm bi u m with c|⟨p,hp,k⟩
    · exact .inl c
    · obtain ⟨pm,lp⟩ := mem_inter.mp hp
      have nz := br p (mem_image.mpr ⟨p,lp,own_par pm⟩)
      exact .inr ⟨gap p,mem_union_left _ (mem_image_of_mem gap hp),by rwa [ReadAt,ite_eq_right nz]⟩
  · obtain ⟨y,hy,ne,e⟩ := double g su bi u a ub uc n
    have fx : pivot i ∈ fixed L := mem_union_left _ (mem_image_of_mem gap (broken_base bi))
    by_cases fy : y ∈ fixed L
    · rw [e]
      exact .inl (controlledFixed (insert_subset fx (singleton_subset_iff.mpr fy)) (Subset.refl _))
    · refine .inr ⟨y,mem_union_right _ (mem_sdiff.mpr ⟨hy,fy⟩),?_⟩
      rw [ReadAt,ite_eq_left (mem_filter.mp hy).2]
      exact ⟨pivot i,fx,ne,e⟩

lemma assign (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (sub : T ⊆ broken L) (singles : ∀ i ∈ T, mate i ∉ L → ∃ U ∈ H, Fresh L U ∧ AttackLocal i U) :
    ∃ D : ℕ → Block, (∀ i ∈ T, D i ∈ H ∧ Hit L i (D i)) ∧ Set.InjOn D (↑T : Set ℕ) := by
  let S := T.filter fun i => mate i ∈ L
  have ok : ∀ i ∈ S, Eligible H L i := fun i hi =>
    Hybrid.doubleEligible g su (sub (mem_filter.mp hi).1) (mem_filter.mp hi).2
  obtain ⟨C,hC,sep⟩ := ManySigned.assign g su ok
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

lemma Hit.host (bi : i ∈ broken L) (a : Hit L i U) : ∃ p ∈ par, U ⊆ row p := by
  rcases a with ⟨_,_,h|h⟩|⟨_,_,_,h|h|h,_⟩
  · exact ⟨_,baseP (broken_pair bi),h⟩
  · exact ⟨_,own _,h⟩
  · exact ⟨_,baseP (broken_pair bi),h⟩
  · exact ⟨_,own _,h⟩
  · exact ⟨_,own _,h⟩

lemma rank {C : Family} (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (good : ∀ U ∈ C, U ∈ H ∧ Fresh L U)
    (all : ∀ U ∈ C, Controlled L U ∨ ∃ y ∈ tags f L, ReadAt f L H y U) :
    C.card ≤ (par ∩ L).card + 1 + ((broken L).card - 6) := by
  have cap := tagBound g
  have sm : (tags f L).card ≤ 16 := by
    have m : (par ∩ L).card ≤ L.card := card_le_card inter_subset_right
    have b : (broken L).card ≤ L.card := card_le_card inter_subset_right
    have := g.ten
    omega
  obtain ⟨Z,size,_,agree⟩ := ManySigned.cover (C := fun U => U ∈ C) g sm good all
    (fun _ hy _ _ x y => same g su hy (good _ x).1 (good _ y).1)
  obtain ⟨X,_,rep⟩ := oneRep (fun U => U ∈ C ∧ U ∉ Z)
  have incl : C ⊆ insert X Z := by
    intro U hu
    by_cases z : U ∈ Z
    · exact mem_insert_of_mem z
    obtain ⟨cx,nx⟩ := rep _ ⟨hu,z⟩
    exact mem_insert.mpr (.inl (agree _ _ hu cx z nx))
  exact (card_le_card incl).trans ((card_insert_le _ _).trans (by omega))

lemma family (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (br : ∀ p ∈ touched L, label f (gap p) ≠ 0) (hm : (par ∩ L).card ≤ 3)
    (sub : T ⊆ broken L)
    (singles : ∀ i ∈ T, mate i ∉ L → ∃ U ∈ H, Fresh L U ∧ AttackLocal i U) :
    ∃ C : Family, C.card = T.card ∧
      (∀ U ∈ C, U ∈ H ∧ Fresh L U) ∧
      (∀ U ∈ C, Controlled L U ∨ ∃ y ∈ tags f L, ReadAt f L H y U) ∧
      (∀ U ∈ C, ∃ p ∈ par, U ⊆ row p) := by
  obtain ⟨D,hD,inj⟩ := assign g su sub singles
  refine ⟨T.image D,card_image_of_injOn inj,?_,?_,?_⟩
  · intro U hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    exact ⟨(hD _ hi).1,(hD _ hi).2.fresh⟩
  · intro U hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    exact outcome g su br hm (sub hi) (hD _ hi).1 (hD _ hi).2
  · intro U hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    exact (hD _ hi).2.host (sub hi)

theorem bound (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (br : ∀ p ∈ touched L, label f (gap p) ≠ 0) (hm : (par ∩ L).card ≤ 3)
    (sub : T ⊆ broken L)
    (singles : ∀ i ∈ T, mate i ∉ L → ∃ U ∈ H, Fresh L U ∧ AttackLocal i U) :
    T.card ≤ (par ∩ L).card + 1 + ((broken L).card - 6) := by
  obtain ⟨C,size,good,all,_⟩ := family g su br hm sub singles
  rw [← size]
  exact rank g su good all

theorem boundWide {W : Block} (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (br : ∀ p ∈ touched L, label f (gap p) ≠ 0) (hm : (par ∩ L).card ≤ 3)
    (sub : T ⊆ broken L)
    (singles : ∀ i ∈ T, mate i ∉ L → ∃ U ∈ H, Fresh L U ∧ AttackLocal i U)
    (w : W ∈ H) (nw : Fresh L W) (wide : ∀ p ∈ par, ¬ W ⊆ row p) (ctrl : Controlled L W) :
    T.card ≤ (par ∩ L).card + ((broken L).card - 6) := by
  obtain ⟨C,size,good,all,host⟩ := family g su br hm sub singles
  have n : W ∉ C := by
    intro h
    obtain ⟨p,hp,s⟩ := host _ h
    exact wide p hp s
  have r : (insert W C).card ≤ (par ∩ L).card + 1 + ((broken L).card - 6) := by
    apply rank g su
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

theorem impossible (g : State f L H) (lo : 2 ≤ (par ∩ L).card) (hi : (par ∩ L).card ≤ 3)
    (raw : ∀ i ∈ broken L, mate i ∉ L → ∃ U ∈ H, Fresh L U ∧ AttackLocal i U) : False := by
  obtain ⟨_,su,_,br,_,many⟩ := manySplit g lo
  have h := bound g su br hi (Subset.refl _) raw
  omega

end TapeRigidity.JD04.RawHybrid
end

end

/- FaceChain -/
section

open Finset BalancedCuts

namespace TapeRigidity.JD04

variable {D A B U V : Block} {H : Family} {x z t : ℕ}

private def orient (x : ℕ) (S : Block) (a : Bool) := if x ∈ S then a else !a

private lemma faceHit (td : t ∈ D) (x : ℕ) (S : Block) (a : Bool) :
    jyHit S a t ↔ jyHit (face D S x) (orient x S a) t := by
  by_cases h : x ∈ S <;> cases a <;> simp [face,orient,jyHit,h,td]

private lemma faceVotes : ∀ a b c d : Bool,
    vote true a + vote true b + vote true c + vote true d ≤ 2 →
    vote false a + vote false b + vote false c + vote true d ≤ 2 →
    vote true a + vote false b + vote false d ≤ 2 →
    vote true b + vote false c + vote false d ≤ 2 →
    vote true c + vote false a + vote false d ≤ 2 → False := by decide +kernel

/-- If {x,z} is retained, the sides containing x but omitting z have
    width at most two. We assume each side misses one more point so
    that it crosses the pair whenever it belongs to an antichain. -/
theorem face_chain (dom : H ⊆ D.powerset) (free : FourFree D H)
    (ha : A ∈ H) (hu : U ∈ H) (hv : V ∈ H) (hp : ({x,z} : Block) ∈ H)
    (za : z ∉ face D A x) (zu : z ∉ face D U x) (zv : z ∉ face D V x)
    (oa : ∃ t ∈ D, t ≠ z ∧ t ∉ face D A x)
    (ou : ∃ t ∈ D, t ≠ z ∧ t ∉ face D U x)
    (ov : ∃ t ∈ D, t ≠ z ∧ t ∉ face D V x)
    (nau : ¬ face D A x ⊆ face D U x) (nua : ¬ face D U x ⊆ face D A x)
    (nav : ¬ face D A x ⊆ face D V x) (nva : ¬ face D V x ⊆ face D A x) :
    face D U x ⊆ face D V x ∨ face D V x ⊆ face D U x := by
  classical
  by_contra! nn
  obtain ⟨nuv,nvu⟩ := nn
  let P : Block := {x,z}
  let W : Family := {A,U,V,P}
  let F (S : Block) := face D S x
  have xp : x ∈ P := by simp [P]
  have zp : z ∈ P := by simp [P]
  have fp : F P = P := by simp [F,face,xp]
  have wh : W ⊆ H := by
    change P ∈ H at hp
    simp [W,insert_subset_iff,ha,hu,hv,hp]
  have sub {S} (hs : S ∈ H) := mem_powerset.mp (dom hs)
  have xd := sub hp xp
  have zd := sub hp zp
  have top (S : Block) : x ∈ F S := by
    by_cases h : x ∈ S <;> simp [F,face,h,xd]
  have fs {S} (s : S ∈ H) : F S ⊆ D := by
    by_cases h : x ∈ S
    · simpa only [F,face,ite_eq_left h] using sub s
    · simp only [F,face,ite_eq_right h]
      exact sdiff_subset
  have np (S T : Block) (zs : z ∉ F S) (st : ¬ F S ⊆ F T) : ¬ F S ⊆ F P := by
    rw [fp]
    intro e
    apply st
    intro t ht
    have p := e ht
    simp only [P,mem_insert,mem_singleton] at p
    exact (p.resolve_right (fun eq => zs (eq ▸ ht))).symm ▸ top T
  have nap := np A U za nau
  have nup := np U V zu nuv
  have nvp := np V A zv nva
  have npa : ¬ F P ⊆ F A := by rw [fp];exact fun e => za (e zp)
  have npu : ¬ F P ⊆ F U := by rw [fp];exact fun e => zu (e zp)
  have npv : ¬ F P ⊆ F V := by rw [fp];exact fun e => zv (e zp)
  change ¬ F A ⊆ F U at nau
  change ¬ F U ⊆ F A at nua
  change ¬ F A ⊆ F V at nav
  change ¬ F V ⊆ F A at nva
  change ¬ F U ⊆ F V at nuv
  change ¬ F V ⊆ F U at nvu
  have sep : ∀ S ∈ W, ∀ T ∈ W, S ≠ T → ¬ F S ⊆ F T := by
    simp [W,nau,nua,nav,nva,nuv,nvu,nap,nup,nvp,npa,npu,npv]
  have miss : ∀ S ∈ W, S ≠ P → z ∉ F S ∧ ∃ t ∈ D, t ≠ z ∧ t ∉ F S := by
    intro S hs n
    simp only [W,mem_insert,mem_singleton] at hs
    rcases hs with rfl|rfl|rfl|e
    · exact ⟨za,oa⟩
    · exact ⟨zu,ou⟩
    · exact ⟨zv,ov⟩
    · exact (n e).elim
  have ext {S T : Block} (s : S ∈ W) (t : T ∈ W) (st : S ≠ T) :
      ∃ y ∈ D, y ∉ F S ∧ y ∉ F T := by
    have out {Q} (q : Q ∈ W) (n : Q ≠ P) : ∃ y ∈ D, y ∉ F Q ∧ y ∉ F P := by
      obtain ⟨y,yd,yz,yq⟩ := (miss _ q n).2
      have yx : y ≠ x := fun e => yq (e.symm ▸ top Q)
      exact ⟨y,yd,yq,by simp [fp,P,yx,yz]⟩
    by_cases a : S = P
    · subst S
      obtain ⟨y,yd,yt,yp⟩ := out t st.symm
      exact ⟨y,yd,yp,yt⟩
    by_cases b : T = P
    · subst T
      exact out s st
    exact ⟨z,zd,(miss _ s a).1,(miss _ t b).1⟩
  have cr : JCross D W := by
    intro S hs T ht st k r
    have c : ∀ b c : Bool, ∃ t ∈ D, jyHit (F S) b t ∧ jyHit (F T) c t := by
      intro b c
      cases b <;> cases c
      · obtain ⟨t,td,ts,tt⟩ := ext hs ht st
        exact ⟨t,td,by simp [jyHit,ts],by simp [jyHit,tt]⟩
      · obtain ⟨t,tt,ts⟩ := not_subset.mp (sep _ ht _ hs st.symm)
        exact ⟨t,fs (wh ht) tt,by simp [jyHit,ts],by simp [jyHit,tt]⟩
      · obtain ⟨t,ts,tt⟩ := not_subset.mp (sep _ hs _ ht st)
        exact ⟨t,fs (wh hs) ts,by simp [jyHit,ts],by simp [jyHit,tt]⟩
      · exact ⟨x,xd,by simp [jyHit,top S],by simp [jyHit,top T]⟩
    obtain ⟨t,td,ts,tt⟩ := c (orient x S k) (orient x T r)
    exact ⟨t,td,(faceHit td x S k).mpr ts,(faceHit td x T r).mpr tt⟩
  have no : JNo D W := by
    rintro ⟨Q,hq,n,w⟩
    exact free ⟨Q,mem_powerset.mpr ((mem_powerset.mp hq).trans wh),n,w⟩
  have ne {S T : Block} (m : ¬ F S ⊆ F T) : S ≠ T := fun e => m (congrArg F e).subset
  have wc : W.card = 4 := by simp [W,ne nau,ne nav,ne nap,ne nuv,ne nup,ne nvp]
  obtain ⟨f,ok⟩ := jyLocal D W (wh.trans dom) cr no W (Subset.refl _) wc
  let g (Y : Block) := orient x Y (f Y)
  have votes (i : ℕ) (hi : i ∈ D) : vote (decide (i ∈ F A)) (g A) +
      vote (decide (i ∈ F U)) (g U) + vote (decide (i ∈ F V)) (g V) +
      vote (decide (i ∈ F P)) (g P) ≤ 2 := by
    have test (Y : Block) : jyHit Y (f Y) i ↔ decide (i ∈ F Y) = g Y := by
      rw [faceHit hi x]
      change jyHit (F Y) (g Y) i ↔ _
      cases e : g Y <;> simp [jyHit]
    have k := ok i hi
    rw [card_filter] at k
    simpa only [W,sum_insert,mem_insert,mem_singleton,ne nau,ne nav,ne nap,ne nuv,ne nup,ne nvp,
      not_false_eq_true,or_false,sum_singleton,test,vote,← add_assoc] using k
  change z ∉ F A at za
  change z ∉ F U at zu
  change z ∉ F V at zv
  apply faceVotes (g A) (g U) (g V) (g P)
  · simpa [top] using votes x xd
  · simpa [za,zu,zv,fp,zp] using votes z zd
  · obtain ⟨t,ta,tu⟩ := not_subset.mp nau
    have v := votes t (fs ha ta)
    have tx : t ≠ x := fun e => tu (e.symm ▸ top U)
    have tz : t ≠ z := fun e => za (e ▸ ta)
    simp only [ta,tu,fp,P,mem_insert,mem_singleton,tx,tz,or_false,decide_false,decide_true] at v ⊢
    omega
  · obtain ⟨t,tu,tv⟩ := not_subset.mp nuv
    have v := votes t (fs hu tu)
    have tx : t ≠ x := fun e => tv (e.symm ▸ top V)
    have tz : t ≠ z := fun e => zu (e ▸ tu)
    simp only [tu,tv,fp,P,mem_insert,mem_singleton,tx,tz,or_false,decide_false,decide_true] at v ⊢
    omega
  · obtain ⟨t,tv,ta⟩ := not_subset.mp nva
    have v := votes t (fs hv tv)
    have tx : t ≠ x := fun e => ta (e.symm ▸ top A)
    have tz : t ≠ z := fun e => zv (e ▸ tv)
    simp only [tv,ta,fp,P,mem_insert,mem_singleton,tx,tz,or_false,decide_false,decide_true] at v ⊢
    omega


variable {f : ℕ → ℕ} {L C : Block} {i y : ℕ}

/-- The opposite row B tests all private points for which row A is
    the only possible retained separator from x and the arm tip z. -/
def Probe (L A B : Block) (x z y : ℕ) :=
  y ∈ B ∧ y ∉ A ∧ ∀ k ∈ rows, k ∉ L → Across x y z (row k) → row k = A

def FullCarrier (L A B : Block) (x z : ℕ) (U : Block) :=
  Fresh L U ∧ A ⊆ face pts U x ∧ z ∉ face pts U x ∧
  ∀ y, Probe L A B x z y → y ∉ face pts U x

lemma min_carrier (g : State f L H) (fork : Fork pts H A B C x)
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
  rcases fork_turn g fork s sep tb ta tc zc za zb with ⟨xs,sa|sb|sc⟩|carry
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
theorem attack_minima (g : State f L H) (pi : i ∈ pairs) (li : i ∈ L)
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
    (attack_three g pi li kb kp km).resolve_left loc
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
  obtain ⟨M,m,cm',om⟩ := min_carrier g h e cb cp
    (fun T t nt x s => loc ⟨T,t,nt,x,s⟩) u nu bp ru
  obtain ⟨N,n,cn',on'⟩ := min_carrier g h' e cp cb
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

/- Seeds -/
section

open Finset BalancedCuts

namespace TapeRigidity.JD04

def anchorIndex (i : ℕ) (side : Bool) := if side then owner i else base i

def anchor (i : ℕ) (side : Bool) := bitrow (anchorIndex i side)

/-- Packed in successive 171-bit slots, base first, then owner.
    Include the mate tip z and the private points sharing at most
    the mate's owner q with z. Since q contains the pivot too, q can
    never be a separator of the pivot from z. -/
def nega (i : ℕ) (side : Bool) :=
  (0x1100041000000900600600420400000002005002480040140001220100800101030100000000000014000002000808000008809002000c0800000080002000100a800800004401008000004600800000010000084040040010100000110060020010020000010000502000054000800081020020110008210000000000000001080040202800000a00901404100000100000009000000a8000400101010040010000a20000001000000300080020201000401200400a0840000010000200a80004112000000082020020020010c20000000000000400100100001000202a0040161000000020000400520004221000000102040040040001120000400000010000200080002004200c00a046010000002000020010004806000080028180002001204040000000000090000004120000000080000101002010182080400040010040000700000a060000200000084c0082000000600000080c0080408100100300000010302080400140000000080500220100800220000000500100800000a000001018010080808020030000001060108000012000000024000044010080002200400021010080000004000020300480410100100220020080c001000000c0000000180100810200200404000000420100800000180000246000008102002004400200c110000000014000000030020101010040040800000084010040080020180000e0000140c00000002001018210000000000800000060090082020020040400000104020080280000008100a00440201000800000020304201000000030000008c00001020400500800000002228000008100802a0004000c08000100880001080000000c00000200080000000900100500a0030080000012000200800080540002001808000200080001100000008a0000880010000000120010160040230000000012000100400120890000002410000100100082100000001400000002200002000400201c00c0084000000000c00a008002211080000018100002002000009000060002028000004000010002001032004021800000001080040080064030000400300c000300090200000004000001080800800002000400204c0040060000000020800804300080280002444001000202020200000003000000002100080005000800403202800a000002000040100030150010040188000100010084010000000300000060810004000220080040480140080000020000c01402400000003c00808002200400000402040020002000006001080001440004c010001010010220000140084180020000520041000410140008080408000800400100800100a000818000a0480000100204201002800002800400002c0081000820108000100808202800a80480000000700101400140080000080408404001000a0300080000140100c00400030000101004003200108300040000a000824000a0200010100810401002000006001000003c400010080004800030200000460000050008000050010280014020000020101040500400000c00210100288000100640020200204000000e00140600100000200201c0008004000020200840600800201000201480102000840900000200408002001400000c00200000688000b000000800006040008084100010050010240088000100010084000000000300000258004014040100000000010102010000000100000040200a01010001020000402200004000000003000000180a802802000000000000804400800000010000000020140080800202000080020000400000002280102010054010800000000000110008010000000100014000482041000001040000400400208000000005001000100a802040000000000001000082000000110000840088402200000204000080080000200001800080a80024112040000000000000020010820000000200002001900404000004030000c002400000000100000052004422108000000000000004000102000040004001280020020800910000400080808000000000c000001000c806010080000000006001004040000000000004401080020000000080b002811004000000800000400102c000050000080600000000000844000000000000801100040000000100e00200420400000002000140100004080400220000800200000010480000000000004002000800000000819002010c080000008000012008000824000044000080000200002011000000000000c004001000000001026002003002000001000000c0100010180000810000200400000020220000000000018800402000000002019004045000001000000001001000203002010100004004000000204400000000010508002020000040020240080840000010000000000820004060080082000020040004000084000000000402100100000000200a01401211000000200000000030400040c000010200004008000400800200000000080000080420240c000100000000801021008001000000080080000c00100000a003088000001200000140040000000740080a00020040000040204200000200880010004080100010100040210080000012000000840800200002200412000100400080804082008004000002200082400000201000c0000080000000c0080000080040000640081400020008000100808200800a80000040010180000010200040200100000010800000a0100080000240100e00000010000101004201200108000080020240000020400040040040000020800000002001000006c40005000000080003020004006000000100080405800000402002808800000200004000000040021010048800090024000020020440000060004081000404028008000040014100000002000080280000008300a0000020000040000002030420000000000040014800014400048000001010000220000150240001010480000000200000004008040608200000000100a00100840081800020400000100200201002001800000a0300200000400000800000040c0820000028040001000050010140004000000008040040400140280000140600400000200000800000041804200000108200060000a0008240002020001010080040000280010000280c012000004000008000802030004000000004000c000050010280004020000020100040400500060000491800000000800001000080304400000000140400180000200201c0000004000020200040440a00080600803800001000000000000040608400000000000800300000688000a0000008000020400080881 >>> (171 * (2 * (i-28) + if side then 1 else 0))) % (2^171)

abbrev negQ := nega

def seedTest (i : ℕ) (s : Bool) :=
  diff (nega i s) (anchor i (!s) ||| 2^(tip (mate i))) = 0 ∧
  (∀ y ∈ row (anchorIndex i (!s)), (nega i s).testBit y = true →
    y ∉ row (anchorIndex i s) ∧
    cutWord (pivot i) y (tip (mate i)) = 2^i ||| 2^(anchorIndex i s)) ∧
  (∀ p ∈ par, diff (nega i s) (bitrow p) % (2^171) ≠ 0)

instance (i : ℕ) (s : Bool) : Decidable (seedTest i s) := by unfold seedTest; infer_instance

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
lemma seedTest_all : ∀ i ∈ pairs, ∀ s : Bool, seedTest i s := by decide +kernel

variable {L U : Block} {i : ℕ} {s : Bool}

lemma anchorPar (pi : i ∈ pairs) (s : Bool) : anchorIndex i s ∈ par := by
  cases s
  · exact baseP pi
  · exact own i

lemma anchorRow (pi : i ∈ pairs) (s : Bool) : bits (anchor i s) = row (anchorIndex i s) :=
  bits_row (par_rows (anchorPar pi s))

lemma anchorKept (kb : base i ∉ L) (kp : owner i ∉ L) (s : Bool) :
    anchorIndex i s ∉ L := by
  cases s
  · exact kb
  · exact kp

lemma seed_negative (pi : i ∈ pairs) (li : i ∈ L)
    (h : FullCarrier L (row (anchorIndex i s)) (row (anchorIndex i (!s)))
      (pivot i) (tip (mate i)) U) :
    bits (nega i s) ⊆ pts \ face pts U (pivot i) := by
  obtain ⟨m,test,_⟩ := seedTest_all i pi s
  have all : bits (nega i s) ⊆ bits (anchor i (!s) ||| 2^(tip (mate i))) := by
    apply sdiff_eq_empty_iff_subset.mp
    rw [← bits_diff,m]
    exact (bits_empty _).mpr rfl
  rw [bits_or,anchorRow pi] at all
  intro y hy
  refine mem_sdiff.mpr ⟨bits_sub _ hy,?_⟩
  rcases mem_union.mp (all hy) with yb|yz
  · obtain ⟨ya,w⟩ := test _ yb (bits_mem.mp hy).2
    apply h.2.2.2 y
    refine ⟨yb,ya,?_⟩
    intro k hk lk e
    have xd : pivot i ∈ pts := gp (baseP pi)
    have zd := rowSub (kids_rows (pair_kid (mateP pi))) (in_pair (mateP pi)).2
    rcases cutWord_exact xd (bits_sub _ hy) zd hk e w with rfl|rfl
    · exact (lk li).elim
    · rfl
  · have e := (bits_mem.mp yz).2
    rw [Nat.testBit_two_pow,decide_eq_true_eq] at e
    simpa [e] using h.2.2.1

lemma nega_wide (pi : i ∈ pairs) (s : Bool) (q : ℕ) (hq : q ∈ par) :
    ¬ bits (nega i s) ⊆ row q := by
  intro e
  have v : bits (diff (nega i s) (bitrow q)) = ∅ := by
    rw [bits_diff,bits_row (par_rows hq)]
    exact sdiff_eq_empty_iff_subset.mpr e
  exact (seedTest_all i pi s).2.2 _ hq ((bits_empty _).mp v)

theorem carrier_seed (pi : i ∈ pairs) (li : i ∈ L) (kb : base i ∉ L) (kp : owner i ∉ L)
    (h : FullCarrier L (row (anchorIndex i s)) (row (anchorIndex i (!s)))
      (pivot i) (tip (mate i)) U) :
    (∀ q ∈ par, ¬ U ⊆ row q) ∧
    bits (anchor i s) ⊆ face pts U (pivot i) ∧
    bits (nega i s) ⊆ pts \ face pts U (pivot i) := by
  have n := seed_negative pi li h
  refine ⟨?_,by rw [anchorRow pi];exact h.2.1,n⟩
  intro q hq sub
  by_cases x : pivot i ∈ U
  · have a := h.2.1
    rw [face,ite_eq_left x] at a
    have ap := anchorPar pi s
    have eq : anchorIndex i s = q := by
      by_contra ne
      obtain ⟨t,ta,tq,_⟩ := exclusive ap hq hq ne ne
      exact tq (sub (a ta))
    subst q
    exact h.1 _ (par_rows ap) (anchorKept kb kp s) (Subset.antisymm a sub)
  · apply nega_wide pi s q hq
    intro t ht
    apply sub
    obtain ⟨td,out⟩ := mem_sdiff.mp (n ht)
    rw [face,ite_eq_right x] at out
    exact Classical.byContradiction (fun e => out (mem_sdiff.mpr ⟨td,e⟩))

end TapeRigidity.JD04

end

/- Incidence -/
section

/- For each point list the incident rows, the possible free gap, and
   any roof covering it. The next checks verify the tables from the tape
   and the list of exceptional intersections. -/

noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04

namespace Wide

def sources (i : ℕ) : List ℕ := ([
  [0, 2, 8, 36, 58, 175],
  [1, 3, 9, 37, 59, 176],
  [2, 4, 10, 38, 60, 177],
  [3, 5, 11, 39, 61, 178],
  [4, 6, 12, 40, 62, 179],
  [5, 6, 11, 123, 145, 174, 233],
  [0, 6, 22, 134, 140, 174, 248],
  [0, 5, 13, 41, 56, 180],
  [1, 6, 7, 35, 57, 181],
  [7, 15, 23, 43, 79, 182],
  [8, 16, 24, 44, 80, 183],
  [0, 1, 23, 84, 107, 141, 249],
  [1, 2, 24, 136, 142, 169, 250],
  [9, 17, 25, 45, 81, 184],
  [2, 3, 25, 114, 115, 137, 252],
  [10, 18, 26, 46, 82, 185],
  [11, 24, 26, 110, 136, 151, 242],
  [11, 19, 27, 47, 83, 186],
  [4, 5, 27, 89, 116, 139, 254],
  [0, 9, 15, 99, 149, 168, 213],
  [1, 10, 16, 85, 100, 150, 214],
  [12, 20, 21, 48, 77, 187],
  [2, 17, 22, 129, 162, 170],
  [13, 14, 22, 42, 78, 188],
  [3, 12, 18, 102, 124, 143, 216],
  [1, 14, 16, 29, 72, 189],
  [4, 13, 19, 125, 131, 172, 217],
  [5, 7, 20, 117, 132, 147, 218],
  [2, 15, 17, 30, 73, 190],
  [6, 8, 14, 90, 92, 98, 212],
  [3, 16, 18, 31, 74, 191],
  [4, 17, 19, 32, 75, 192],
  [5, 18, 20, 33, 76, 193],
  [6, 14, 15, 118, 126, 127],
  [0, 15, 16, 112, 128, 155],
  [1, 16, 17, 101, 113, 156],
  [2, 17, 18, 86, 130, 157],
  [3, 18, 19, 87, 158, 159],
  [4, 19, 20, 103, 144, 160],
  [5, 14, 20, 98, 104, 173],
  [6, 14, 19, 34, 70, 194],
  [0, 16, 22, 100, 106, 168],
  [0, 15, 20, 28, 71, 195],
  [1, 17, 23, 85, 157, 163],
  [9, 21, 22, 50, 65, 196],
  [2, 18, 24, 102, 164, 170],
  [3, 19, 25, 109, 131, 143],
  [4, 20, 26, 132, 138, 172],
  [10, 22, 23, 51, 66, 197],
  [11, 23, 24, 52, 67, 198],
  [5, 14, 27, 111, 117, 126],
  [12, 24, 25, 53, 68, 199],
  [6, 15, 21, 99, 105, 146],
  [7, 8, 13, 92, 119, 153, 207],
  [3, 18, 23, 115, 130, 135],
  [8, 9, 10, 121, 148, 150, 208],
  [9, 10, 11, 93, 122, 123, 209],
  [13, 25, 26, 54, 69, 200],
  [7, 26, 27, 55, 63, 201],
  [8, 21, 27, 49, 64, 202],
  [0, 6, 12, 28, 124, 146, 226],
  [10, 11, 12, 94, 95, 124, 210],
  [13, 21, 26, 125, 133, 166, 243],
  [0, 1, 13, 29, 97, 140, 227],
  [1, 2, 7, 30, 141, 147, 228],
  [12, 13, 18, 97, 130, 152],
  [7, 22, 27, 111, 119, 134, 239],
  [8, 14, 23, 107, 126, 148, 203],
  [9, 15, 24, 93, 127, 164, 204],
  [2, 3, 8, 31, 120, 142, 229],
  [10, 16, 25, 94, 109, 128, 205],
  [3, 4, 26, 32, 87, 166, 253],
  [11, 12, 17, 96, 101, 151],
  [5, 6, 11, 33, 146, 151, 233],
  [12, 25, 27, 96, 109, 167],
  [13, 19, 21, 105, 153, 159, 206],
  [5, 6, 21, 34, 89, 161, 247],
  [7, 8, 13, 35, 97, 148, 207],
  [2, 14, 22, 106, 142, 154, 220],
  [3, 15, 23, 87, 99, 163, 221],
  [7, 8, 9, 36, 93, 147, 251],
  [8, 9, 10, 37, 92, 94, 208],
  [4, 16, 24, 136, 144, 156, 222],
  [5, 17, 25, 129, 137, 173, 223],
  [9, 10, 11, 38, 149, 151, 209],
  [10, 11, 12, 39, 150, 152, 210],
  [11, 12, 13, 40, 123, 153, 211],
  [6, 18, 26, 102, 110, 118, 224],
  [7, 12, 13, 41, 91, 124, 255],
  [0, 19, 27, 84, 103, 139, 225],
  [6, 8, 14, 42, 120, 174, 212],
  [0, 9, 15, 43, 84, 121, 213],
  [1, 10, 16, 44, 122, 141, 214],
  [1, 20, 21, 105, 113, 132, 219],
  [1, 20, 21, 104, 141, 161, 219],
  [2, 11, 17, 45, 95, 142, 215],
  [3, 12, 18, 46, 96, 171, 216],
  [2, 14, 22, 86, 98, 134, 220],
  [4, 13, 19, 47, 97, 116, 217],
  [3, 15, 23, 107, 155, 171, 221],
  [4, 16, 24, 100, 116, 164, 222],
  [5, 7, 20, 48, 89, 119, 218],
  [5, 17, 25, 89, 109, 157, 223],
  [1, 20, 21, 49, 85, 160, 219],
  [2, 14, 22, 50, 114, 126, 220],
  [3, 15, 23, 51, 127, 143, 221],
  [6, 18, 26, 90, 138, 158, 224],
  [0, 19, 27, 111, 112, 131, 225],
  [4, 16, 24, 52, 128, 172, 222],
  [5, 17, 25, 53, 101, 117, 223],
  [6, 18, 26, 54, 130, 174, 224],
  [0, 19, 27, 55, 159, 168, 225],
  [0, 6, 12, 56, 90, 152, 226],
  [0, 1, 13, 57, 125, 168, 227],
  [0, 15, 27, 127, 140, 167],
  [1, 2, 7, 58, 85, 119, 228],
  [2, 3, 8, 59, 148, 170, 229],
  [15, 16, 21, 100, 127, 161],
  [2, 8, 17, 92, 101, 114, 230],
  [3, 4, 9, 60, 121, 143, 231],
  [4, 5, 10, 61, 122, 172, 232],
  [3, 4, 26, 88, 110, 171, 253],
  [4, 19, 24, 88, 108, 159],
  [5, 6, 11, 62, 95, 117, 233],
  [7, 19, 20, 63, 104, 131, 234],
  [5, 20, 25, 145, 160, 165],
  [8, 14, 20, 64, 132, 154, 235],
  [9, 14, 15, 65, 154, 155, 236],
  [10, 15, 16, 66, 99, 156, 237],
  [11, 16, 17, 67, 100, 129, 238],
  [12, 17, 18, 68, 129, 158],
  [6, 14, 26, 146, 154, 166],
  [7, 22, 27, 139, 147, 162, 239],
  [13, 18, 19, 69, 102, 103],
  [5, 14, 27, 70, 145, 167],
  [8, 21, 23, 92, 105, 135, 246],
  [6, 15, 21, 71, 133, 174],
  [0, 16, 22, 72, 84, 162],
  [1, 17, 23, 73, 135, 169],
  [2, 18, 24, 74, 108, 114],
  [3, 19, 25, 75, 165, 171],
  [9, 22, 24, 106, 108, 121, 240],
  [10, 23, 25, 122, 163, 165, 241],
  [11, 24, 26, 95, 138, 164, 242],
  [12, 25, 27, 111, 137, 152],
  [13, 21, 26, 97, 138, 161, 243],
  [7, 20, 22, 91, 106, 160, 244],
  [11, 20, 26, 76, 123, 166, 245],
  [8, 21, 23, 120, 161, 163, 246],
  [5, 6, 21, 77, 118, 173, 247],
  [0, 6, 22, 78, 112, 118, 248],
  [0, 1, 23, 79, 112, 113, 249],
  [1, 2, 24, 80, 86, 113, 250],
  [7, 8, 9, 91, 120, 149, 251],
  [2, 3, 25, 81, 86, 87, 252],
  [3, 4, 26, 82, 115, 116, 253],
  [14, 20, 26, 110, 126, 160],
  [14, 15, 27, 98, 99, 139],
  [4, 5, 27, 83, 144, 173, 254],
  [7, 12, 13, 96, 125, 147, 255],
  [1, 7, 27, 91, 167, 169, 256],
  [3, 9, 22, 93, 162, 171, 257],
  [1, 16, 21, 128, 133, 169],
  [12, 25, 27, 124, 139, 165],
  [16, 17, 22, 128, 134, 157],
  [17, 18, 23, 101, 102, 107],
  [3, 9, 22, 115, 134, 149, 257],
  [4, 10, 23, 88, 135, 150, 258],
  [18, 19, 24, 130, 131, 136],
  [4, 10, 23, 94, 107, 144, 258],
  [19, 20, 25, 132, 137, 159]
  ] : List (List ℕ)).getD i []

def cornerBody (i : ℕ) : List ℕ := ([
  [9, 11, 23, 25, 33, 39, 40, 43, 48, 49, 50, 54, 67, 78, 79, 97, 99, 104, 105, 127, 131, 134, 138, 142, 151, 156, 157, 165, 167, 169],
  [9, 10, 12, 16, 28, 33, 34, 42, 45, 49, 51, 52, 68, 79, 82, 99, 100, 105, 108, 114, 117, 122, 128, 136, 139, 143, 152, 157, 168],
  [10, 13, 14, 25, 30, 34, 35, 41, 46, 51, 57, 70, 74, 82, 83, 100, 102, 108, 109, 117, 125, 129, 137, 140, 144, 154, 162, 163, 164, 170],
  [17, 21, 31, 37, 38, 40, 44, 46, 52, 59, 75, 76, 89, 93, 94, 103, 107, 111, 117, 122, 124, 135, 136, 140, 148, 149, 162, 168, 170],
  [0, 7, 10, 23, 26, 29, 53, 55, 57, 59, 62, 63, 65, 67, 69, 75, 77, 81, 86, 90, 98, 113, 116, 118, 126, 133, 135, 145, 148],
  [0, 2, 10, 15, 20, 29, 48, 53, 55, 59, 61, 67, 69, 70, 77, 81, 85, 90, 92, 116, 118, 120, 126, 128, 135, 142, 148, 167, 169],
  [1, 3, 5, 13, 16, 17, 19, 44, 49, 56, 68, 72, 73, 80, 84, 86, 91, 95, 119, 123, 127, 129, 141, 143, 147, 153, 161, 166],
  [2, 4, 15, 20, 21, 24, 48, 51, 55, 60, 61, 65, 70, 74, 81, 85, 88, 92, 96, 112, 120, 128, 130, 142, 144, 159, 163, 167, 169],
  [3, 5, 7, 16, 17, 23, 26, 49, 53, 56, 57, 62, 63, 73, 75, 77, 84, 86, 95, 98, 113, 123, 129, 133, 143, 145, 147],
  [0, 4, 5, 6, 8, 10, 29, 52, 53, 55, 59, 60, 69, 73, 76, 77, 80, 81, 87, 90, 106, 110, 112, 116, 118, 123, 135, 136, 148, 149, 150, 153],
  [0, 1, 6, 7, 11, 13, 19, 41, 44, 55, 56, 60, 63, 80, 81, 84, 89, 91, 107, 111, 112, 113, 119, 137, 141, 150, 151, 153, 161, 166],
  [1, 2, 8, 11, 12, 15, 20, 43, 48, 55, 56, 61, 63, 64, 81, 84, 85, 92, 93, 94, 103, 113, 115, 120, 138, 142, 151, 152, 160, 167, 169],
  [0, 2, 3, 5, 12, 14, 16, 17, 45, 49, 56, 61, 64, 69, 73, 78, 84, 85, 86, 95, 97, 104, 115, 116, 123, 139, 143, 147, 152, 154],
  [1, 3, 4, 14, 21, 24, 46, 51, 60, 61, 69, 71, 72, 74, 79, 85, 86, 88, 96, 99, 105, 112, 116, 119, 121, 140, 144, 154, 155, 159, 161, 163, 166],
  [2, 4, 7, 18, 23, 26, 47, 53, 57, 62, 63, 65, 71, 77, 82, 86, 88, 98, 100, 108, 113, 119, 120, 121, 145, 155, 158, 159, 167, 169],
  [3, 5, 7, 8, 9, 18, 27, 50, 53, 58, 64, 66, 73, 76, 77, 80, 83, 88, 101, 102, 109, 115, 120, 123, 132, 134, 149, 153, 158, 159, 160],
  [1, 8, 11, 12, 20, 25, 27, 32, 35, 38, 39, 42, 43, 47, 63, 64, 92, 93, 94, 101, 103, 113, 115, 124, 125, 126, 138, 146, 147, 151, 152, 156, 160, 170],
  [0, 2, 12, 14, 25, 28, 29, 33, 36, 39, 40, 45, 50, 64, 67, 69, 78, 90, 95, 97, 104, 115, 116, 118, 126, 127, 131, 134, 139, 152, 154, 156, 157],
  [1, 3, 14, 19, 24, 28, 30, 33, 34, 37, 42, 46, 52, 68, 69, 71, 79, 91, 96, 99, 105, 114, 116, 117, 119, 121, 127, 128, 136, 140, 154, 155, 157, 161, 166],
  [2, 4, 18, 20, 25, 26, 30, 31, 34, 35, 38, 41, 47, 70, 71, 82, 92, 98, 100, 108, 117, 119, 120, 121, 128, 129, 137, 155, 158, 162, 164, 167, 169],
  [3, 5, 7, 18, 22, 27, 28, 31, 32, 35, 36, 39, 43, 50, 72, 73, 76, 83, 95, 101, 102, 109, 118, 120, 123, 129, 130, 134, 138, 149, 158, 164, 165],
  [4, 5, 6, 8, 24, 29, 30, 32, 33, 36, 37, 40, 45, 52, 54, 60, 65, 73, 76, 87, 90, 96, 106, 110, 112, 123, 130, 133, 136, 139, 149, 150, 165, 168],
  [0, 6, 7, 11, 19, 26, 31, 34, 37, 38, 40, 41, 42, 46, 60, 63, 75, 89, 91, 98, 107, 111, 112, 113, 122, 124, 133, 137, 140, 150, 151, 168, 170],
  [0, 7, 11, 19, 21, 24, 34, 41, 42, 51, 60, 61, 63, 65, 72, 74, 85, 86, 88, 89, 91, 96, 107, 111, 112, 113, 114, 130, 137, 144, 151, 159, 163],
  [1, 8, 12, 20, 23, 25, 26, 35, 43, 53, 57, 62, 63, 64, 65, 75, 77, 86, 88, 92, 93, 94, 98, 103, 113, 115, 133, 138, 145, 152, 159, 160, 162],
  [0, 2, 9, 14, 22, 27, 28, 36, 45, 53, 58, 64, 66, 69, 77, 78, 80, 88, 95, 97, 101, 104, 115, 116, 118, 124, 132, 139, 146, 153, 154, 159],
  [1, 3, 10, 24, 29, 30, 37, 46, 53, 54, 55, 59, 67, 69, 71, 77, 79, 80, 81, 90, 96, 99, 105, 116, 119, 121, 126, 135, 140, 148, 153, 155, 161, 166],
  [10, 13, 29, 31, 35, 43, 53, 55, 59, 67, 72, 77, 80, 81, 83, 90, 102, 109, 118, 126, 129, 130, 135, 138, 148, 153, 164, 165],
  [2, 4, 13, 18, 19, 26, 31, 38, 44, 47, 55, 56, 68, 80, 81, 82, 84, 91, 98, 100, 108, 119, 120, 122, 127, 141, 153, 158, 167, 169],
  [3, 5, 7, 15, 20, 27, 32, 39, 48, 50, 55, 56, 61, 70, 73, 76, 81, 83, 84, 85, 92, 101, 102, 109, 120, 123, 125, 128, 134, 142, 149],
  [4, 5, 6, 8, 16, 17, 29, 33, 40, 49, 52, 56, 60, 61, 72, 73, 84, 85, 86, 87, 90, 95, 106, 110, 112, 123, 129, 131, 136, 143, 147, 150],
  [8, 9, 17, 26, 31, 37, 40, 46, 53, 58, 64, 66, 75, 77, 80, 88, 89, 98, 107, 111, 115, 122, 124, 132, 133, 140, 153, 159, 160, 168],
  [0, 10, 21, 27, 32, 38, 42, 47, 53, 55, 59, 69, 77, 80, 81, 93, 94, 101, 103, 116, 118, 124, 125, 126, 135, 146, 147, 148, 153, 170],
  [1, 13, 23, 25, 29, 39, 40, 44, 50, 55, 56, 67, 78, 80, 81, 84, 90, 97, 104, 119, 126, 127, 131, 134, 141, 153, 156, 161, 166],
  [2, 9, 15, 19, 28, 33, 42, 48, 52, 55, 56, 61, 68, 79, 81, 84, 85, 91, 99, 105, 114, 120, 127, 128, 136, 142, 157, 167, 169],
  [3, 5, 10, 16, 17, 20, 25, 30, 34, 41, 49, 56, 61, 70, 73, 82, 84, 85, 86, 92, 100, 108, 117, 123, 128, 129, 137, 143, 147, 162],
  [6, 17, 18, 22, 23, 41, 44, 48, 50, 59, 66, 74, 78, 89, 97, 104, 107, 111, 114, 132, 134, 137, 141, 144, 150, 157, 158, 161, 163, 164, 166],
  [6, 10, 12, 16, 22, 23, 41, 45, 48, 49, 51, 66, 78, 82, 97, 100, 104, 108, 122, 132, 137, 139, 141, 143, 146, 150, 152, 164, 168],
  [9, 11, 13, 14, 43, 46, 49, 51, 54, 57, 67, 74, 79, 83, 99, 102, 105, 109, 125, 135, 138, 140, 142, 144, 148, 151, 154, 163, 165, 170],
  [10, 12, 15, 16, 45, 47, 51, 57, 58, 62, 68, 71, 82, 87, 100, 106, 108, 110, 121, 122, 131, 139, 141, 143, 145, 152, 155, 156, 168],
  [15, 16, 21, 44, 47, 52, 58, 59, 62, 71, 76, 87, 93, 94, 103, 106, 110, 117, 121, 131, 135, 136, 143, 145, 147, 148, 149, 155, 156, 162],
  [6, 21, 22, 23, 32, 38, 39, 41, 42, 44, 47, 48, 78, 93, 94, 97, 103, 104, 125, 126, 137, 141, 146, 147, 150, 156, 161, 164, 166, 170],
  [3, 5, 17, 21, 27, 32, 38, 39, 42, 49, 56, 61, 72, 73, 84, 85, 86, 93, 94, 95, 101, 103, 123, 124, 125, 126, 129, 146, 147, 170],
  [9, 11, 21, 43, 44, 48, 49, 52, 54, 62, 75, 76, 79, 93, 94, 99, 103, 105, 117, 135, 136, 138, 142, 145, 148, 149, 151, 162, 165, 167, 169],
  [3, 7, 18, 21, 27, 32, 39, 44, 50, 59, 62, 75, 76, 83, 93, 94, 101, 102, 103, 109, 117, 120, 125, 134, 135, 145, 148, 149, 158, 162],
  [4, 5, 6, 8, 22, 23, 29, 33, 40, 44, 48, 52, 66, 73, 76, 78, 87, 90, 97, 104, 106, 110, 123, 131, 132, 136, 141, 146, 149, 150, 161, 164, 166],
  [0, 6, 7, 9, 11, 19, 34, 41, 42, 48, 49, 54, 60, 67, 79, 89, 91, 99, 105, 107, 111, 112, 114, 135, 137, 142, 148, 150, 151, 165, 167, 169],
  [1, 8, 10, 11, 12, 16, 20, 25, 35, 43, 49, 51, 63, 68, 82, 92, 93, 94, 100, 103, 108, 113, 122, 138, 141, 143, 151, 152, 160, 162, 168],
  [1, 8, 9, 13, 19, 27, 44, 56, 58, 64, 66, 68, 80, 84, 88, 91, 101, 115, 119, 124, 127, 132, 141, 146, 153, 159, 160, 161, 166],
  [0, 2, 12, 13, 14, 22, 28, 36, 45, 51, 57, 64, 70, 74, 78, 83, 95, 97, 102, 104, 109, 115, 118, 125, 139, 142, 144, 152, 154, 163, 170],
  [1, 3, 14, 15, 16, 24, 30, 37, 46, 54, 57, 58, 62, 69, 71, 79, 87, 96, 99, 105, 106, 110, 116, 121, 131, 140, 143, 145, 147, 154, 155, 156, 161, 166],
  [2, 4, 17, 18, 26, 31, 38, 47, 58, 59, 66, 71, 74, 82, 89, 98, 100, 107, 108, 111, 114, 119, 121, 122, 132, 144, 155, 157, 158, 160, 163, 167, 169],
  [4, 8, 9, 21, 24, 27, 51, 58, 60, 61, 64, 66, 72, 74, 80, 85, 88, 96, 101, 112, 115, 124, 130, 132, 144, 146, 153, 159, 160, 163],
  [1, 11, 12, 17, 18, 20, 25, 35, 43, 50, 59, 63, 74, 89, 92, 93, 94, 103, 107, 111, 113, 114, 134, 138, 144, 151, 152, 157, 158, 160, 162, 163],
  [3, 6, 14, 22, 23, 24, 30, 37, 41, 46, 48, 54, 66, 69, 71, 78, 79, 96, 97, 99, 104, 105, 116, 121, 132, 137, 140, 146, 150, 154, 155, 161, 164, 166],
  [4, 9, 11, 18, 26, 31, 38, 43, 47, 49, 54, 67, 71, 79, 82, 98, 99, 100, 105, 108, 119, 121, 122, 135, 138, 148, 151, 155, 158, 165, 167, 169]
  ] : List (List ℕ)).getD i []

def cornerTouches (i : ℕ) : List ℕ := ([
  [8, 14, 23],
  [9, 15, 24],
  [10, 16, 25],
  [13, 19, 21],
  [7, 8, 13],
  [8, 9, 10],
  [9, 10, 11],
  [10, 11, 12],
  [11, 12, 13],
  [6, 8, 14],
  [0, 9, 15],
  [1, 10, 16],
  [2, 11, 17],
  [3, 12, 18],
  [4, 13, 19],
  [5, 7, 20],
  [1, 20, 21],
  [2, 14, 22],
  [3, 15, 23],
  [4, 16, 24],
  [5, 17, 25],
  [6, 18, 26],
  [0, 19, 27],
  [0, 6, 12],
  [0, 1, 13],
  [1, 2, 7],
  [2, 3, 8],
  [2, 8, 17],
  [3, 4, 9],
  [4, 5, 10],
  [5, 6, 11],
  [7, 19, 20],
  [8, 14, 20],
  [9, 14, 15],
  [10, 15, 16],
  [11, 16, 17],
  [7, 22, 27],
  [9, 22, 24],
  [10, 23, 25],
  [11, 24, 26],
  [13, 21, 26],
  [7, 20, 22],
  [11, 20, 26],
  [8, 21, 23],
  [5, 6, 21],
  [0, 6, 22],
  [0, 1, 23],
  [1, 2, 24],
  [7, 8, 9],
  [2, 3, 25],
  [3, 4, 26],
  [4, 5, 27],
  [7, 12, 13],
  [1, 7, 27],
  [3, 9, 22],
  [4, 10, 23]
  ] : List (List ℕ)).getD i []

def cornerOrigin (i : ℕ) : List ℕ := ([
  [67],
  [68],
  [70],
  [75],
  [53, 77],
  [55, 81],
  [56, 84],
  [61, 85],
  [86],
  [29, 90],
  [19, 91],
  [20, 92],
  [95],
  [24, 96],
  [26, 98],
  [27, 101],
  [93, 94, 103],
  [78, 97, 104],
  [79, 99, 105],
  [82, 100, 108],
  [83, 102, 109],
  [87, 106, 110],
  [89, 107, 111],
  [60, 112],
  [63, 113],
  [64, 115],
  [69, 116],
  [118],
  [119],
  [120],
  [5, 73, 123],
  [124],
  [126],
  [127],
  [128],
  [129],
  [66, 132],
  [141],
  [142],
  [16, 143],
  [62, 145],
  [146],
  [147],
  [135, 148],
  [76, 149],
  [6, 150],
  [11, 151],
  [12, 152],
  [80, 153],
  [14, 154],
  [71, 121, 155],
  [18, 158],
  [88, 159],
  [160],
  [161, 166],
  [167, 169]
  ] : List (List ℕ)).getD i []


set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
lemma checkRows : ∀ i ∈ rows, ∀ x ∈ row i, i ∈ sources x := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
lemma checkGaps : ∀ p ∈ par, (175 + p) ∈ sources (gap p) := by decide +kernel

def checkCorner (i : ℕ) (e : ℕ × ℕ) : Bool :=
  (bitmap (cornerOrigin i) == e.1) && (bitmap (cornerBody i) == e.2) &&
  (cornerOrigin i).all (fun x => (sources x).contains (203+i) &&
    (cornerTouches i).all (fun p => decide (p < 28) && (bitrow p).testBit x))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
lemma checkCorners : corners.zipIdx.all (fun e => checkCorner e.2 e.1) = true := by
  decide +kernel

def targets (i : ℕ) : List ℕ :=
  if i < 175 then entries i
  else if i < 203 then [gap (i-175)] else cornerBody (i-203)

def total : ℕ := 2^24129 - 1

def invert (w : ℕ) : ℕ := total ^^^ w

def join (A : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: t => A x ||| join A t

def live (M : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i < 28 then invert (M i)
  else if i < 175 then M (owner i)
  else if i < 203 then M (i-175)
  else invert (join M (cornerTouches (i-203)))

def spread (a : ℕ) (x : ℕ) := if a.testBit x then total else 0

def allowed (M V : ℕ → ℕ) (i : ℕ) :=
  live M i &&& invert (join V (targets i))

def rejected (M V : ℕ → ℕ) (x : ℕ) :=
  invert (join (allowed M V) (sources x))

def clash (A : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: t => (A x &&& join A t) ||| clash A t

def ordinary (F : ℕ → ℕ) (i : ℕ) := if i < 175 then F i else 0

def compel (M : ℕ → ℕ) (a : ℕ) (V : ℕ → ℕ) (i : ℕ) : ℕ :=
  allowed M (spread a) i &&&
    join (fun x => rejected M V x &&& invert (clash (allowed M (spread a)) (sources x))) (entries i)

def step (M : ℕ → ℕ) (a : ℕ) (V : ℕ → ℕ) (x : ℕ) :=
  rejected M V x ||| join (ordinary (compel M a V)) (sources x)

def pass (M : ℕ → ℕ) (a b : ℕ) : ℕ → ℕ → ℕ
  | 0 => spread b
  | n+1 => step M a (pass M a b n)

def errors (M V : ℕ → ℕ) :=
  join (fun x => clash (ordinary (allowed M V)) (sources x)) (List.range 171) |||
  join (fun j => allowed M V (203+j)) (List.range 56)

def risk (M : ℕ → ℕ) (i : ℕ) (s : Bool) :=
  errors M (pass M (anchor i s) (nega i s) 4)

end Wide

end TapeRigidity.JD04
end

end

/- Lanes -/
section

open Finset BalancedCuts

namespace TapeRigidity.JD04.Wide

/-- Colexicographic incidence in one layer. In each successive range the
    sets omitting the last element come first, followed by all sets formed
    by adjoining the last element to one set from the preceding layer. -/
def layer (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _+1, 0 => 0
  | n+1, m+1 => layer p n (m+1) |||
      ((if p = n then 2^(n.choose m) - 1 else layer p n m) <<< n.choose (m+1))

lemma layer_zero (p n : ℕ) : layer p n 0 = 0 := by cases n <;> rfl

lemma layer_out (p n m k : ℕ) (h : n.choose m ≤ k) : (layer p n m).testBit k = false := by
  induction n generalizing m k with
  | zero => simp [layer]
  | succ n ih =>
    cases m with
    | zero => simp [layer]
    | succ m =>
      rw [Nat.choose_succ_succ] at h
      change n.choose m + n.choose (m+1) ≤ k at h
      rw [layer,Nat.testBit_or,ih _ _ (by omega),Bool.false_or,Nat.testBit_shiftLeft]
      split
      · rw [Nat.testBit_two_pow_sub_one,decide_eq_false (show ¬ k - n.choose (m+1) < n.choose m by omega),Bool.and_false]
      · rw [ih _ _ (by omega),Bool.and_false]

lemma layer_index (n m : ℕ) (K : Block) (sub : K ⊆ range n) (hc : K.card = m) :
    ∃ k < n.choose m, ∀ p : ℕ, (layer p n m).testBit k = true ↔ p ∈ K := by
  induction n generalizing m K with
  | zero =>
    have h : K = ∅ := eq_empty_of_forall_notMem (fun p hp => by simpa using sub hp)
    subst K
    simp only [card_empty] at hc
    subst m
    exact ⟨0,by decide,by simp [layer]⟩
  | succ n ih =>
    cases m with
    | zero =>
      have e := card_eq_zero.mp hc
      subst K
      exact ⟨0,by simp,by simp [layer]⟩
    | succ m =>
      by_cases hn : n ∈ K
      · have old : K.erase n ⊆ range n := by
          intro p hp
          obtain ⟨pn,pk⟩ := mem_erase.mp hp
          exact mem_range.mpr (by have := mem_range.mp (sub pk); omega)
        have c : (K.erase n).card = m := by rw [card_erase_of_mem hn,hc];omega
        obtain ⟨k,hk,test⟩ := ih m _ old c
        refine ⟨k + n.choose (m+1),by rw [Nat.choose_succ_succ];exact Nat.add_lt_add_right hk _,?_⟩
        intro p
        rw [layer,Nat.testBit_or,layer_out _ _ _ _ (by omega),Bool.false_or,Nat.testBit_shiftLeft,
          decide_eq_true (by omega),Bool.true_and,Nat.add_sub_cancel]
        by_cases e : p = n
        · subst p
          simp [Nat.testBit_two_pow_sub_one,hk,hn]
        · rw [ite_eq_right e,test,mem_erase,and_iff_right e]
      · have old : K ⊆ range n := by
          intro p hp
          have pn : p ≠ n := fun e => hn (e ▸ hp)
          exact mem_range.mpr (by have := mem_range.mp (sub hp);omega)
        obtain ⟨k,hk,test⟩ := ih (m+1) K old hc
        refine ⟨k,by rw [Nat.choose_succ_succ];exact Nat.lt_of_lt_of_le hk (Nat.le_add_left _ _),?_⟩
        intro p
        rw [layer,Nat.testBit_or,Nat.testBit_shiftLeft,decide_eq_false (by omega),Bool.false_and,
          Bool.or_false,test]

/-- All 24,129 masks of two, three or four missing parent indices. -/
def missing (p : ℕ) :=
  layer p 28 2 ||| (layer p 28 3 <<< 378) ||| (layer p 28 4 <<< 3654)

private lemma n2 : Nat.choose 28 2 = 378 := by decide +kernel
private lemma n3 : Nat.choose 28 3 = 3276 := by decide +kernel
private lemma n4 : Nat.choose 28 4 = 20475 := by decide +kernel

theorem lane_index {K : Block} (sub : K ⊆ par) (lo : 2 ≤ K.card) (hi : K.card ≤ 4) :
    ∃ k : ℕ, k < 24129 ∧ (∀ p ∈ par, (missing p).testBit k = true ↔ p ∈ K) ∧
      (K.card = 2 ↔ k < 378) ∧ (K.card = 3 ↔ 378 ≤ k ∧ k < 3654) ∧
      (K.card = 4 ↔ 3654 ≤ k) := by
  rcases show K.card = 2 ∨ K.card = 3 ∨ K.card = 4 by omega with e|e|e
  · obtain ⟨k,hk,h⟩ := layer_index 28 2 K sub e
    rw [n2] at hk
    refine ⟨k,by omega,?_,by omega,by omega,by omega⟩
    intro p _
    rw [missing,Nat.testBit_or,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftLeft,
      decide_eq_false (show ¬ k ≥ 378 by omega),decide_eq_false (show ¬ k ≥ 3654 by omega),
      Bool.false_and,Bool.false_and,Bool.or_false,Bool.or_false,h]
  · obtain ⟨k,hk,h⟩ := layer_index 28 3 K sub e
    rw [n3] at hk
    refine ⟨k+378,by omega,?_,by omega,by omega,by omega⟩
    intro p _
    rw [missing,Nat.testBit_or,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftLeft,
      layer_out p 28 2 _ (by rw [n2];omega),Bool.false_or,decide_eq_true (by omega),Bool.true_and,
      decide_eq_false (by omega),Bool.false_and,Bool.or_false,Nat.add_sub_cancel,h]
  · obtain ⟨k,hk,h⟩ := layer_index 28 4 K sub e
    rw [n4] at hk
    refine ⟨k+3654,by omega,?_,by omega,by omega,by omega⟩
    intro p _
    rw [missing,Nat.testBit_or,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftLeft,
      layer_out p 28 2 _ (by rw [n2];omega),Bool.false_or,
      layer_out p 28 3 _ (by rw [n3];omega),Bool.and_false,Bool.false_or,
      decide_eq_true (by omega),Bool.true_and,Nat.add_sub_cancel,h]

end TapeRigidity.JD04.Wide

end

/- TestLanes -/
section

/- A bit position represents one fixed set of two to four missing parents.
   All the masks in a propagation step are read at that same position. -/

noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04

namespace Wide
variable {f : ℕ → ℕ} {L K J U V : Block} {H : Family} {p q r i j k x y t : ℕ}


structure Lane (L : Block) (k : ℕ) : Prop where
  small : k < 24129
  code : ∀ p ∈ par, (missing p).testBit k = true ↔ p ∈ par ∩ L

lemma indexOf (lo : 2 ≤ (par ∩ L).card) (hi : (par ∩ L).card ≤ 4) :
    ∃ k, Lane L k ∧ ((par ∩ L).card = 2 ↔ k < 378) ∧
      ((par ∩ L).card = 3 ↔ 378 ≤ k ∧ k < 3654) ∧
      ((par ∩ L).card = 4 ↔ 3654 ≤ k) := by
  obtain ⟨k,h,m,e⟩ := lane_index inter_subset_left lo hi
  exact ⟨k,⟨h,m⟩,e⟩

lemma joinAt {V : ℕ → ℕ} {l : List ℕ} : (join V l).testBit k = true ↔
    ∃ i ∈ l, (V i).testBit k = true := by
  induction l with
  | nil => simp [join]
  | cons i l ih => simp [join,Nat.testBit_or,ih]

lemma clashAt {F : ℕ → ℕ} {l : List ℕ} (a : i ∈ l) (b : j ∈ l) (n : i ≠ j)
    (ea : (F i).testBit k = true) (eb : (F j).testBit k = true) :
    (clash F l).testBit k = true := by
  induction l with
  | nil => simp at a
  | cons u l ih =>
    rw [clash,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Bool.and_eq_true,joinAt]
    rcases List.mem_cons.mp a with rfl|aa
    · exact .inl ⟨ea,j,(List.mem_cons.mp b).resolve_left (Ne.symm n),eb⟩
    rcases List.mem_cons.mp b with rfl|bb
    · exact .inl ⟨eb,i,aa,ea⟩
    · exact .inr (ih aa bb)

lemma Lane.neg (h : Lane L k) (n : ℕ) :
    (invert n).testBit k = true ↔ ¬ (n.testBit k = true) := by
  rw [invert,Nat.testBit_xor,total,Nat.testBit_two_pow_sub_one,decide_eq_true h.small]
  cases n.testBit k <;> decide

lemma Lane.positive (h : Lane L k) (a x : ℕ) :
    (spread a x).testBit k = true ↔ a.testBit x = true := by
  by_cases e : a.testBit x = true
  · rw [spread,ite_eq_left e,total,Nat.testBit_two_pow_sub_one,decide_eq_true h.small]
    simp only [e]
  · rw [spread,ite_eq_right e]
    simp [e]

lemma Lane.live (h : Lane L k) (i : ℕ) (gi : i ∈ rows) :
    (Wide.live missing i).testBit k = true ↔ i ∈ carrierRows L := by
  rw [Wide.live,mem_carrierRows]
  split
  next e =>
    have hp : i ∈ par := mem_range.mpr e
    have nk : i ∉ kids := fun a => e.not_ge (mem_Ico.mp a).1
    simp [h.neg,h.code i hp,hp,nk]
  next e =>
    have hp : i ∉ par := fun a => e (mem_range.mp a)
    have hc : i ∈ kids := mem_Ico.mpr ⟨le_of_not_gt e,mem_range.mp gi⟩
    rw [ite_eq_left (show i < 175 from mem_range.mp gi)]
    simp [h.code _ (own i),hp,hc,own i]

lemma row_targets (h : i ∈ rows) : (targets i).toFinset = row i := by
  rw [targets,ite_eq_left (show i < 175 from mem_range.mp h)]
  rfl

lemma gap_targets (h : p ∈ par) : targets (175+p) = [gap p] := by
  have a : p < 28 := mem_range.mp h
  rw [targets,ite_eq_right (by omega),ite_eq_left (by omega),Nat.add_sub_cancel_left]

lemma Lane.liveGap (h : Lane L k) (hp : p ∈ par) :
    (Wide.live missing (175+p)).testBit k = true ↔ p ∈ par ∩ L := by
  have a : p < 28 := mem_range.mp hp
  rw [Wide.live,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),Nat.add_sub_cancel_left]
  exact h.code p hp

lemma hasCorner {e : ℕ × ℕ} (m : e ∈ corners) :
    ∃ j < 56, bitmap (cornerOrigin j) = e.1 ∧ bitmap (cornerBody j) = e.2 ∧
      ∀ t ∈ cornerOrigin j, 203+j ∈ sources t ∧
        ∀ p ∈ cornerTouches j, p ∈ par ∧ t ∈ row p := by
  obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp m
  have h : (e,j) ∈ corners.zipIdx := by
    apply List.mem_iff_getElem.mpr
    exact ⟨j,by simpa using hj,by simp [eq]⟩
  have a := List.all_eq_true.mp checkCorners _ h
  simp only [checkCorner,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.contains_iff_mem,
    decide_eq_true_eq] at a
  refine ⟨j,hj,a.1.1,a.1.2,?_⟩
  intro t ht
  obtain ⟨s,u⟩ := a.2 t ht
  exact ⟨s,fun p hp => ⟨mem_range.mpr (u p hp).1,asRow.mpr (u p hp).2⟩⟩

end Wide

end TapeRigidity.JD04
end

end

/- FourHybrid -/
section

/- A clean base with two uncovered residual points splits a child
   through each. Either point determines the host. In particular,
   no arm at a damaged parent can use either point as its address. -/

noncomputable section
open Finset BalancedCuts
open scoped Classical
namespace TapeRigidity.JD04.FourHybrid

variable {f : ℕ → ℕ} {L U V T : Block} {H : Family} {i j p q x y : ℕ}

def slots (p : ℕ) : Block := {pivot (p+28),pivot (p+56)}

def SplitAt (H : Family) (q y : ℕ) (U : Block) :=
  Local q U ∧ ∃ j ∈ below q, row j ∈ H ∧ U ∩ row j = {y} ∧ ¬ U ⊆ row j

structure PairAt (L : Block) (H : Family) (p : ℕ) (U : Block) : Prop where
  host : p ∈ clean L
  two : (slots p).card = 2
  gaps : slots p ⊆ (par ∩ L).image gap
  split : ∀ y ∈ slots p, SplitAt H p y U
  readPair : ∀ d : Signal, Guard L (below p) d → (∑ x ∈ U, d x) = ∑ y ∈ slots p, d y

def BrightAt (L : Block) (H : Family) (y : ℕ) (U : Block) :=
  ManySigned.At L H y U ∨ ∃ p, PairAt L H p U ∧ y ∈ slots p

lemma hostEq (g : State f L H) (u : U ∈ H) (v : V ∈ H)
    (a : SplitAt H p y U) (b : SplitAt H q y V) : p = q := by
  obtain ⟨lu,i,hi,ri,iu,ui⟩ := a
  obtain ⟨lv,j,hj,rj,jv,vj⟩ := b
  obtain ⟨yu,yi⟩ := weak_at_point iu
  obtain ⟨yv,yj⟩ := weak_at_point jv
  exact weak_owner_eq g.dom g.free u v lu lv hi hj ri rj yi yj yu yv ui vj
    (weak_split_at hi iu) (weak_split_at hj jv)

lemma exclusion (g : State f L H) (u : U ∈ H) (v : V ∈ H)
    (a : PairAt L H p U) (h : y ∈ slots p) (b : ManySigned.At L H y V) : False := by
  obtain ⟨i,_,sl,_,lv,_,_,e⟩ := b
  have eq := hostEq g v u (p := owner i) ⟨lv,e⟩ (a.split _ h)
  exact untouched a.host eq sl.1

lemma pairSame (g : State f L H) (u : U ∈ H) (v : V ∈ H)
    (a : PairAt L H p U) (hy : y ∈ slots p) (b : PairAt L H q V) (ky : y ∈ slots q) :
    SameReading L U V := by
  have eq := hostEq g u v (a.split _ hy) (b.split _ ky)
  subst q
  have hp := clean_sub a.host
  exact ⟨below p,filter_subset _ _,(sizes.2.2 _ hp).trans (by decide),
    (toll_below hp).trans (by decide),fun d gd => (a.readPair d gd).trans (b.readPair d gd).symm⟩

lemma brightSame (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (hy : y ∈ (par ∩ L).image gap) (u : U ∈ H) (v : V ∈ H)
    (a : BrightAt L H y U) (b : BrightAt L H y V) : SameReading L U V := by
  rcases a with a|⟨p,a,h⟩ <;> rcases b with b|⟨q,b,k⟩
  · obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    exact ManySigned.same g su (mem_inter.mp hp).1 u v a b
  · exact (exclusion g v u b k a).elim
  · exact (exclusion g u v a h b).elim
  · exact pairSame g u v a h b k

lemma slotChild (hp : p ∈ par) (hy : y ∈ slots p) :
    ∃ j ∈ pairs, owner j = p ∧ pivot j = y := by
  have n := mem_range.mp hp
  have pick {j : ℕ} (e : y = pivot j) (idx : j = p + 28 ∨ j = p + 56) :
      ∃ j ∈ pairs, owner j = p ∧ pivot j = y :=
    ⟨j,mem_Ico.mpr (by omega),by unfold owner;omega,e.symm⟩
  rw [slots,mem_insert,mem_singleton] at hy
  rcases hy with e|e
  · exact pick e (.inl rfl)
  · exact pick e (.inr rfl)

lemma splitWitness (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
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
  · have sub := nesting g u loc hj n (nc _ hj n) (in_pair pj).2 zu tipCov
    exact ((mem_sdiff.mp hy).2 (mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨hj,n,sub⟩,yj⟩)).elim

lemma cleanOutcome (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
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
    rcases remPoint g u loc hp nc hr with e|⟨j,hj,lj,_⟩|b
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
      (sum_erase_add _ _ gp).trans (labelRest g u hp)
    have z : label f (gap p) = 0 := darkFixed g (mem_union_left _ (mem_image_of_mem gap cl))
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
  · exact fun y hy => splitWitness g su u cl loc nc (mem_erase.mp (e.symm ▸ hy : y ∈ R)).2 hy
  · exact fun d gd => by rw [readR d gd,e]

open RawHybrid

def ReadAt (f : ℕ → ℕ) (L : Block) (H : Family) (y : ℕ) (U : Block) :=
  if label f y = 0 then DarkAt L y U else BrightAt L H y U

lemma sameOn (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (hy : y ∈ tags f L) (u : U ∈ H) (v : V ∈ H)
    (a : ReadAt f L H y U) (b : ReadAt f L H y V) : SameReading L U V := by
  by_cases z : label f y = 0
  · rw [ReadAt,ite_eq_left z] at a b
    exact darkSame a b
  rw [ReadAt,ite_eq_right z] at a b
  rcases mem_union.mp hy with h|h
  · exact brightSame g su h u v a b
  · exact (z (mem_filter.mp (mem_sdiff.mp h).1).2).elim

lemma brightTag (br : ∀ q ∈ touched L, label f (gap q) ≠ 0)
    (hy : y ∈ (par ∩ L).image gap) : label f y ≠ 0 := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
  obtain ⟨pm,lp⟩ := mem_inter.mp hp
  exact br p (mem_image.mpr ⟨p,lp,own_par pm⟩)

lemma pairTag (br : ∀ q ∈ touched L, label f (gap q) ≠ 0)
    (a : PairAt L H p U) (hy : y ∈ slots p) :
    y ∈ tags f L ∧ ReadAt f L H y U := by
  refine ⟨mem_union_left _ (a.gaps hy),?_⟩
  rw [ReadAt,ite_eq_right (brightTag br (a.gaps hy))]
  exact .inr ⟨p,a,hy⟩

lemma outcome (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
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
    · rcases cleanOutcome g su br u (broken_base bj) b xj with c|h
      · exact .inl c
      · exact .inr ⟨_,pairTag br h (mem_insert_self _ _)⟩
    · have pj := broken_pair bj
      rcases ManySigned.broken g su br pj (broken_lost bj) (broken_base bj) u p
        (pivotNoChild pj xj a.fresh p) with c|⟨q,hq,k⟩
      · exact .inl c
      · have h : gap q ∈ (par ∩ L).image gap := mem_image_of_mem gap hq
        refine .inr ⟨gap q,mem_union_left _ h,?_⟩
        rw [ReadAt,ite_eq_right (brightTag br h)]
        exact .inl k
  · obtain ⟨y,hy,ne,e⟩ := RawHybrid.double g su bi u a ub uc n
    have fx : pivot i ∈ fixed L := mem_union_left _ (mem_image_of_mem gap (broken_base bi))
    by_cases fy : y ∈ fixed L
    · rw [e]
      exact .inl (controlledFixed (insert_subset fx (singleton_subset_iff.mpr fy)) (Subset.refl _))
    · refine .inr ⟨y,mem_union_right _ (mem_sdiff.mpr ⟨hy,fy⟩),?_⟩
      rw [ReadAt,ite_eq_left (mem_filter.mp hy).2]
      exact ⟨pivot i,fx,ne,e⟩

lemma rankOn {C : Family} {E : Block} (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (esub : E ⊆ tags f L) (good : ∀ U ∈ C, U ∈ H ∧ Fresh L U)
    (all : ∀ U ∈ C, Controlled L U ∨ ∃ y ∈ E, ReadAt f L H y U) : C.card ≤ E.card + 1 := by
  have sm : E.card ≤ 16 := by
    have cap := (card_le_card esub).trans (tagBound g)
    have m : (par ∩ L).card ≤ L.card := card_le_card inter_subset_right
    have b : (broken L).card ≤ L.card := card_le_card inter_subset_right
    have := g.ten
    omega
  obtain ⟨Z,size,_,agree⟩ := ManySigned.cover (C := fun U => U ∈ C) g sm good all
    (fun _ hy _ _ x y => sameOn g su (esub hy) (good _ x).1 (good _ y).1)
  obtain ⟨X,_,rep⟩ := oneRep (fun U => U ∈ C ∧ U ∉ Z)
  have incl : C ⊆ insert X Z := by
    intro U hu
    by_cases z : U ∈ Z
    · exact mem_insert_of_mem z
    obtain ⟨cx,nx⟩ := rep _ ⟨hu,z⟩
    exact mem_insert.mpr (.inl (agree _ _ hu cx z nx))
  exact (card_le_card incl).trans ((card_insert_le _ _).trans (Nat.succ_le_succ size))

lemma rank {C : Family} (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (good : ∀ U ∈ C, U ∈ H ∧ Fresh L U)
    (all : ∀ U ∈ C, Controlled L U ∨ ∃ y ∈ tags f L, ReadAt f L H y U) :
    C.card ≤ (par ∩ L).card + 1 + ((broken L).card - 6) := by
  have h := rankOn g su (Subset.refl _) good all
  have t := tagBound g
  omega

lemma pairRank {C : Family} (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (br : ∀ q ∈ touched L, label f (gap q) ≠ 0)
    (good : ∀ U ∈ C, U ∈ H ∧ Fresh L U)
    (all : ∀ U ∈ C, Controlled L U ∨ ∃ y ∈ tags f L, ReadAt f L H y U)
    (v : V ∈ H) (a : PairAt L H p V) :
    C.card ≤ (par ∩ L).card + ((broken L).card - 6) := by
  obtain ⟨x,xp,y,yp,ne⟩ := one_lt_card.mp (show 1 < (slots p).card by rw [a.two];decide)
  have hx := (pairTag br a xp).1
  have h : C.card ≤ ((tags f L).erase x).card + 1 := by
    apply rankOn g su (erase_subset _ _) good
    intro U hu
    rcases all U hu with c|⟨z,hz,r⟩
    · exact .inl c
    by_cases e : z = x
    · subst z
      rw [ReadAt,ite_eq_right (brightTag br (a.gaps xp))] at r
      rcases r with b|⟨q,b,xq⟩
      · exact (exclusion g v (good U hu).1 a xp b).elim
      have eq := hostEq g v (good U hu).1 (a.split _ xp) (b.split _ xq)
      subst q
      obtain ⟨yt,ry⟩ := pairTag br b yp
      exact .inr ⟨y,mem_erase.mpr ⟨ne.symm,yt⟩,ry⟩
    · exact .inr ⟨z,mem_erase.mpr ⟨e,hz⟩,r⟩
  rw [card_erase_add_one hx] at h
  exact h.trans (tagBound g)

lemma family (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (br : ∀ p ∈ touched L, label f (gap p) ≠ 0)
    (sub : T ⊆ broken L)
    (singles : ∀ i ∈ T, mate i ∉ L → ∃ U ∈ H, Fresh L U ∧ AttackLocal i U) :
    ∃ C : Family, C.card = T.card ∧
      (∀ U ∈ C, U ∈ H ∧ Fresh L U) ∧
      (∀ U ∈ C, Controlled L U ∨ ∃ y ∈ tags f L, ReadAt f L H y U) ∧
      (∀ U ∈ C, ∃ p ∈ par, U ⊆ row p) := by
  obtain ⟨D,hD,inj⟩ := assign g su sub singles
  refine ⟨T.image D,card_image_of_injOn inj,?_,?_,?_⟩
  · intro U hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    exact ⟨(hD _ hi).1,(hD _ hi).2.fresh⟩
  · intro U hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    exact outcome g su br (sub hi) (hD _ hi).1 (hD _ hi).2
  · intro U hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    exact (hD _ hi).2.host (sub hi)

theorem bound (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (br : ∀ p ∈ touched L, label f (gap p) ≠ 0)
    (sub : T ⊆ broken L)
    (singles : ∀ i ∈ T, mate i ∉ L → ∃ U ∈ H, Fresh L U ∧ AttackLocal i U) :
    T.card ≤ (par ∩ L).card + 1 + ((broken L).card - 6) := by
  obtain ⟨C,size,good,all,_⟩ := family g su br sub singles
  rw [← size]
  exact rank g su good all

theorem boundWide {W : Block} (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (br : ∀ p ∈ touched L, label f (gap p) ≠ 0)
    (sub : T ⊆ broken L)
    (singles : ∀ i ∈ T, mate i ∉ L → ∃ U ∈ H, Fresh L U ∧ AttackLocal i U)
    (w : W ∈ H) (nw : Fresh L W) (wide : ∀ p ∈ par, ¬ W ⊆ row p) (ctrl : Controlled L W) :
    T.card ≤ (par ∩ L).card + ((broken L).card - 6) := by
  obtain ⟨C,size,good,all,host⟩ := family g su br sub singles
  have n : W ∉ C := by
    intro h
    obtain ⟨p,hp,s⟩ := host _ h
    exact wide p hp s
  have r : (insert W C).card ≤ (par ∩ L).card + 1 + ((broken L).card - 6) := by
    apply rank g su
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

theorem impossible (g : State f L H) (lo : 2 ≤ (par ∩ L).card) (hi : (par ∩ L).card ≤ 4)
    (raw : ∀ i ∈ broken L, mate i ∉ L → ∃ U ∈ H, Fresh L U ∧ AttackLocal i U) : False := by
  obtain ⟨_,su,_,br,_,many⟩ := manySplit g lo
  have h := bound g su br (Subset.refl _) raw
  omega

end TapeRigidity.JD04.FourHybrid
end

end
