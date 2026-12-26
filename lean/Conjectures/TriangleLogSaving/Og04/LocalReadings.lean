import Conjectures.TriangleLogSaving.Og04.Sparse
import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Complete
import Conjectures.TriangleLogSaving.Og04.RowControl

/- Specialization of JD04, LocalReadings (wcwishson). Only the recovery-dependent
   arguments change. The original finite certificates are imported unchanged. -/

section
noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04
variable {f : ℕ → ℕ} {L U V : Block} {H Z : Family}

lemma uniqueModulo_tests (g : TestState f L H) (small : Z.card ≤ 16)
    (extras : ∀ W ∈ Z, W ∈ H ∧ Fresh L W)
    (hu : U ∈ H) (hv : V ∈ H) (nu : Fresh L U) (nv : Fresh L V)
    (uZ : U ∉ Z) (vZ : V ∉ Z) (cu : Modulo L Z U)
    (cv : Modulo L Z V) : U = V := by
  by_contra diff
  obtain ⟨I,isub,ic,it,ia⟩ := cu
  obtain ⟨K,ksub,kc,kt,ka⟩ := cv
  obtain ⟨d,h,z,bad⟩ := rankModulo_tests g hu hv nu nv diff small extras uZ vZ
    (union_subset isub ksub) ((card_union_le _ _).trans (by omega))
    ((toll_union _ _).trans (by omega))
  exact bad ⟨ia d (h.mono subset_union_left) z,ka d (h.mono subset_union_right) z⟩

lemma coverTwo_tests (g : TestState f L H) {C A B : Block → Prop}
    (good : ∀ U, C U → U ∈ H ∧ Fresh L U)
    (casesU : ∀ U, C U → Controlled L U ∨ A U ∨ B U)
    (sa : ∀ U V, C U → C V → A U → A V → SameReading L U V)
    (sb : ∀ U V, C U → C V → B U → B V → SameReading L U V) :
    ∃ U V W : Block, (∀ X, C X → X = U ∨ X = V ∨ X = W) ∧ (W = ∅ ∨ C W ∧ B W) := by
  obtain ⟨V,_,va⟩ := oneRep (fun T => C T ∧ A T)
  obtain ⟨W,wb,wa⟩ := oneRep (fun T => C T ∧ B T)
  let Z := ({V,W} : Family).filter C
  have small : Z.card ≤ 16 := (card_filter_le _ _).trans
    ((card_insert_le _ _).trans (by simp))
  have extra : ∀ T ∈ Z, T ∈ H ∧ Fresh L T := fun T t => good T (mem_filter.mp t).2
  have dep {X} (cx : C X) : Modulo L Z X := by
    rcases casesU X cx with h|h|h
    · exact h.modulo
    · obtain ⟨cv,av⟩ := va X ⟨cx,h⟩
      exact (sa X V cx cv h av).modulo (mem_filter.mpr ⟨by simp,cv⟩)
    · obtain ⟨cw,bw⟩ := wa X ⟨cx,h⟩
      exact (sb X W cx cw h bw).modulo (mem_filter.mpr ⟨by simp,cw⟩)
  obtain ⟨U,_,ua⟩ := oneRep (fun T => C T ∧ T ∉ Z)
  refine ⟨U,V,W,?_,wb⟩
  intro X cx
  by_cases z : X ∈ Z
  · right
    simpa only [mem_insert,mem_singleton] using (mem_filter.mp z).1
  obtain ⟨cu,zu⟩ := ua X ⟨cx,z⟩
  exact .inl (uniqueModulo_tests g small extra (good X cx).1 (good U cu).1
    (good X cx).2 (good U cu).2 z zu (dep cx) (dep cu))

end TapeRigidity.JD04
end
end
section
noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04
variable {f : ℕ → ℕ} {L K J U V : Block} {H : Family} {p q r i j k x y t : ℕ}

lemma extra_bad_tests (g : TestState f L H) (u : U ∈ H) (loc : Local (owner i) U)
    (pi : i ∈ pairs) (sl : SingleLoss L i) (nc : NoChild L (owner i) U)
    (hx : x ∈ extra L i U) : ¬ Covered L x := by
  obtain ⟨a,b⟩ := mem_sdiff.mp hx
  rcases remPoint_tests g u loc (own i) nc a with e|⟨j,hj,lj,atj⟩|h
  · exact (b (mem_insert.mpr (.inl e))).elim
  · rw [sl.2 j lj (unchild hj).2,pair_row pi] at atj
    exact (b (mem_insert_of_mem atj)).elim
  · exact h

lemma sameSigned_tests (g : TestState f L H) (u : U ∈ H) (v : V ∈ H)
    (a : SignedAt L H t U) (b : SignedAt L H t V) : SameReading L U V := by
  obtain ⟨i,pi,sl,cl,lu,e,s,⟨j,hj,rj,ju,uj⟩,r,pr,n,hn,rn,tn⟩ := a
  obtain ⟨l,_,ls,_,lv,f',s',⟨k,hk,rk,kv,vk⟩,_⟩ := b
  obtain ⟨eq,nest⟩ := weak_host_nested g.dom g.free u v lu lv hj hk rj rk ju kv uj vk
    hn pr rn tn
  have m : l = i := sl.2 _ ls.1 eq.symm
  subst l
  obtain ⟨ga,ta⟩ := weak_sign nest s s'
  have hp := own i
  have hb := baseP pi
  refine ⟨below (owner i) ∪ below (base i),union_subset (filter_subset _ _) (filter_subset _ _),
    (card_union_le _ _).trans (by have := sizes.2.2 _ hp; have := sizes.2.2 _ hb; omega),
    (toll_union _ _).trans (by have := toll_below hp; have := toll_below hb; omega),?_⟩
  intro d gd
  have dp : d (pivot i) = 0 := zeroAtGap cl gd subset_union_right
  rw [guardSumRest U hp gd subset_union_left,guardSumRest V hp gd subset_union_left,
    extraSum pi sl.1 dp,extraSum pi sl.1 dp,e,f']
  simp only [restrictTo,ga,ta]

end TapeRigidity.JD04
end
end
section
noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04
variable {f : ℕ → ℕ} {L K J U V : Block} {H : Family} {p q r i j k x y t : ℕ}
namespace SingleParent

lemma mkData_tests (g : TestState f L H) (hp : p ∈ par) (lp : p ∈ L)
    (only : ∀ q ∈ par, q ∈ L → q = p) (hk : k ∈ below p) (lk : k ∈ L) :
    Data f L k := by
  obtain ⟨kc,kp⟩ := unchild hk
  subst p
  obtain ⟨_,_,inj,ac,ar⟩ := oneSplit_tests g hp lp only
  have kn : k ≠ owner k := Nat.ne_of_gt
    (lt_of_lt_of_le (mem_range.mp hp) (mem_Ico.mp kc).1)
  have km := mem_erase.mpr ⟨kn,lk⟩
  have sk : owner k ∈ touched (L.erase (owner k)) := mem_image_of_mem owner km
  have br := (active_mem.mp (ac ▸ sk)).2
  refine ⟨(ar k km).1,lk,lp,only,inj,br,?_⟩
  intro j hj
  obtain ⟨a,b,c,d⟩ := ar j hj
  exact ⟨a,b,c,OneSimple.liftClean hp d (fun e => untouched d e.symm km)⟩

end SingleParent
end TapeRigidity.JD04
end
end
section
noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04
variable {f : ℕ → ℕ} {L K J U V : Block} {H : Family} {p q r i j k x y t : ℕ}
namespace SingleParent

lemma Data.survive_tests (g : TestState f L H) (h : Data f L k) (hq : q ∈ par)
    (n : q ≠ owner k) (tq : t ∈ row q)
    (alt : t = gap (owner k) ∨ t = tip k) :
    ∃ j ∈ below q, j ∉ L ∧ row j ∈ H ∧ t ∈ row j := by
  have ng : t ≠ gap q := by
    rcases alt with rfl|rfl
    · exact fun e => n (armUnique.1 q hq _ (own k) e.symm)
    · exact (gap_tip hq h.pair).symm
  obtain ⟨j,hj,tj⟩ := child_at hq tq ng
  have lj : j ∉ L := by
    intro a
    obtain ⟨pj,cj,_,_⟩ := h.reg n _ a (unchild hj).2
    rw [pair_row pj,mem_insert,mem_singleton] at tj
    rcases alt with rfl|rfl
    · have e := tj.resolve_right (gap_tip (own k) pj)
      exact intact cj ((armUnique.1 _ (own k) _ (baseP pj) e) ▸ h.missing)
    · have e := tj.resolve_left (gap_tip (baseP pj) h.pair).symm
      exact n ((unchild hj).2.symm.trans (congrArg owner (armUnique.2.1 _ h.pair _ pj e).symm))
  exact ⟨j,hj,lj,g.ret _ (kids_rows (unchild hj).1) lj,tj⟩

lemma Data.witnesses_tests (g : TestState f L H) (h : Data f L k) (hq : q ∈ par) (n : q ≠ owner k)
    (u : U ∈ H) (loc : Local q U) (nc : NoChild L q U) (ht : t ∈ rest L q U)
    (b : ¬ Covered L t) (br : label f t ≠ 0) :
    (∃ j ∈ below q, row j ∈ H ∧ U ∩ row j = {t} ∧ ¬ U ⊆ row j) ∧
      ∃ r, q ≠ r ∧ ∃ j ∈ below r, row j ∈ H ∧ t ∈ row j := by
  have a := h.bright b br
  have tu := restSub _ _ _ ht
  have tq := loc.1 tu
  obtain ⟨j,hj,lj,rj,tj⟩ := h.survive_tests g hq n tq a
  obtain ⟨r,hr,rq,rp,tr⟩ := last_neighbor hq (owner k) tq
  obtain ⟨l,hl,_,rl,tl⟩ := h.survive_tests g hr rp tr a
  refine ⟨⟨j,hj,rj,?_,nc _ hj lj⟩,r,rq.symm,l,hl,rl,tl⟩
  apply Subset.antisymm _ (singleton_subset_iff.mpr (mem_inter.mpr ⟨tu,tj⟩))
  intro x hx
  obtain ⟨xu,xj⟩ := mem_inter.mp hx
  apply mem_singleton.mpr
  apply h.unique hq n (loc.1 xu) _ tq b
  intro cov
  have sub := nesting_tests g u loc hj lj (nc _ hj lj) xj xu cov
  exact (mem_sdiff.mp ht).2 (mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨hj,lj,sub⟩,tj⟩)

lemma Data.cleanCase_tests (g : TestState f L H) (h : Data f L k)
    (u : U ∈ H) (loc : Local q U) (cl : q ∈ clean L)
    (nc : NoChild L q U) : Controlled L U := by
  have hq := clean_sub cl
  have n : q ≠ owner k := fun e => intact cl (e.symm ▸ h.missing)
  have ck := (h.regular _ h.key).2.2.2
  have hk := clean_sub ck
  have classify {x} (hx : x ∈ rest L q U) : x = gap q ∨ ¬ Covered L x := by
    rcases remPoint_tests g u loc hq nc hx with e|⟨j,hj,lj,_⟩|b
    · exact .inl e
    · exact (untouched cl (unchild hj).2 lj).elim
    · exact .inr b
  have z : label f (gap q) = 0 := darkFixed_tests g (mem_union_left _ (mem_image_of_mem gap cl))
  refine ⟨below q ∪ below (base k),union_subset (filter_subset _ _) (filter_subset _ _),
    (card_union_le _ _).trans (by have := sizes.2.2 _ hq; have := sizes.2.2 _ hk; omega),
    (toll_union _ _).trans (by have := toll_below hq; have := toll_below hk; omega),?_⟩
  intro d gd
  rw [guardSumRest U hq gd subset_union_left]
  apply oneUncharged (labelRest_tests g u hq)
  · intro x hx e
    rcases classify hx with rfl|b
    · exact zeroAtGap cl gd subset_union_left
    · rw [h.dark b e]
      exact zeroAtGap ck gd subset_union_right
  · intro x hx bx y hy by'
    exact h.unique hq n (loc.1 (restSub _ _ _ hx))
      ((classify hx).resolve_left (fun e => bx (e.symm ▸ z))) (loc.1 (restSub _ _ _ hy))
      ((classify hy).resolve_left (fun e => by' (e.symm ▸ z)))

end SingleParent
end TapeRigidity.JD04
end
end
section
noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04
variable {f : ℕ → ℕ} {L K J U V : Block} {H : Family} {p q r i j k x y t : ℕ}

lemma signedSide_tests (g : TestState f L H) (u : U ∈ H) (pi : i ∈ pairs)
    (sl : SingleLoss L i) (cl : base i ∈ clean L)
    (e : extra L i U = {t}) (nz : label f t ≠ 0) :
    gap (owner i) ∈ U ↔ tip i ∉ U := by
  have z : label f (pivot i) = 0 := darkFixed_tests g (mem_union_left _ (mem_image_of_mem gap cl))
  have eq := labelRest_tests g u (own i)
  rw [extraSum pi sl.1 z,e,sum_singleton] at eq
  have bal := labelBalance_tests g pi sl cl
  by_cases a : gap (owner i) ∈ U <;> by_cases b : tip i ∈ U <;>
    simp [restrictTo,a,b,bal,nz] at eq ⊢

lemma noReading_tests (g : TestState f L H) (u : U ∈ H) (pi : i ∈ pairs)
    (sl : SingleLoss L i) (cl : base i ∈ clean L) (nz : label f (tip i) ≠ 0)
    (cq : q ∈ clean L) (s : extra L i U ⊆ {gap q}) : Controlled L U := by
  have hp := own i
  have hb := baseP pi
  have hq := clean_sub cq
  have z : label f (pivot i) = 0 := darkFixed_tests g (mem_union_left _ (mem_image_of_mem gap cl))
  have ze : ∑ x ∈ extra L i U, label f x = 0 := by
    apply sum_eq_zero
    intro x hx
    rw [mem_singleton.mp (s hx)]
    exact darkFixed_tests g (mem_union_left _ (mem_image_of_mem gap cq))
  have eq : gap (owner i) ∈ U ↔ tip i ∈ U := by
    have a := labelRest_tests g u hp
    rw [extraSum pi sl.1 z,ze,zero_add] at a
    have b := labelBalance_tests g pi sl cl
    have n : label f (gap (owner i)) ≠ 0 := fun e => nz (by simpa only [e,zero_add] using b)
    by_cases e : gap (owner i) ∈ U <;> by_cases k : tip i ∈ U <;>
      simp [restrictTo,e,k,n,nz] at a ⊢
  refine ⟨(below (owner i) ∪ below (base i)) ∪ below q,
    union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _),
    (card_union_le _ _).trans ?_,(toll_union _ _).trans ?_,?_⟩
  · have := sizes.2.2 _ hp
    have := sizes.2.2 _ hb
    have := sizes.2.2 _ hq
    have := card_union_le (below (owner i)) (below (base i))
    omega
  · have := toll_below hp
    have := toll_below hb
    have := toll_below hq
    have := toll_union (below (owner i)) (below (base i))
    omega
  intro d gd
  have gp' := gd.mono subset_union_left
  have dp : d (pivot i) = 0 := zeroAtGap cl gp' subset_union_right
  have bal := pairBalance pi sl (gp'.parents _ hp (parentIntact pi sl))
    (fun j hj => gp'.children j (mem_union_left _ hj)) dp
  have ed : ∑ x ∈ extra L i U, d x = 0 := by
    apply sum_eq_zero
    intro x hx
    rw [mem_singleton.mp (s hx)]
    exact zeroAtGap cq gd subset_union_right
  rw [guardSumRest U hp gp' subset_union_left,extraSum pi sl.1 dp,ed,zero_add]
  by_cases t : tip i ∈ U
  · simpa only [restrictTo,ite_eq_left (eq.mpr t),ite_eq_left t] using bal
  · simp [restrictTo,t,mt eq.mp t]

namespace SingleParent

lemma Data.broken_tests (g : TestState f L H) (h : Data f L k) (u : U ∈ H)
    (loc : Local (owner i) U) (n : owner i ≠ owner k)
    (pi : i ∈ pairs) (li : i ∈ L) (nc : NoChild L (owner i) U) :
    Outcome L H k U := by
  obtain ⟨_,cl,sl,nz⟩ := h.reg n i li rfl
  have b {x} (hx : x ∈ extra L i U) := extra_bad_tests g u loc pi sl nc hx
  have inR {x} (hx : x ∈ extra L i U) := loc.1 (restSub _ _ _ (mem_sdiff.mp hx).1)
  by_cases e : ∃ t ∈ extra L i U, label f t ≠ 0
  · obtain ⟨t,ht,br⟩ := e
    have bt := b ht
    have single : extra L i U = {t} := by
      apply Subset.antisymm _ (singleton_subset_iff.mpr ht)
      exact fun x hx => mem_singleton.mpr (h.unique (own i) n (inR hx) (b hx) (inR ht) bt)
    have a : SignedAt L H t U :=
      ⟨i,pi,sl,cl,loc,single,signedSide_tests g u pi sl cl single br,
        h.witnesses_tests g (own i) n u loc nc (mem_sdiff.mp ht).1 bt br⟩
    rcases h.bright bt br with rfl|rfl
    · exact .inr (.inr a)
    · exact .inr (.inl a)
  · push Not at e
    exact .inl (noReading_tests g u pi sl cl nz (h.regular _ h.key).2.2.2
      (fun x hx => mem_singleton.mpr (h.dark (b hx) (e _ hx))))

lemma Data.ownerCase_tests (g : TestState f L H) (h : Data f L k) (u : U ∈ H)
    (loc : Local (owner i) U) (n : owner i ≠ owner k) (pi : i ∈ pairs)
    (cp : base i ∈ clean L) (xu : pivot i ∈ U) : Outcome L H k U := by
  by_cases nc : NoChild L (owner i) U
  · by_cases a : owner i ∈ touched L
    · obtain ⟨j,lj,ji⟩ := mem_image.mp a
      obtain ⟨pj,_,_,_⟩ := h.reg n j lj ji
      exact h.broken_tests g u (by rw [ji];exact loc) (ji ▸ n) pj lj (by rw [ji];exact nc)
    · exact .inl (h.cleanCase_tests g u loc (mem_sdiff.mpr ⟨own i,a⟩) nc)
  · unfold NoChild at nc
    push Not at nc
    obtain ⟨j,hj,nj,sub⟩ := nc
    have e := child_unique hj (child (pair_kid pi)) (sub xu) (in_pair pi).1
    subst j
    have m : pivot i ∈ fixed L := mem_union_left _ (mem_image_of_mem gap cp)
    have t : tip i ∈ fixed L := mem_union_right _
      (mem_image_of_mem tip (mem_sdiff.mpr ⟨mem_filter.mpr ⟨pi,cp⟩,nj⟩))
    rw [pair_row pi] at sub
    exact .inl (controlledFixed (sub.trans (insert_subset m (singleton_subset_iff.mpr t))) sub)

end SingleParent
end TapeRigidity.JD04
end
end
section
noncomputable section
open Finset BalancedCuts
open scoped Classical
namespace TapeRigidity.JD04
variable {f : ℕ → ℕ} {L U : Block} {H : Family} {p k i y : ℕ}

lemma sharedLost_tests (g : TestState f L H) (pi : i ∈ pairs)
    (left : ∀ j ∈ below (owner i), j ∈ L → j = i)
    (u : U ∈ H) (xu : pivot i ∈ U)
    (ub : U ⊆ row (owner i)) (uc : U ⊆ row (owner (mate i)))
    (yu : y ∈ U) (yn : y ≠ pivot i) (cov : Covered L y) :
    ∃ j ∈ below (owner (mate i)), j ∈ L ∧ y ∈ row j := by
  have ne := own_ne pi
  have yb := ub yu
  have yc := uc yu
  have both {q} (hq : q ∈ par) := sharedNotGap pi ub uc yu yn hq
  obtain ⟨k,hk,yk⟩ := child_at (own i) yb (both (own i))
  obtain ⟨j,hj,yj⟩ := child_at (own (mate i)) yc (both (own (mate i)))
  obtain ⟨q,hq,qb,qc,yq⟩ := last_neighbor (own i) (owner (mate i)) yb
  have xq : pivot i ∉ row q := by
    intro v
    have h := stems_mem.mpr ⟨hq,v⟩
    rw [pivotStems pi] at h
    simp only [mem_insert,mem_singleton,qb,qc,or_false] at h
    exact yn (privateEdge pi (h ▸ yq) yb)
  have xk : pivot i ∉ row k := fun h =>
    yn (transversal (unchild hk).1 (own (mate i))
      (fun e => ne ((unchild hk).2.symm.trans e)) yk yc h (uc xu))
  have xj : pivot i ∉ row j := fun h =>
    yn (transversal (unchild hj).1 (own i)
      (fun e => ne.symm ((unchild hj).2.symm.trans e)) yj yb h (ub xu))
  have lk : k ∉ L := fun m => xk ((left k hk m).symm ▸ (in_pair pi).1)
  have lj : j ∈ L := by
    by_contra n
    exact no_corner_tests g u hk hj hq ne qb.symm qc.symm lk n ub uc
      (fun h => xk (h xu)) (fun h => xj (h xu)) (fun h => xq (h xu)) yk yj yq yu cov
  exact ⟨j,hj,lj,yj⟩

lemma sharedNonPair_tests (g : TestState f L H) (pi : i ∈ pairs)
    (left : ∀ j ∈ below (owner i), j ∈ L → j = i)
    (u : U ∈ H) (ca : Candidate L i U)
    (ub : U ⊆ row (owner i)) (uc : U ⊆ row (owner (mate i)))
    (yu : y ∈ U) (yn : y ≠ pivot i) (cov : Covered L y) :
    ∃ j ∈ below (owner (mate i)), j ∈ L ∧ j ∉ pairs ∧ y ∈ row j := by
  obtain ⟨j,hj,lj,yj⟩ := sharedLost_tests g pi left u ca.2.1 ub uc yu yn cov
  have both {q} (hq : q ∈ par) := sharedNotGap pi ub uc yu yn hq
  have yb := ub yu
  refine ⟨j,hj,lj,?_,yj⟩
  intro pj
  rw [pair_row pj,mem_insert,mem_singleton] at yj
  have e := yj.resolve_left (both (baseP pj))
  obtain ⟨t,_,out⟩ := ca.2.2.2
  rw [avoidShared i pi j pj (unchild hj).2 (e ▸ yb) t] at out
  exact out (e ▸ yu)

lemma doubleOwner_tests (g : TestState f L H) (hp : p ∈ par) (lp : p ∈ L)
    (only : ∀ q ∈ par, q ∈ L → q = p) (hk : k ∈ below p) (lk : k ∈ L)
    (pi : i ∈ pairs) (li : i ∈ L) (cp : base i ∈ clean L)
    (ip : owner i ≠ p) (mp : owner (mate i) ≠ p)
    (u : U ∈ H) (ca : Candidate L i U)
    (ub : U ⊆ row (owner i)) (uc : U ⊆ row (owner (mate i))) : U ⊆ {pivot i} := by
  obtain ⟨_,_,inj,_,arms⟩ := oneSplit_tests g hp lp only
  have km : k ∈ L.erase p := mem_erase.mpr ⟨fun e =>
    Nat.not_le_of_lt (mem_range.mp hp) (e ▸ (mem_Ico.mp (unchild hk).1).1),lk⟩
  have childLost {j q} (h : j ∈ below q) (l : j ∈ L) (n : q ≠ p) : j ∈ L.erase p :=
    mem_erase.mpr ⟨fun e => n ((unchild h).2.symm.trans
      ((congrArg owner e).trans (own_par hp))),l⟩
  have left : ∀ j ∈ below (owner i), j ∈ L → j = i := fun j hj lj =>
    inj (childLost hj lj ip) (childLost (child (pair_kid pi)) li ip) (unchild hj).2
  have extra {x} (hx : x ∈ U) (ne : x ≠ pivot i) : x = tip k := by
    have bad : ¬ Covered L x := by
      intro cov
      obtain ⟨j,hj,lj,np,_⟩ := sharedNonPair_tests g pi left u ca ub uc hx ne cov
      exact np (arms _ (childLost hj lj mp)).1
    have hit : ∃ j ∈ below p, j ∈ L ∧ x ∈ row j := by
      by_contra hn
      apply bad
      intro q hq xq lq
      obtain rfl := only q hq lq
      obtain ⟨j,hj,xj⟩ := child_at hq xq (sharedNotGap pi ub uc hx ne hq)
      exact ⟨j,hj,xj,fun l => hn ⟨j,hj,l,xj⟩⟩
    obtain ⟨j,hj,lj,xj⟩ := hit
    have jm : j ∈ L.erase p := mem_erase.mpr ⟨fun e =>
      Nat.not_le_of_lt (mem_range.mp hp) (e ▸ (mem_Ico.mp (unchild hj).1).1),lj⟩
    have eq := inj jm km ((unchild hj).2.trans (unchild hk).2.symm)
    have pk := (arms k km).1
    rw [eq,pair_row pk,mem_insert,mem_singleton] at xj
    exact xj.resolve_left (sharedNotGap pi ub uc hx ne (baseP pk))
  intro y hy
  rw [mem_singleton]
  by_contra ne
  have ht : tip k ∈ U := (extra hy ne) ▸ hy
  have eq : U = {pivot i,tip k} := by
    refine Subset.antisymm ?_ (insert_subset ca.2.1 (singleton_subset_iff.mpr ht))
    intro x hx
    rw [mem_insert,mem_singleton]
    exact or_iff_not_imp_left.mpr (extra hx)
  have z : label f (pivot i) = 0 := darkFixed_tests g (mem_union_left _ (mem_image_of_mem gap cp))
  have h := g.laws _ u
  rw [eq,sum_pair (show pivot i ≠ tip k from gap_tip (baseP pi) (arms _ km).1),z,zero_add] at h
  exact (arms _ km).2.1 h

end TapeRigidity.JD04
end
end
section
noncomputable section
open Finset BalancedCuts
open scoped Classical
namespace TapeRigidity.JD04
variable {f : ℕ → ℕ} {T L U V W : Block} {H : Family} {p k : ℕ}

lemma sixEligible_tests (g : TestState f L H) (hp : p ∈ par) (lp : p ∈ L)
    (only : ∀ q ∈ par, q ∈ L → q = p) (hk : k ∈ below p) (lk : k ∈ L) :
    ∃ T ⊆ L.erase p, 6 ≤ T.card ∧ ∀ i ∈ T, Eligible H L i ∧
      base i ∈ clean L ∧ owner i ≠ p ∧ owner (mate i) ≠ p := by
  obtain ⟨_,size,inj,_,arms⟩ := oneSplit_tests g hp lp only
  obtain ⟨kc,kp⟩ := unchild hk
  have ne : k ≠ p := fun e => Nat.not_le_of_lt (mem_range.mp hp) (e ▸ (mem_Ico.mp kc).1)
  have km := mem_erase.mpr ⟨ne,lk⟩
  let T := (L.erase p).filter fun i => owner i ≠ p ∧ owner (mate i) ≠ p
  let B := pairs.filter fun i => owner (mate i) = p
  have sub : L.erase p ⊆ T ∪ insert k B := by
    intro i hi
    by_cases a : owner i = p
    · exact mem_union_right _ (mem_insert.mpr (Or.inl (inj hi km (a.trans kp.symm))))
    by_cases b : owner (mate i) = p
    · exact mem_union_right _ (mem_insert_of_mem (mem_filter.mpr ⟨(arms _ hi).1,b⟩))
    exact mem_union_left _ (mem_filter.mpr ⟨hi,a,b⟩)
  have tc := (card_le_card sub).trans (card_union_le _ _)
  have bc := (card_insert_le k B).trans (Nat.succ_le_succ (mateCount p hp))
  refine ⟨T,filter_subset _ _,by omega,?_⟩
  intro i hi
  obtain ⟨hi,a,b⟩ := mem_filter.mp hi
  obtain ⟨pi,_,_,cl⟩ := arms i hi
  have cp : base i ∈ clean L := by
    refine mem_sdiff.mpr ⟨baseP pi,?_⟩
    intro h
    obtain ⟨j,lj,e⟩ := mem_image.mp h
    by_cases jp : j = p
    · subst j
      exact untouched cl (kp.trans ((own_par hp).symm.trans e)) km
    exact untouched cl e (mem_erase.mpr ⟨jp,lj⟩)
  have ret {q} (hq : q ∈ par) (n : q ≠ p) : row q ∈ H :=
    g.ret _ (par_rows hq) fun l => n (only _ hq l)
  exact ⟨⟨pi,(mem_erase.mp hi).2,g.ret _ (par_rows (baseP pi)) (goodOwner cp),
    ret (own i) a,ret (own (mate i)) b⟩,cp,a,b⟩

namespace ThreeCapacity

lemma assign_tests (g : TestState f L H) (ok : ∀ i ∈ T, Eligible H L i) :
    ∃ D : ℕ → Block, (∀ i ∈ T, D i ∈ H ∧ Candidate L i (D i)) ∧
      ∀ i ∈ T, ∀ j ∈ T, D i = D j → pivot i = pivot j → i = j := by
  have first : ∀ i ∈ T, ∃ X ∈ H, Candidate L i X := by
    intro i hi
    obtain ⟨X,hx,c,_⟩ := candidate_for_tests g.recov g.free g.short g.dom (ok i hi) false
    exact ⟨X,hx,c⟩
  choose! C hC cC using first
  have pick : ∀ i ∈ T, ∃ X ∈ H, Candidate L i X ∧ (i < mate i → X = C i) ∧
      (mate i ∈ T → mate i < i → X ≠ C (mate i)) := by
    intro i hi
    by_cases b : mate i ∈ T ∧ mate i < i
    · obtain ⟨X,hx,ne,c⟩ := pair_forces_two_tests g.recov g.free g.short g.dom (ok i hi)
        (ok _ b.1).2.1 (hC _ b.1)
      exact ⟨X,hx,c,fun h => (Nat.lt_asymm h b.2).elim,fun _ _ => ne⟩
    · exact ⟨C i,hC _ hi,cC _ hi,fun _ => rfl,fun m lt => (b ⟨m,lt⟩).elim⟩
  choose! D hD cD small large using pick
  have sep {i j} (hi : i ∈ T) (hj : j ∈ T) (eq : j = mate i) (lt : i < j) :
      D i ≠ D j := by
    have e : mate j = i := by rw [eq,mate2 (ok _ hi).1]
    have a := large j hj
    rw [e] at a
    rw [small i hi (eq ▸ lt)]
    exact Ne.symm (a hi lt)
  refine ⟨D,fun i hi => ⟨hD i hi,cD i hi⟩,?_⟩
  intro i hi j hj d e
  have bi := (ok i hi).1
  have bj := (ok j hj).1
  have b := armUnique.1 _ (baseP bj) _ (baseP bi) e.symm
  rcases armOptions bi bj b with rfl|mateEq
  · rfl
  rcases lt_trichotomy i j with lt|eq|lt
  · exact (sep hi hj mateEq lt d).elim
  · exact eq
  · exact (sep hj hi (by rw [mateEq,mate2 bi]) lt d.symm).elim

end ThreeCapacity

lemma threeCapacity_tests (g : TestState f L H) (ok : ∀ i ∈ T, Eligible H L i)
    (cover : ∀ i ∈ T, ∀ X ∈ H, Candidate L i X → X = U ∨ X = V ∨ X = W)
    (same : ∀ i ∈ T, ∀ j ∈ T, Candidate L i W → Candidate L j W → pivot i = pivot j) :
    T.card ≤ 5 := by
  obtain ⟨D,hD,inj⟩ := ThreeCapacity.assign_tests g ok
  let S (X : Block) := T.filter fun i => D i = X
  have sub (X : Block) : S X ⊆ T := filter_subset _ _
  have cand {X : Block} {i : ℕ} (hi : i ∈ S X) : Candidate L i X :=
    (mem_filter.mp hi).2 ▸ (hD i (sub X hi)).2
  have size (X : Block) : (S X).card ≤ 2 := by
    have e : Set.InjOn pivot (↑(S X) : Set ℕ) := fun i hi j hj =>
      inj i (sub X hi) j (sub X hj) ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
    rw [← card_image_of_injOn e]
    exact ThreeCapacity.atMostTwo (fun i hi => ok i (sub X hi)) (fun _ hi => cand hi)
  have one : (S W).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    exact inj i (sub W hi) j (sub W hj) ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
      (same i (sub W hi) j (sub W hj) (cand hi) (cand hj))
  have incl : T ⊆ (S U ∪ S V) ∪ S W := by
    intro i hi
    rcases cover i hi (D i) (hD i hi).1 (hD i hi).2 with a|b|c
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hi,a⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hi,b⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,c⟩)
  exact (card_le_card incl).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add (size U) (size V))) one))

end TapeRigidity.JD04
end
end
section
noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04
variable {f : ℕ → ℕ} {L K J U V : Block} {H : Family} {p q r i j k x y t : ℕ}
namespace SingleParent

lemma Data.localCase_tests (g : TestState f L H) (h : Data f L k)
    (pi : i ∈ pairs) (li : i ∈ L) (cp : base i ∈ clean L)
    (ip : owner i ≠ owner k) (mp : owner (mate i) ≠ owner k)
    (u : U ∈ H) (ca : Candidate L i U) : Outcome L H k U := by
  have hk := child (pair_kid h.pair)
  have cm : base (mate i) ∈ clean L := by rw [sameBase pi];exact cp
  have xu := ca.2.1
  have xm : pivot (mate i) ∈ U := by rw [pivot_mate pi];exact xu
  unfold Outcome
  by_cases s : SignedAt L H (tip k) U ∨ SignedAt L H (gap (owner k)) U
  · exact .inr s
  left
  refine OneSimple.singleCandidate pi cp ?_
    (fun l => (h.ownerCase_tests g u l ip pi cp xu).resolve_right s)
    (fun l => (h.ownerCase_tests g u l mp (mateP pi) cm xm).resolve_right s)
    (doubleOwner_tests g (own k) h.missing h.only hk h.lost pi li cp ip mp u ca) ca
  intro loc
  exact h.cleanCase_tests g u loc cp (fun _ hj _ sub => gap_miss (baseP pi) hj (sub xu))

lemma Data.impossible_tests (g : TestState f L H) (h : Data f L k) : False := by
  obtain ⟨T,_,six,ok⟩ := sixEligible_tests g (own k) h.missing h.only (child (pair_kid h.pair)) h.lost
  let C := fun X => X ∈ H ∧ ∃ i ∈ T, Candidate L i X
  have new : ∀ X, C X → X ∈ H ∧ Fresh L X := by
    rintro X ⟨u,_,_,ca⟩
    exact ⟨u,ca.1⟩
  have all : ∀ X, C X → Outcome L H k X := by
    rintro X ⟨u,i,hi,ca⟩
    obtain ⟨e,c,a,b⟩ := ok i hi
    exact h.localCase_tests g e.1 e.2.1 c a b u ca
  have matchAt (t) : ∀ X Y, C X → C Y → SignedAt L H t X → SignedAt L H t Y →
      SameReading L X Y := fun _ _ u v => sameSigned_tests g u.1 v.1
  obtain ⟨U,V,W,cover,s⟩ := coverTwo_tests g new all (matchAt (tip k)) (matchAt (gap (owner k)))
  have bound : T.card ≤ 5 := by
    refine threeCapacity_tests (U := U) (V := V) (W := W) g (fun i hi => (ok i hi).1)
      (fun i hi X u ca => cover X ⟨u,i,hi,ca⟩) ?_
    intro i hi j hj ci cj
    rcases s with rfl|⟨_,sw⟩
    · exact (notMem_empty _ ci.2.1).elim
    · exact sw.sole (own k) h.missing (ok i hi).2.1 (ok j hj).2.1 ci.2.1 cj.2.1
  omega

end SingleParent

theorem oneParent_tests (g : TestState f L H) (hp : p ∈ par) (lp : p ∈ L)
    (only : ∀ q ∈ par, q ∈ L → q = p) : False := by
  by_cases empty : ∀ i ∈ below p, i ∉ L
  · exact oneSimple_tests g hp lp only empty
  push Not at empty
  obtain ⟨k,hk,lk⟩ := empty
  exact (SingleParent.mkData_tests g hp lp only hk lk).impossible_tests g

end TapeRigidity.JD04
end
end
section
noncomputable section
open Finset BalancedCuts
open scoped Classical
namespace TapeRigidity.JD04
variable {f : ℕ → ℕ} {L U V T : Block} {H : Family} {i j z : ℕ} {k : Bool}
namespace Adaptive

lemma close_tests (g : TestState f L H) (ok : Eligible H L i) (hz : z ∈ shared i)
    (u : U ∈ H) (s : Sep i z k U) :
    pivot i ∈ U ∧ Yw i k ∉ U ∧ z ∉ U ∧
      (U ⊆ row (base i) ∨ U ⊆ row (owner i) ∨ U ⊆ row (owner (mate i))) := by
  obtain ⟨pi,_,hb,hp,hq⟩ := ok
  obtain ⟨yb,yp,yq,_⟩ := Witness.testData i pi k
  obtain ⟨zn,zp,zq⟩ := shared_mem.mp hz
  have zb : z ∉ row (base i) := fun h => zn (privateEdge pi h zp)
  have fork := Witness.pivotFork pi hb hp hq
  have sy : (pivot i ∈ U ∧ Yw i k ∉ U) ∨ (pivot i ∉ U ∧ Yw i k ∈ U) :=
    s.imp (fun h => ⟨h.1,h.2.1⟩) (fun h => ⟨h.1,h.2.1⟩)
  have sz : (pivot i ∈ U ∧ z ∉ U) ∨ (pivot i ∉ U ∧ z ∈ U) :=
    s.imp (fun h => ⟨h.1,h.2.2⟩) (fun h => ⟨h.1,h.2.2⟩)
  have loc : U ⊆ row (base i) ∨ U ⊆ row (owner i) ∨ U ⊆ row (owner (mate i)) := by
    by_contra! n
    obtain ⟨a,a'⟩ := Witness.split_row fork.top.1 yb sy
    obtain ⟨b,b'⟩ := Witness.split_row fork.top.2.1 zp sz
    obtain ⟨c,c'⟩ := Witness.split_row fork.top.2.2 zq sz
    have ny : Yw i k ∉ face pts U (pivot i) := by
      rcases sy with ⟨x,y⟩ | ⟨x,y⟩
      · simpa only [face,ite_eq_left x] using y
      · rw [face,ite_eq_right x]
        exact fun h => (mem_sdiff.mp h).2 y
    rcases forkRoof fork pcard (g.short _ u) g.dom g.free u a b c n.1 n.2.1 n.2.2
      a' b' c' with r|r|r
    · exact ny (r.2.2.1 (mem_sdiff.mpr ⟨yb,yq⟩))
    · exact zb (r.1 (mem_inter.mpr ⟨zp,zq⟩))
    · exact ny (r.2.2.2 (mem_sdiff.mpr ⟨yb,yp⟩))
  rcases s with ⟨x,y,zz⟩ | ⟨_,y,zz⟩
  · exact ⟨x,y,zz,loc⟩
  · rcases loc with l|l|l
    · exact (zb (l zz)).elim
    · exact (yp (l y)).elim
    · exact (yq (l y)).elim

lemma erasure_tests (g : TestState f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (ok : Eligible H L i) (k : Bool) {e : Block} (he : e ∈ H)
    (em : mate i ∈ L ∨ e = row (mate i) ∨ row (mate i) ∉ H) :
    ∃ U ∈ H.erase e, ZCandidate L i U ∧ Yw i k ∉ U := by
  have pi := ok.1
  have li := ok.2.1
  obtain ⟨z,hz,avoid⟩ := select su pi
  obtain ⟨zn,zp,_⟩ := shared_mem.mp hz
  obtain ⟨yb,yp,_⟩ := Witness.testData i pi k
  have x := gp (baseP pi)
  have y := rowSub (par_rows (baseP pi)) yb
  have zd := rowSub (par_rows (own i)) zp
  have xy : pivot i ≠ Yw i k := fun h => yp (h ▸ in_owner pi)
  have yz : Yw i k ≠ z := fun h => yp (h.symm ▸ zp)
  obtain ⟨U,ue,s⟩ := g.recov.separate he x y zd xy zn.symm yz
  obtain ⟨ne,u⟩ := mem_erase.mp ue
  obtain ⟨xu,ny,nz,loc⟩ := close_tests g ok hz u (show Sep i z k U from s)
  refine ⟨U,ue,⟨?_,xu,loc,⟨k,ny⟩,?_⟩,ny⟩
  · intro j hj keep h
    subst U
    rcases oldSep pi hz hj (show Sep i z k (row j) from s) with rfl|rfl
    · exact keep li
    · rcases em with m|m|m
      · exact keep m
      · exact ne m.symm
      · exact m u
  · intro ub uc t ht
    rw [mem_singleton]
    by_contra nt
    have cov : Covered L t := by
      by_contra n
      obtain ⟨p,hp,_,e⟩ := uncovered su n
      exact sharedNotGap pi ub uc ht nt hp e
    obtain ⟨j,hj,lj,tj⟩ := sharedLost_tests g pi (fun _ h l => su l li (unchild h).2)
      u xu ub uc ht nt cov
    have e := avoid j hj lj t (shared_mem.mpr ⟨nt,ub ht,uc ht⟩) tj
    exact nz (e ▸ ht)

end Adaptive

lemma zCandidate_for_tests (g : TestState f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (ok : Eligible H L i) (k : Bool) :
    ∃ U ∈ H, ZCandidate L i U ∧ Yw i k ∉ U := by
  have ex : ∃ e ∈ H, mate i ∈ L ∨ e = row (mate i) ∨ row (mate i) ∉ H := by
    by_cases h : row (mate i) ∈ H
    · exact ⟨_,h,.inr (.inl rfl)⟩
    · exact ⟨_,ok.2.2.1,.inr (.inr h)⟩
  obtain ⟨e,he,em⟩ := ex
  obtain ⟨U,h,m⟩ := Adaptive.erasure_tests g su ok k he em
  exact ⟨U,(mem_erase.mp h).2,m⟩

lemma zPair_forces_two_tests (g : TestState f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (ok : Eligible H L i) (li : mate i ∈ L) (u : U ∈ H) :
    ∃ V ∈ H, V ≠ U ∧ ZCandidate L i V := by
  obtain ⟨V,v,cv,_⟩ := Adaptive.erasure_tests g su ok false u (.inl li)
  exact ⟨V,(mem_erase.mp v).2,(mem_erase.mp v).1,cv⟩

end TapeRigidity.JD04
end
end
section
noncomputable section
open Finset BalancedCuts
open scoped Classical
namespace TapeRigidity.JD04
variable {f : ℕ → ℕ} {L U V : Block} {H : Family} {i : ℕ}

lemma zMateRow_tests (g : TestState f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (pi : i ∈ pairs) (cp : base i ∈ clean L) (mi : mate i ∉ L)
    (u : U ∈ H) (ca : ZCandidate L i U) (lu : Local (owner (mate i)) U) :
    row (mate i) ⊆ U := by
  have p := mateP pi
  have h := child (pair_kid p)
  have x : pivot (mate i) ∈ U := by rw [pivot_mate pi];exact ca.2.1
  have c : base (mate i) ∈ clean L := by rw [sameBase pi];exact cp
  exact nesting_tests g u lu h mi (pivotNoChild p x ca.1 lu _ h mi)
    (in_pair p).1 x (ManyLocal.pivotCovered su c)

end TapeRigidity.JD04
end
end
section
noncomputable section
open Finset BalancedCuts
open scoped Classical
namespace TapeRigidity.JD04.ManySigned
variable {f : ℕ → ℕ} {L U V T : Block} {H : Family} {i j p q x y t : ℕ}

lemma nested_tests (g : TestState f L H) (su : Set.InjOn owner (↑L : Set ℕ)) (hp : p ∈ par)
    (u : U ∈ H) (v : V ∈ H) (lu : Local q U) (lv : Local q V)
    (hi : i ∈ below q) (ri : row i ∈ H)
    (iu : U ∩ row i = {gap p}) (iv : V ∩ row i = {gap p})
    (ui : ¬ U ⊆ row i) (vi : ¬ V ⊆ row i) : U ⊆ V ∨ V ⊆ U := by
  obtain ⟨ki,iq⟩ := unchild hi
  have hq : q ∈ par := iq ▸ own i
  obtain ⟨tu,ti⟩ := weak_at_point iu
  have tv := (weak_at_point iv).1
  obtain ⟨r,hr,rq,rp,tr⟩ := last_neighbor hq p (lu.1 tu)
  by_cases lr : r ∈ L
  · obtain ⟨j,hj,tj⟩ := child_at hr tr (fun e => rp (armUnique.1 _ hr _ hp e.symm))
    have nj : j ∉ L := by
      intro lj
      have e := su lj lr ((unchild hj).2.trans (own_par hr).symm)
      have low : 28 ≤ j := (mem_Ico.mp (unchild hj).1).1
      exact (Nat.not_le_of_lt (mem_range.mp hr)) (e ▸ low)
    have rj := g.ret _ (kids_rows (unchild hj).1) nj
    exact weak_same_at g.dom g.free u v lu.1 lv.1 hi hj rq.symm ri rj tj iu iv ui vi
  have away {X : Block} (lx : Local q X) (ix : X ∩ row i = {gap p}) :
      ∃ a ∈ X, a ∉ row i ∧ a ∉ row r := by
    obtain ⟨a,ax,ar⟩ := not_subset.mp (fun s => rq (lx.2 r hr s) : ¬ X ⊆ row r)
    refine ⟨a,ax,fun ai => ar ?_,ar⟩
    have e : a = gap p := mem_singleton.mp (ix ▸ mem_inter.mpr ⟨ax,ai⟩ : a ∈ ({gap p} : Block))
    exact e.symm ▸ tr
  obtain ⟨b,bi,bt⟩ := small_at ki (gap p)
  have br : b ∉ row r := fun h => bt (transversal ki hr (iq ▸ rq.symm) bi h ti tr)
  have bu : b ∉ U := fun h =>
    bt (mem_singleton.mp (iu ▸ mem_inter.mpr ⟨h,bi⟩ : b ∈ ({gap p} : Block)))
  have bv : b ∉ V := fun h =>
    bt (mem_singleton.mp (iv ▸ mem_inter.mpr ⟨h,bi⟩ : b ∈ ({gap p} : Block)))
  obtain ⟨a,ar,aq,_⟩ := exclusive hr hq hq rq rq
  have sz : U.card + (row i).card + (row r).card ≤ 66 := by
    have := (card_le_card lu.1).trans (sizes.1 _ hq).2
    have := (sizes.2.1 _ ki).2
    have := (sizes.1 _ hr).2
    omega
  exact weak_nested g.dom g.free u v ri (g.ret _ (par_rows hr) lr) sz (g.short _ v)
    tu tv ti tr (away lu iu) (away lv iv) ⟨b,bi,bu,br,bv⟩
    ⟨a,ar,fun h => aq (lu.1 h),fun h => aq (inside hi h),fun h => aq (lv.1 h)⟩

lemma same_tests (g : TestState f L H) (su : Set.InjOn owner (↑L : Set ℕ)) (hp : p ∈ par)
    (u : U ∈ H) (v : V ∈ H) (a : At L H (gap p) U) (b : At L H (gap p) V) :
    SameReading L U V := by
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
  have nest := nested_tests g su hp u v lu lv hj rj ju kv uj vk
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

lemma witness_tests (g : TestState f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (pi : i ∈ pairs) (sl : SingleLoss L i) (cp : base i ∈ clean L)
    (u : U ∈ H) (loc : Local (owner i) U) (nc : NoChild L (owner i) U)
    (ht : t ∈ rest L (owner i) U) (bt : ¬ Covered L t) :
    ∃ j ∈ below (owner i), row j ∈ H ∧ U ∩ row j = {t} ∧ ¬ U ⊆ row j := by
  obtain ⟨p,hp,lp,rfl⟩ := uncovered su bt
  have tu := restSub _ _ _ ht
  have tq := loc.1 tu
  have n : p ≠ owner i := fun e => parentIntact pi sl (e ▸ lp)
  obtain ⟨j,hj,tj⟩ := child_at (own i) tq (fun e => n (armUnique.1 _ hp _ (own i) e))
  have lj : j ∉ L := by
    intro a
    rw [sl.2 _ a (unchild hj).2,pair_row pi,mem_insert,mem_singleton] at tj
    have e := tj.resolve_right (gap_tip hp pi)
    exact intact cp ((armUnique.1 _ hp _ (baseP pi) e) ▸ lp)
  refine ⟨j,hj,g.ret _ (kids_rows (unchild hj).1) lj,?_,nc _ hj lj⟩
  apply Subset.antisymm _ (singleton_subset_iff.mpr (mem_inter.mpr ⟨tu,tj⟩))
  intro x hx
  obtain ⟨xu,xj⟩ := mem_inter.mp hx
  apply mem_singleton.mpr
  apply unique su pi sl cp (loc.1 xu) _ tq bt
  intro cov
  have sub := nesting_tests g u loc hj lj (nc _ hj lj) xj xu cov
  exact (mem_sdiff.mp ht).2 (mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨hj,lj,sub⟩,tj⟩)

lemma broken_tests (g : TestState f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (br : ∀ p ∈ touched L, label f (gap p) ≠ 0)
    (pi : i ∈ pairs) (li : i ∈ L) (cp : base i ∈ clean L)
    (u : U ∈ H) (loc : Local (owner i) U) (nc : NoChild L (owner i) U) :
    Controlled L U ∨ ∃ p ∈ par ∩ L, At L H (gap p) U := by
  have sl := singleOfInj su li
  have bad {x} (hx : x ∈ extra L i U) := extra_bad_tests g u loc pi sl nc hx
  have inR {x} (hx : x ∈ extra L i U) := loc.1 (restSub _ _ _ (mem_sdiff.mp hx).1)
  rcases (extra L i U).eq_empty_or_nonempty with e|⟨t,ht⟩
  · have nz : label f (tip i) ≠ 0 := by
      intro z
      apply br (owner i) (mem_image_of_mem owner li)
      simpa only [z,add_zero] using labelBalance_tests g pi sl cp
    exact .inl (noReading_tests g u pi sl cp nz cp (by rw [e];exact empty_subset _))
  have bt := bad ht
  have single : extra L i U = {t} := by
    apply Subset.antisymm _ (singleton_subset_iff.mpr ht)
    exact fun x hx => mem_singleton.mpr (unique su pi sl cp (inR hx) (bad hx) (inR ht) bt)
  have a : At L H t U :=
    ⟨i,pi,sl,cp,loc,single,signedSide_tests g u pi sl cp single (ManyLocal.lit su br bt),
      witness_tests g su pi sl cp u loc nc (mem_sdiff.mp ht).1 bt⟩
  obtain ⟨p,hp,lp,rfl⟩ := uncovered su bt
  exact .inr ⟨p,mem_inter.mpr ⟨hp,lp⟩,a⟩

lemma assign_tests (g : TestState f L H) (su : Set.InjOn owner (↑L : Set ℕ)) (ok : ∀ i ∈ T, Eligible H L i) :
    ∃ D : ℕ → Block, (∀ i ∈ T, D i ∈ H ∧ ZCandidate L i (D i)) ∧
      ∀ i ∈ T, ∀ j ∈ T, D i = D j → pivot i = pivot j → i = j := by
  have first : ∀ i ∈ T, ∃ X ∈ H, ZCandidate L i X := by
    intro i hi
    obtain ⟨X,hx,c,_⟩ := zCandidate_for_tests g su (ok i hi) false
    exact ⟨X,hx,c⟩
  choose! C hC cC using first
  have pick : ∀ i ∈ T, ∃ X ∈ H, ZCandidate L i X ∧ (i < mate i → X = C i) ∧
      (mate i ∈ T → mate i < i → X ≠ C (mate i)) := by
    intro i hi
    by_cases b : mate i ∈ T ∧ mate i < i
    · obtain ⟨X,hx,ne,c⟩ := zPair_forces_two_tests g su (ok i hi)
        (ok _ b.1).2.1 (hC _ b.1)
      exact ⟨X,hx,c,fun h => (Nat.lt_asymm h b.2).elim,fun _ _ => ne⟩
    · exact ⟨C i,hC _ hi,cC _ hi,fun _ => rfl,fun m lt => (b ⟨m,lt⟩).elim⟩
  choose! D hD cD small large using pick
  have sep {i j} (hi : i ∈ T) (hj : j ∈ T) (eq : j = mate i) (lt : i < j) :
      D i ≠ D j := by
    have e : mate j = i := by rw [eq,mate2 (ok _ hi).1]
    have a := large j hj
    rw [e] at a
    rw [small i hi (eq ▸ lt)]
    exact Ne.symm (a hi lt)
  refine ⟨D,fun i hi => ⟨hD i hi,cD i hi⟩,?_⟩
  intro i hi j hj d e
  have bi := (ok i hi).1
  have bj := (ok j hj).1
  have b := armUnique.1 _ (baseP bj) _ (baseP bi) e.symm
  rcases armOptions bi bj b with rfl|mateEq
  · rfl
  rcases lt_trichotomy i j with lt|eq|lt
  · exact (sep hi hj mateEq lt d).elim
  · exact eq
  · exact (sep hj hi (by rw [mateEq,mate2 bi]) lt d.symm).elim

lemma cover_tests (g : TestState f L H) {M : Block} (small : M.card ≤ 16)
    {C : Block → Prop} {A : ℕ → Block → Prop}
    (good : ∀ U, C U → U ∈ H ∧ Fresh L U)
    (casesU : ∀ U, C U → Controlled L U ∨ ∃ p ∈ M, A p U)
    (same : ∀ p ∈ M, ∀ U V, C U → C V → A p U → A p V → SameReading L U V) :
    ∃ Z : Family, Z.card ≤ M.card ∧ (∀ U ∈ Z, ∃ p ∈ M, A p U) ∧
      ∀ U V, C U → C V → U ∉ Z → V ∉ Z → U = V := by
  choose R _ rep using (fun p => oneRep (fun X => C X ∧ A p X))
  let E := M.filter (fun p => C (R p) ∧ A p (R p))
  let Z := E.image R
  have size : Z.card ≤ M.card := card_image_le.trans (card_filter_le _ _)
  have trace : ∀ U ∈ Z, C U ∧ ∃ p ∈ M, A p U := by
    intro U hu
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
    obtain ⟨pm,c,a⟩ := mem_filter.mp hp
    exact ⟨c,p,pm,a⟩
  have extras : ∀ U ∈ Z, U ∈ H ∧ Fresh L U := fun _ hu => good _ (trace _ hu).1
  have dep {U} (cu : C U) : Modulo L Z U := by
    rcases casesU U cu with c|⟨p,hp,a⟩
    · exact c.modulo
    obtain ⟨cr,ar⟩ := rep p U ⟨cu,a⟩
    have pe : p ∈ E := mem_filter.mpr ⟨hp,cr,ar⟩
    exact (same p hp U _ cu cr a ar).modulo (mem_image_of_mem R pe)
  refine ⟨Z,size,fun _ hu => (trace _ hu).2,?_⟩
  intro U V cu cv uz vz
  exact uniqueModulo_tests g (size.trans small) extras (good U cu).1 (good V cv).1
    (good U cu).2 (good V cv).2 uz vz (dep cu) (dep cv)

end TapeRigidity.JD04.ManySigned
end
end
section
noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04
variable {f : ℕ → ℕ} {L J K U V T W : Block} {H : Family} {p i : ℕ} {d : Signal}

lemma carrier_label_tests (g : TestState f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (i : ℕ) (hi : i ∈ carrierRows L) : ∑ x ∈ row i, label f x = 0 := by
  apply g.laws
  rcases mem_union.mp hi with a|a
  · exact g.ret _ (par_rows (mem_sdiff.mp a).1) (mem_sdiff.mp a).2
  · exact g.ret _ (kids_rows (wideKids_sub L a)) (wideKid_kept su a)

lemma label_gap_total_tests (g : TestState f L H) (su : Set.InjOn owner (↑L : Set ℕ)) :
    ∑ p ∈ par ∩ L, label f (gap p) = 0 :=
  gap_total_of_carriers (label f) (carrier_label_tests g su) (parentLabels_tests g)

lemma Decomp.silent_tests (h : Decomp L U J T) (g : TestState f L H)
    (su : Set.InjOn owner (↑L : Set ℕ)) (u : U ∈ H) : ∑ p ∈ T, label f (gap p) = 0 :=
  (h.reading (mem_powerset.mp (g.dom u)) _ (carrier_label_tests g su) (totalLabel_tests g)).symm.zero
    (g.laws _ u)

lemma Decomp.cases_tests (h : Decomp L U J T) (g : TestState f L H)
    (su : Set.InjOn owner (↑L : Set ℕ)) (br : ∀ p ∈ touched L, label f (gap p) ≠ 0)
    (u : U ∈ H) (m : (par ∩ L).card ≤ 4) :
    T = ∅ ∨ T = par ∩ L ∨ ((par ∩ L).card = 4 ∧ T.card = 2) := by
  have z := h.silent_tests g su u
  have a := not_one_gap br h.gaps z
  have b := not_one_gap br (T := (par ∩ L) \ T) sdiff_subset (by
    rw [sum_sdiff_eq_sub h.gaps,label_gap_total_tests g su,z,sub_zero])
  have c := card_sdiff_add_card_eq_card h.gaps
  by_cases low : T.card = 0
  · exact .inl (card_eq_zero.mp low)
  by_cases high : ((par ∩ L) \ T).card = 0
  · exact .inr (.inl (eq_of_subset_of_card_le h.gaps (by omega)))
  exact .inr (.inr (by omega))

lemma Decomp.controlled_tests (h : Decomp L U J T) (g : TestState f L H)
    (su : Set.InjOn owner (↑L : Set ℕ)) (br : ∀ p ∈ touched L, label f (gap p) ≠ 0)
    (u : U ∈ H) (m : (par ∩ L).card ≤ 3) : Controlled L U := by
  refine ⟨wideKids L,wideKids_sub L,?_,?_,?_⟩
  · have := wideKids_card L
    omega
  · have := wideKids_toll L
    omega
  intro d gd
  apply (h.sign su (mem_powerset.mp (g.dom u)) gd).zero
  rcases h.cases_tests g su br u (by omega) with he|he|he
  · rw [he,sum_empty]
  · rw [he,signal_gap_total su gd]
  · omega

end TapeRigidity.JD04
end
end
section
noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04
variable {f : ℕ → ℕ} {L K J U V : Block} {H : Family} {p q r i j k x y t : ℕ}
namespace Wide

lemma route_tests (g : TestState f L H) (cov : Covered L x)
    (hp : p ∈ par) (hq : q ∈ par) (hr : r ∈ par) (pq : p ≠ q) (pr : p ≠ r)
    (xp : x ∈ row p) (xq : x ∈ row q) (xr : x ∈ row r) :
    ∃ i, Route L p i ∧ row i ∈ H ∧ x ∈ row i ∧ (row i).card ≤ 22 ∧
      ∃ a ∈ row i, a ∉ row q ∧ a ∉ row r := by
  by_cases lp : p ∈ L
  · obtain ⟨i,hi,xi,n⟩ := cov p hp xp lp
    obtain ⟨ki,ip⟩ := unchild hi
    exact ⟨i,⟨hp,.inr ⟨lp,hi⟩⟩,g.ret _ (kids_rows ki) n,xi,
      (sizes.2.1 i ki).2.trans (by decide),separate_child ki hq hr
        (ip ▸ pq) (ip ▸ pr) xi xq xr⟩
  · exact ⟨p,⟨hp,.inl ⟨lp,rfl⟩⟩,g.ret _ (par_rows hp) lp,xp,(sizes.1 _ hp).2,
      exclusive hp hq hr pq pr⟩

set_option maxHeartbeats 2400000 in
lemma support_tests (g : TestState f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (u : U ∈ H) (wide : ∀ s ∈ par, ¬ U ⊆ row s) (hx : x ∈ pts) :
    Support L x (face pts U x) := by
  by_cases cov : Covered L x
  case neg =>
    obtain ⟨m,hm,lm,e⟩ := uncovered su cov
    exact .inl ⟨m,mem_inter.mpr ⟨hm,lm⟩,e⟩
  obtain ⟨hp,hq,hr,pq,pr,qr,a,b,c⟩ := indices x hx
  obtain ⟨i,ai,ri,xi,ci,d,di,dq,dr⟩ := route_tests g cov hp hq hr pq pr a b c
  obtain ⟨j,aj,rj,xj,cj,e,ej,ep,er⟩ := route_tests g cov hq hp hr pq.symm qr b a c
  obtain ⟨k,ak,rk,xk,ck,f',fk,fp,fq⟩ := route_tests g cov hr hp hq pr.symm qr.symm c a b
  have fork : Fork pts H (row i) (row j) (row k) x :=
    ⟨⟨ri,rj,rk⟩,⟨xi,xj,xk⟩,⟨d,di,fun h => dq (aj.sub h),fun h => dr (ak.sub h)⟩,
      ⟨e,ej,fun h => ep (ai.sub h),fun h => er (ak.sub h)⟩,
      ⟨f',fk,fun h => fp (ai.sub h),fun h => fq (aj.sub h)⟩,by omega⟩
  by_cases old : ∃ p i, Route L p i ∧ x ∈ row i ∧ row i ⊆ face pts U x
  · exact .inr (.inl old)
  have split {s l} (r : Route L s l) (m : x ∈ row l) :
      (row l ∩ U).Nonempty ∧ ¬ row l ⊆ U ∧ ¬ U ⊆ row l := by
    refine ⟨?_,?_,fun h => wide _ r.1 (h.trans r.sub)⟩
    · by_contra no
      apply old
      have nx : x ∉ U := fun v => no ⟨x,mem_inter.mpr ⟨m,v⟩⟩
      refine ⟨_,_,r,m,?_⟩
      rw [face,ite_eq_right nx]
      exact fun t ht => mem_sdiff.mpr ⟨rowSub r.index ht,fun v => no ⟨t,mem_inter.mpr ⟨ht,v⟩⟩⟩
    · exact fun h => old ⟨_,_,r,m,by simpa only [face,ite_eq_left (h m)] using h⟩
  obtain ⟨ia,ib,ic⟩ := split ai xi
  obtain ⟨ja,jb,jc⟩ := split aj xj
  obtain ⟨ka,kb,kc⟩ := split ak xk
  have ov := forkRoof fork pcard (g.short _ u) g.dom g.free u ia ja ka ic jc kc ib jb kb
  have ok := scan_all sufficient (mem_range.mp hx)
  simp only [checkPoint,Bool.and_eq_true] at ok
  have eq : stems x = {first x,second x,third x} := by
    symm
    apply eq_of_subset_of_card_le
    · exact insert_subset (stems_mem.mpr ⟨hp,a⟩) (insert_subset (stems_mem.mpr ⟨hq,b⟩)
        (singleton_subset_iff.mpr (stems_mem.mpr ⟨hr,c⟩)))
    · simp [valency x hx,pq,pr,qr]
  have pick (s) (hs : s ∈ par) (xs : x ∈ row s) : s = first x ∨ s = second x ∨ s = third x := by
    have h := stems_mem.mpr ⟨hs,xs⟩
    simpa only [eq,mem_insert,mem_singleton] using h
  rcases ov with o|o|o
  · exact handleRoof ai aj ak pr qr xi xj xk o ok.1.1 pick
  · exact handleRoof aj ak ai pq.symm pr.symm xj xk xi o ok.1.2
      (fun s hs ss => (pick s hs ss).elim (fun h => .inr (.inr h))
        (fun t => t.elim Or.inl (fun h => .inr (.inl h))))
  · exact handleRoof ak ai aj qr.symm pq xk xi xj o ok.2
      (fun s hs ss => (pick s hs ss).elim (fun h => .inr (.inl h))
        (fun t => t.elim (fun h => .inr (.inr h)) Or.inl))

end Wide
end TapeRigidity.JD04
end
end
