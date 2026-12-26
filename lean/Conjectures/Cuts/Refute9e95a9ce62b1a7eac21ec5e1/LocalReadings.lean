import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.RowControl
import Conjectures.TriangleLogSaving.WeightedRowLoss

/- Relative -/
section

/- Dependencies modulo a small set of further readings. A reading of
   either type may be kept as a representative. All the others agree
   with their representative after protecting a few child equations. -/

noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04

variable {f : ℕ → ℕ} {L U V : Block} {H Z : Family}

def SameReading (L U V : Block) :=
  ∃ J : Block, J ⊆ kids ∧ J.card ≤ 60 ∧ toll J ≤ 57 ∧
    ∀ d : Signal, Guard L J d → (∑ x ∈ U, d x) = ∑ x ∈ V, d x

def Modulo (L : Block) (Z : Family) (U : Block) :=
  ∃ J : Block, J ⊆ kids ∧ J.card ≤ 60 ∧ toll J ≤ 57 ∧
    ∀ d : Signal, Guard L J d → (∀ W ∈ Z, ∑ x ∈ W, d x = 0) → ∑ x ∈ U, d x = 0

lemma SameReading.modulo (h : SameReading L U V) (v : V ∈ Z) : Modulo L Z U := by
  obtain ⟨I,a,b,c,k⟩ := h
  exact ⟨I,a,b,c,fun d g van => (k d g).trans (van _ v)⟩

lemma Controlled.modulo (h : Controlled L U) : Modulo L Z U := by
  obtain ⟨I,a,b,c,k⟩ := h
  exact ⟨I,a,b,c,fun d g _ => k d g⟩

lemma uniqueModulo (g : State f L H) (small : Z.card ≤ 16)
    (extras : ∀ W ∈ Z, W ∈ H ∧ Fresh L W)
    (hu : U ∈ H) (hv : V ∈ H) (nu : Fresh L U) (nv : Fresh L V)
    (uZ : U ∉ Z) (vZ : V ∉ Z) (cu : Modulo L Z U)
    (cv : Modulo L Z V) : U = V := by
  by_contra diff
  obtain ⟨I,isub,ic,it,ia⟩ := cu
  obtain ⟨K,ksub,kc,kt,ka⟩ := cv
  obtain ⟨d,h,z,bad⟩ := rankModulo g hu hv nu nv diff small extras uZ vZ
    (union_subset isub ksub) ((card_union_le _ _).trans (by omega))
    ((toll_union _ _).trans (by omega))
  exact bad ⟨ia d (h.mono subset_union_left) z,ka d (h.mono subset_union_right) z⟩

lemma oneRep (C : Block → Prop) :
    ∃ V : Block, (V = ∅ ∨ C V) ∧ ∀ U, C U → C V := by
  by_cases h : ∃ U, C U
  · obtain ⟨U,a⟩ := h
    exact ⟨U,.inr a,fun _ _ => a⟩
  · exact ⟨∅,.inl rfl,fun _ a => (h ⟨_,a⟩).elim⟩

lemma coverTwo (g : State f L H) {C A B : Block → Prop}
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
  exact .inl (uniqueModulo g small extra (good X cx).1 (good U cu).1
    (good X cx).2 (good U cu).2 z zu (dep cx) (dep cu))

end TapeRigidity.JD04
end

end

/- Weak -/
section

open Finset BalancedCuts
namespace TapeRigidity.JD04

variable {H : Family} {A B U V : Block} {i j p q r x y : ℕ}

/-- Two cuts through a common point are comparable when two more rows
    through it have witnesses outside both cuts. -/
lemma weak_nested (dom : H ⊆ pts.powerset) (free : FourFree pts H)
    (u : U ∈ H) (v : V ∈ H) (a : A ∈ H) (b : B ∈ H)
    (sz : U.card + A.card + B.card ≤ 66) (small : V.card ≤ 85)
    (xu : x ∈ U) (xv : x ∈ V) (xa : x ∈ A) (xb : x ∈ B)
    (up : ∃ t ∈ U, t ∉ A ∧ t ∉ B)
    (vp : ∃ t ∈ V, t ∉ A ∧ t ∉ B)
    (ap : ∃ t ∈ A, t ∉ U ∧ t ∉ B ∧ t ∉ V)
    (bp : ∃ t ∈ B, t ∉ U ∧ t ∉ A ∧ t ∉ V) :
    U ⊆ V ∨ V ⊆ U := by
  obtain ⟨m,ma,mu,mb,mv⟩ := ap
  obtain ⟨n,nb,nu,na,nv⟩ := bp
  have h : Fork pts H U A B x :=
    ⟨⟨u,a,b⟩,⟨xu,xa,xb⟩,up,⟨m,ma,mu,mb⟩,⟨n,nb,nu,na⟩,sz⟩
  obtain ⟨t,tv,ta,tb⟩ := vp
  rcases forkSmall h pcard small dom free v xv ⟨m,ma,mu,mb,mv⟩ ⟨n,nb,nu,na,nv⟩ with e|e|e|e
  · exact .inr e
  · exact .inl e
  · exact (ta (e tv)).elim
  · exact (tb (e tv)).elim

/-- No two cuts can use the same uncovered point in different parents.
    Here each parent supplies a retained child that the cut splits. -/
lemma weak_owner_eq (dom : H ⊆ pts.powerset) (free : FourFree pts H)
    (u : U ∈ H) (v : V ∈ H) (lu : Local p U) (lv : Local q V)
    (hi : i ∈ below p) (hj : j ∈ below q)
    (ri : row i ∈ H) (rj : row j ∈ H)
    (xi : x ∈ row i) (xj : x ∈ row j) (xu : x ∈ U) (xv : x ∈ V)
    (ui : ¬ U ⊆ row i) (vj : ¬ V ⊆ row j)
    (ni : ¬ row i ⊆ U) (nj : ¬ row j ⊆ V) : p = q := by
  by_contra ne
  have pq : p ≠ q := ne
  obtain ⟨ki,ip⟩ := unchild hi
  obtain ⟨kj,jq⟩ := unchild hj
  have hp : p ∈ par := ip ▸ own i
  have hq : q ∈ par := jq ▸ own j
  have xp := inside hi xi
  have xq := inside hj xj
  obtain ⟨a,ai,au⟩ := not_subset.mp ni
  obtain ⟨b,bj,bv⟩ := not_subset.mp nj
  have aq : a ∉ row q := fun h =>
    au ((transversal ki hq (ip ▸ pq) ai h xi xq).symm ▸ xu)
  have bp : b ∉ row p := fun h =>
    bv ((transversal kj hp (jq ▸ pq.symm) bj h xj xp).symm ▸ xv)
  have uq : ¬ U ⊆ row q := fun h => pq (lu.2 q hq h).symm
  have vp : ¬ V ⊆ row p := fun h => pq (lv.2 p hp h)
  obtain ⟨c,cu,ci⟩ := not_subset.mp ui
  obtain ⟨d,dv,dj⟩ := not_subset.mp vj
  have cj : c ∉ row j := fun h =>
    ci ((transversal kj hp (jq ▸ pq.symm) h (lu.1 cu) xj xp).symm ▸ xi)
  have di : d ∉ row i := fun h =>
    dj ((transversal ki hq (ip ▸ pq) h (lv.1 dv) xi xq).symm ▸ xj)
  have su := (card_le_card lu.1).trans (sizes.1 _ hp).2
  have sv := (card_le_card lv.1).trans (sizes.1 _ hq).2
  have si := (sizes.2.1 _ ki).2
  have sj := (sizes.2.1 _ kj).2
  rcases weak_nested dom free u v ri rj (by omega) (by omega) xu xv xi xj
      ⟨c,cu,ci,cj⟩ ⟨d,dv,di,dj⟩
      ⟨a,ai,au,fun h => aq (inside hj h),fun h => aq (lv.1 h)⟩
      ⟨b,bj,fun h => bp (lu.1 h),fun h => bp (inside hi h),bv⟩ with uv|vu
  · exact uq (uv.trans lv.1)
  · exact vp (vu.trans lu.1)


/-- Two cuts inside one parent are nested if they pass through two
    other retained parents and both include a point outside those two. -/
lemma weak_same_nested (dom : H ⊆ pts.powerset) (free : FourFree pts H)
    (u : U ∈ H) (v : V ∈ H) (up : U ⊆ row p) (vp : V ⊆ row p)
    (hp : p ∈ par) (hq : q ∈ par) (hr : r ∈ par)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r)
    (aq : row q ∈ H) (ar : row r ∈ H)
    (xu : x ∈ U) (xv : x ∈ V) (xq : x ∈ row q) (xr : x ∈ row r)
    (tu : ∃ t ∈ U, t ∉ row q ∧ t ∉ row r)
    (tv : ∃ t ∈ V, t ∉ row q ∧ t ∉ row r) : U ⊆ V ∨ V ⊆ U := by
  obtain ⟨a,aq',ap,ar'⟩ := exclusive hq hp hr pq.symm qr
  obtain ⟨b,br,bp,bq⟩ := exclusive hr hp hq pr.symm qr.symm
  have su := (card_le_card up).trans (sizes.1 _ hp).2
  have sv := (card_le_card vp).trans (sizes.1 _ hp).2
  have sq := (sizes.1 _ hq).2
  have sr := (sizes.1 _ hr).2
  exact weak_nested dom free u v aq ar (by omega) (by omega) xu xv xq xr tu tv
    ⟨a,aq',fun h => ap (up h),ar',fun h => ap (vp h)⟩
    ⟨b,br,fun h => bp (up h),bq,fun h => bp (vp h)⟩

lemma weak_sign {a b : ℕ} (nest : U ⊆ V ∨ V ⊆ U)
    (su : a ∈ U ↔ b ∉ U) (sv : a ∈ V ↔ b ∉ V) :
    (a ∈ U ↔ a ∈ V) ∧ (b ∈ U ↔ b ∈ V) := by
  have e : a ∈ U ↔ a ∈ V := by
    rcases nest with uv|vu
    · exact ⟨fun h => uv h,fun h => su.mpr fun hb => sv.mp h (uv hb)⟩
    · exact ⟨fun h => sv.mpr fun hb => su.mp h (vu hb),fun h => vu h⟩
  exact ⟨e,by simpa using not_congr (su.symm.trans (e.trans sv))⟩


/-- Each split two-point row charges its pivot to just one parent. -/
lemma weak_pair_owner (dom : H ⊆ pts.powerset) (free : FourFree pts H)
    (u : U ∈ H) (v : V ∈ H) (hi : i ∈ pairs) (hj : j ∈ pairs)
    (lu : Local (owner i) U) (lv : Local (owner j) V)
    (ri : row i ∈ H) (rj : row j ∈ H)
    (same : pivot i = pivot j) (xu : pivot i ∈ U) (xv : pivot j ∈ V)
    (tu : tip i ∉ U) (tv : tip j ∉ V) : owner i = owner j := by
  by_cases eq : owner i = owner j
  · exact eq
  apply weak_owner_eq dom free u v lu lv (child (pair_kid hi)) (child (pair_kid hj))
    ri rj (in_pair hi).1 (same.symm ▸ (in_pair hj).1) xu (same.symm ▸ xv)
  · intro s
    apply eq
    symm
    apply lu.2 _ (own j)
    intro x hx
    have h := s hx
    rw [pair_row hi,mem_insert,mem_singleton] at h
    rcases h with h|h
    · rw [h,same]
      exact in_owner hj
    · exact (tu (h ▸ hx)).elim
  · intro s
    apply eq
    apply lv.2 _ (own i)
    intro x hx
    have h := s hx
    rw [pair_row hj,mem_insert,mem_singleton] at h
    rcases h with h|h
    · rw [h,← same]
      exact in_owner hi
    · exact (tv (h ▸ hx)).elim
  · exact fun s => tu (s (in_pair hi).2)
  · exact fun s => tv (s (in_pair hj).2)

lemma weak_private (hi : i ∈ pairs) (side : gap (owner i) ∈ U ↔ tip i ∉ U) :
    ∃ t ∈ U, t ∉ row (base i) ∧ t ∉ row (owner (mate i)) := by
  have gm := memberGap (own i)
  by_cases h : tip i ∈ U
  · refine ⟨_,h,fun ht => gap_tip (baseP hi) hi (privateEdge hi ht (tip_owner hi)).symm,?_⟩
    have xq : pivot i ∈ row (owner (mate i)) := by
      rw [← pivot_mate hi]
      exact in_owner (mateP hi)
    exact fun ht => gap_tip (baseP hi) hi
      (transversal (pair_kid hi) (own _) (own_ne hi) (in_pair hi).1 xq (in_pair hi).2 ht)
  · refine ⟨_,side.mpr h,fun ht => base_ne hi ?_,?_⟩
    · exact armUnique.1 _ (baseP hi) _ (own i) (privateEdge hi ht gm).symm
    · exact (not_both hi (own _)).resolve_right (not_not.mpr (tip_owner (mateP hi)))

/-- In the two possible nonzero residuals, exactly one of the owner's gap
    and the tip remains. Nesting makes this choice constant. -/
lemma weak_same_sign (dom : H ⊆ pts.powerset) (free : FourFree pts H)
    (u : U ∈ H) (v : V ∈ H) (hi : i ∈ pairs)
    (up : U ⊆ row (owner i)) (vp : V ⊆ row (owner i))
    (baseLive : row (base i) ∈ H) (mateLive : row (owner (mate i)) ∈ H)
    (xu : pivot i ∈ U) (xv : pivot i ∈ V)
    (su : gap (owner i) ∈ U ↔ tip i ∉ U)
    (sv : gap (owner i) ∈ V ↔ tip i ∉ V) :
    (U ⊆ V ∨ V ⊆ U) ∧ (gap (owner i) ∈ U ↔ gap (owner i) ∈ V) ∧
    (tip i ∈ U ↔ tip i ∈ V) := by
  have bq : base i ≠ owner (mate i) := by
    simpa only [sameBase hi] using base_ne (mateP hi)
  have xq : pivot i ∈ row (owner (mate i)) := by
    rw [← pivot_mate hi]
    exact in_owner (mateP hi)
  have n := weak_same_nested dom free u v up vp (own _) (baseP hi) (own _)
    (base_ne hi).symm (own_ne hi) bq baseLive mateLive xu xv (memberGap (baseP hi))
    xq (weak_private hi su) (weak_private hi sv)
  exact ⟨n,weak_sign n su sv⟩

end TapeRigidity.JD04

end

/- WeakTip -/
section

open Finset BalancedCuts
namespace TapeRigidity.JD04

variable {H : Family} {U V : Block} {i j k p q r t : ℕ}

lemma weak_at_point (iu : U ∩ row i = {t}) : t ∈ U ∧ t ∈ row i :=
  mem_inter.mp (iu.symm ▸ mem_singleton_self t : t ∈ U ∩ row i)

lemma weak_split_at (hi : i ∈ below p) (iu : U ∩ row i = {t}) : ¬ row i ⊆ U := by
  obtain ⟨a,ai,ne⟩ := small_at (unchild hi).1 t
  intro s
  exact ne (mem_singleton.mp (iu ▸ mem_inter.mpr ⟨s ai,ai⟩ : a ∈ ({t} : Block)))

/-- Two cuts inside one parent are comparable if they meet one retained
    child at the same singleton and another retained child passes through
    that point in a different parent. -/
theorem weak_same_at (dom : H ⊆ pts.powerset) (free : FourFree pts H)
    (u : U ∈ H) (v : V ∈ H) (up : U ⊆ row p) (vp : V ⊆ row p)
    (hi : i ∈ below p) (hj : j ∈ below q) (pq : p ≠ q)
    (ri : row i ∈ H) (rj : row j ∈ H) (tj : t ∈ row j)
    (iu : U ∩ row i = {t}) (iv : V ∩ row i = {t})
    (ui : ¬ U ⊆ row i) (vi : ¬ V ⊆ row i) : U ⊆ V ∨ V ⊆ U := by
  obtain ⟨ki,ip⟩ := unchild hi
  obtain ⟨kj,jq⟩ := unchild hj
  have hp : p ∈ par := ip ▸ own i
  have hq : q ∈ par := jq ▸ own j
  obtain ⟨tu,ti⟩ := weak_at_point iu
  have tv := (weak_at_point iv).1
  have tp := inside hi ti
  have tq := inside hj tj
  have su := (card_le_card up).trans (sizes.1 _ hp).2
  have sv := (card_le_card vp).trans (sizes.1 _ hp).2
  have si := (sizes.2.1 _ ki).2
  have sj := (sizes.2.1 _ kj).2
  obtain ⟨a,ai,at'⟩ := small_at ki t
  obtain ⟨b,bj,bt⟩ := small_at kj t
  have aq : a ∉ row q := fun h => at' (transversal ki hq (ip ▸ pq) ai h ti tq)
  have bp : b ∉ row p := fun h => bt (transversal kj hp (jq ▸ pq.symm) bj h tj tp)
  have au : a ∉ U := fun h =>
    at' (mem_singleton.mp (iu ▸ mem_inter.mpr ⟨h,ai⟩ : a ∈ ({t} : Block)))
  have av : a ∉ V := fun h =>
    at' (mem_singleton.mp (iv ▸ mem_inter.mpr ⟨h,ai⟩ : a ∈ ({t} : Block)))
  obtain ⟨c,cu,ci⟩ := not_subset.mp ui
  obtain ⟨d,dv,di⟩ := not_subset.mp vi
  have cj : c ∉ row j := fun h =>
    ci ((transversal kj hp (jq ▸ pq.symm) h (up cu) tj tp).symm ▸ ti)
  have dj : d ∉ row j := fun h =>
    di ((transversal kj hp (jq ▸ pq.symm) h (vp dv) tj tp).symm ▸ ti)
  exact weak_nested dom free u v ri rj (by omega) (by omega) tu tv ti tj
    ⟨c,cu,ci,cj⟩ ⟨d,dv,di,dj⟩ ⟨a,ai,au,fun h => aq (inside hj h),av⟩
    ⟨b,bj,fun h => bp (up h),fun h => bp (inside hi h),fun h => bp (vp h)⟩

/-- Local cuts that split a child at the same point have the same host.
    A retained child through the point in another parent forces nesting. -/
theorem weak_host_nested (dom : H ⊆ pts.powerset) (free : FourFree pts H)
    (u : U ∈ H) (v : V ∈ H) (lu : Local p U) (lv : Local q V)
    (hi : i ∈ below p) (hk : k ∈ below q) (ri : row i ∈ H) (rk : row k ∈ H)
    (iu : U ∩ row i = {t}) (kv : V ∩ row k = {t})
    (ui : ¬ U ⊆ row i) (vk : ¬ V ⊆ row k)
    (hj : j ∈ below r) (pr : p ≠ r) (rj : row j ∈ H) (tj : t ∈ row j) :
    p = q ∧ (U ⊆ V ∨ V ⊆ U) := by
  obtain ⟨tu,ti⟩ := weak_at_point iu
  obtain ⟨tv,tk⟩ := weak_at_point kv
  have eq := weak_owner_eq dom free u v lu lv hi hk ri rk ti tk tu tv ui vk
    (weak_split_at hi iu) (weak_split_at hk kv)
  subst q
  have e := child_unique hi hk ti tk
  subst k
  exact ⟨rfl,weak_same_at dom free u v lu.1 lv.1 hi hj pr ri rj tj iu kv ui vk⟩

end TapeRigidity.JD04

end

/- SplitReading -/
section

/- In a parent with a single broken pair there are three special
   coordinates. The first is the parent gap, the second has zero
   weight, and the third cancels the first. Sum the other contributions
   separately. -/

noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04

variable {f : ℕ → ℕ} {L K J U V : Block} {H : Family} {p q r i j k x y t : ℕ}

def core (i : ℕ) : Block := {gap (owner i),pivot i,tip i}

def extra (L : Block) (i : ℕ) (U : Block) :=
  rest L (owner i) U \ core i

lemma extra_bad (g : State f L H) (u : U ∈ H) (loc : Local (owner i) U)
    (pi : i ∈ pairs) (sl : SingleLoss L i) (nc : NoChild L (owner i) U)
    (hx : x ∈ extra L i U) : ¬ Covered L x := by
  obtain ⟨a,b⟩ := mem_sdiff.mp hx
  rcases remPoint g u loc (own i) nc a with e|⟨j,hj,lj,atj⟩|h
  · exact (b (mem_insert.mpr (.inl e))).elim
  · rw [sl.2 j lj (unchild hj).2,pair_row pi] at atj
    exact (b (mem_insert_of_mem atj)).elim
  · exact h

lemma specialRest (pi : i ∈ pairs) (li : i ∈ L) :
    (gap (owner i) ∈ rest L (owner i) U ↔ gap (owner i) ∈ U) ∧
    (tip i ∈ rest L (owner i) U ↔ tip i ∈ U) := by
  constructor
  · refine ⟨fun h => restSub _ _ _ h,fun h => mem_sdiff.mpr ⟨h,?_⟩⟩
    intro he
    obtain ⟨j,hj,e⟩ := mem_biUnion.mp he
    exact gap_miss (own i) (mem_filter.mp hj).1 e
  · refine ⟨fun h => restSub _ _ _ h,fun h => mem_sdiff.mpr ⟨h,?_⟩⟩
    intro he
    obtain ⟨j,hj,e⟩ := mem_biUnion.mp he
    have m := child_unique (mem_filter.mp hj).1 (child (pair_kid pi)) e (in_pair pi).2
    exact (mem_filter.mp hj).2.1 (m.symm ▸ li)

lemma extraSum {G : Type} [AddCommGroup G] {w : ℕ → G}
    (pi : i ∈ pairs) (li : i ∈ L) (z : w (pivot i) = 0) :
    (∑ x ∈ rest L (owner i) U, w x) =
      (∑ x ∈ extra L i U, w x) +
      (restrictTo U w (gap (owner i)) + restrictTo U w (tip i)) := by
  let R := rest L (owner i) U
  obtain ⟨a,b⟩ := specialRest (U := U) pi li
  have h : (∑ x ∈ extra L i U, w x) + ∑ x ∈ R ∩ core i, w x = ∑ x ∈ R, w x := by
    have e : R \ (R ∩ core i) = R \ core i := by
      ext t
      simp only [mem_sdiff,mem_inter]
      tauto
    simpa only [e,extra,R] using (sum_sdiff (f := w) (inter_subset_left (s₁ := R) (s₂ := core i)))
  rw [sumTriple (V := R ∩ core i) pi inter_subset_right z] at h
  have ha : gap (owner i) ∈ R ∩ core i ↔ gap (owner i) ∈ U := by
    simp only [mem_inter,core,mem_insert,true_or,and_true]
    exact a
  have hb : tip i ∈ R ∩ core i ↔ tip i ∈ U := by
    simp only [mem_inter,core,mem_insert,mem_singleton,or_true,and_true]
    exact b
  simp only [restrictTo,ha,hb] at h
  exact h.symm

def SignedAt (L : Block) (H : Family) (t : ℕ) (U : Block) : Prop :=
  ∃ i, i ∈ pairs ∧ SingleLoss L i ∧ base i ∈ clean L ∧ Local (owner i) U ∧
    extra L i U = {t} ∧ (gap (owner i) ∈ U ↔ tip i ∉ U) ∧
    (∃ j ∈ below (owner i), row j ∈ H ∧ U ∩ row j = {t} ∧ ¬ U ⊆ row j) ∧
    ∃ r, owner i ≠ r ∧ ∃ j ∈ below r, row j ∈ H ∧ t ∈ row j

lemma sameSigned (g : State f L H) (u : U ∈ H) (v : V ∈ H)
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

/- Uncovered -/
section

/- If a parent and one of its children are missing together, only
   the three points shown here can fail to have a surviving cover.
   Each other parent contains at most one of these points. -/

noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04

variable {f : ℕ → ℕ} {L K J U V : Block} {H : Family} {p q r i j k x y t : ℕ}

namespace SingleParent

def exceptions (k : ℕ) : Block := {gap (owner k),pivot k,tip k}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
lemma rare : ∀ k ∈ pairs, ∀ q ∈ par, q ≠ owner k →
    ((exceptions k).filter fun x => x ∈ row q).card ≤ 1 := by decide +kernel

structure Data (f : ℕ → ℕ) (L : Block) (k : ℕ) : Prop where
  pair : k ∈ pairs
  lost : k ∈ L
  missing : owner k ∈ L
  only : ∀ q ∈ par, q ∈ L → q = owner k
  inj : Set.InjOn owner (↑(L.erase (owner k)) : Set ℕ)
  active : label f (gap (owner k)) ≠ 0
  regular : ∀ j ∈ L.erase (owner k), j ∈ pairs ∧ label f (tip j) ≠ 0 ∧
    label f (pivot j) = 0 ∧ base j ∈ clean L

lemma mkData (g : State f L H) (hp : p ∈ par) (lp : p ∈ L)
    (only : ∀ q ∈ par, q ∈ L → q = p) (hk : k ∈ below p) (lk : k ∈ L) :
    Data f L k := by
  obtain ⟨kc,kp⟩ := unchild hk
  subst p
  obtain ⟨_,_,inj,ac,ar⟩ := oneSplit g hp lp only
  have kn : k ≠ owner k := Nat.ne_of_gt
    (lt_of_lt_of_le (mem_range.mp hp) (mem_Ico.mp kc).1)
  have km := mem_erase.mpr ⟨kn,lk⟩
  have sk : owner k ∈ touched (L.erase (owner k)) := mem_image_of_mem owner km
  have br := (active_mem.mp (ac ▸ sk)).2
  refine ⟨(ar k km).1,lk,lp,only,inj,br,?_⟩
  intro j hj
  obtain ⟨a,b,c,d⟩ := ar j hj
  exact ⟨a,b,c,OneSimple.liftClean hp d (fun e => untouched d e.symm km)⟩

lemma Data.key (h : Data f L k) : k ∈ L.erase (owner k) := by
  exact mem_erase.mpr ⟨Nat.ne_of_gt (lt_of_lt_of_le (mem_range.mp (own k))
    (mem_Ico.mp h.pair).1),h.lost⟩

lemma Data.reg (h : Data f L k) (eq : q ≠ owner k) : OneSimple.Regular f L q := by
  intro i li iq
  have e : i ≠ owner k := fun a => eq (iq.symm.trans ((congrArg owner a).trans (own_par (own k))))
  have m := mem_erase.mpr ⟨e,li⟩
  obtain ⟨pi,v,_,ci⟩ := h.regular _ m
  refine ⟨pi,ci,⟨li,?_⟩,v⟩
  intro j lj ji
  have n : j ≠ owner k := fun a =>
    eq (iq.symm.trans (ji.symm.trans ((congrArg owner a).trans (own_par (own k)))))
  exact h.inj (mem_erase.mpr ⟨n,lj⟩) m ji

lemma Data.bad (h : Data f L k) (b : ¬ Covered L x) : x ∈ exceptions k := by
  by_contra n
  simp only [exceptions,mem_insert,mem_singleton,not_or] at n
  apply b
  intro q hq xq lq
  obtain rfl := h.only q hq lq
  obtain ⟨j,hj,xj⟩ := child_at (own k) xq n.1
  refine ⟨j,hj,xj,?_⟩
  intro lj
  have ne := Nat.ne_of_gt (lt_of_lt_of_le (mem_range.mp (own k)) (mem_Ico.mp (unchild hj).1).1)
  have e : j = k := h.inj (mem_erase.mpr ⟨ne,lj⟩) h.key (unchild hj).2
  rw [e,pair_row h.pair,mem_insert,mem_singleton] at xj
  exact (not_or.mpr n.2) xj

lemma Data.unique (h : Data f L k) (hq : q ∈ par) (ne : q ≠ owner k)
    (xq : x ∈ row q) (bx : ¬ Covered L x) (yq : y ∈ row q) (by' : ¬ Covered L y) :
    x = y :=
  card_le_one.mp (rare k h.pair q hq ne) _ (mem_filter.mpr ⟨h.bad bx,xq⟩) _
    (mem_filter.mpr ⟨h.bad by',yq⟩)

lemma Data.dark (h : Data f L k) (b : ¬ Covered L x) (z : label f x = 0) :
    x = pivot k := by
  rcases mem_insert.mp (h.bad b) with rfl|u
  · exact (h.active z).elim
  rcases mem_insert.mp u with e|v
  · exact e
  obtain rfl := mem_singleton.mp v
  exact ((h.regular _ h.key).2.1 z).elim

lemma Data.bright (h : Data f L k) (b : ¬ Covered L x) (z : label f x ≠ 0) :
    x = gap (owner k) ∨ x = tip k := by
  rcases mem_insert.mp (h.bad b) with e|u
  · exact Or.inl e
  rcases mem_insert.mp u with rfl|v
  · exact (z (h.regular _ h.key).2.2.1).elim
  · exact Or.inr (mem_singleton.mp v)

end SingleParent

end TapeRigidity.JD04
end

end

/- ChildCover -/
section

noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04

variable {f : ℕ → ℕ} {L K J U V : Block} {H : Family} {p q r i j k x y t : ℕ}

namespace SingleParent

lemma Data.survive (g : State f L H) (h : Data f L k) (hq : q ∈ par)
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

lemma Data.witnesses (g : State f L H) (h : Data f L k) (hq : q ∈ par) (n : q ≠ owner k)
    (u : U ∈ H) (loc : Local q U) (nc : NoChild L q U) (ht : t ∈ rest L q U)
    (b : ¬ Covered L t) (br : label f t ≠ 0) :
    (∃ j ∈ below q, row j ∈ H ∧ U ∩ row j = {t} ∧ ¬ U ⊆ row j) ∧
      ∃ r, q ≠ r ∧ ∃ j ∈ below r, row j ∈ H ∧ t ∈ row j := by
  have a := h.bright b br
  have tu := restSub _ _ _ ht
  have tq := loc.1 tu
  obtain ⟨j,hj,lj,rj,tj⟩ := h.survive g hq n tq a
  obtain ⟨r,hr,rq,rp,tr⟩ := last_neighbor hq (owner k) tq
  obtain ⟨l,hl,_,rl,tl⟩ := h.survive g hr rp tr a
  refine ⟨⟨j,hj,rj,?_,nc _ hj lj⟩,r,rq.symm,l,hl,rl,tl⟩
  apply Subset.antisymm _ (singleton_subset_iff.mpr (mem_inter.mpr ⟨tu,tj⟩))
  intro x hx
  obtain ⟨xu,xj⟩ := mem_inter.mp hx
  apply mem_singleton.mpr
  apply h.unique hq n (loc.1 xu) _ tq b
  intro cov
  have sub := nesting g u loc hj lj (nc _ hj lj) xj xu cov
  exact (mem_sdiff.mp ht).2 (mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨hj,lj,sub⟩,tj⟩)

lemma Data.cleanCase (g : State f L H) (h : Data f L k)
    (u : U ∈ H) (loc : Local q U) (cl : q ∈ clean L)
    (nc : NoChild L q U) : Controlled L U := by
  have hq := clean_sub cl
  have n : q ≠ owner k := fun e => intact cl (e.symm ▸ h.missing)
  have ck := (h.regular _ h.key).2.2.2
  have hk := clean_sub ck
  have classify {x} (hx : x ∈ rest L q U) : x = gap q ∨ ¬ Covered L x := by
    rcases remPoint g u loc hq nc hx with e|⟨j,hj,lj,_⟩|b
    · exact .inl e
    · exact (untouched cl (unchild hj).2 lj).elim
    · exact .inr b
  have z : label f (gap q) = 0 := darkFixed g (mem_union_left _ (mem_image_of_mem gap cl))
  refine ⟨below q ∪ below (base k),union_subset (filter_subset _ _) (filter_subset _ _),
    (card_union_le _ _).trans (by have := sizes.2.2 _ hq; have := sizes.2.2 _ hk; omega),
    (toll_union _ _).trans (by have := toll_below hq; have := toll_below hk; omega),?_⟩
  intro d gd
  rw [guardSumRest U hq gd subset_union_left]
  apply oneUncharged (labelRest g u hq)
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

/- ArmReading -/
section

noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04

variable {f : ℕ → ℕ} {L K J U V : Block} {H : Family} {p q r i j k x y t : ℕ}

lemma signedSide (g : State f L H) (u : U ∈ H) (pi : i ∈ pairs)
    (sl : SingleLoss L i) (cl : base i ∈ clean L)
    (e : extra L i U = {t}) (nz : label f t ≠ 0) :
    gap (owner i) ∈ U ↔ tip i ∉ U := by
  have z : label f (pivot i) = 0 := darkFixed g (mem_union_left _ (mem_image_of_mem gap cl))
  have eq := labelRest g u (own i)
  rw [extraSum pi sl.1 z,e,sum_singleton] at eq
  have bal := labelBalance g pi sl cl
  by_cases a : gap (owner i) ∈ U <;> by_cases b : tip i ∈ U <;>
    simp [restrictTo,a,b,bal,nz] at eq ⊢

lemma noReading (g : State f L H) (u : U ∈ H) (pi : i ∈ pairs)
    (sl : SingleLoss L i) (cl : base i ∈ clean L) (nz : label f (tip i) ≠ 0)
    (cq : q ∈ clean L) (s : extra L i U ⊆ {gap q}) : Controlled L U := by
  have hp := own i
  have hb := baseP pi
  have hq := clean_sub cq
  have z : label f (pivot i) = 0 := darkFixed g (mem_union_left _ (mem_image_of_mem gap cl))
  have ze : ∑ x ∈ extra L i U, label f x = 0 := by
    apply sum_eq_zero
    intro x hx
    rw [mem_singleton.mp (s hx)]
    exact darkFixed g (mem_union_left _ (mem_image_of_mem gap cq))
  have eq : gap (owner i) ∈ U ↔ tip i ∈ U := by
    have a := labelRest g u hp
    rw [extraSum pi sl.1 z,ze,zero_add] at a
    have b := labelBalance g pi sl cl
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

def Outcome (L : Block) (H : Family) (k : ℕ) (U : Block) :=
  Controlled L U ∨ SignedAt L H (tip k) U ∨ SignedAt L H (gap (owner k)) U

lemma Data.broken (g : State f L H) (h : Data f L k) (u : U ∈ H)
    (loc : Local (owner i) U) (n : owner i ≠ owner k)
    (pi : i ∈ pairs) (li : i ∈ L) (nc : NoChild L (owner i) U) :
    Outcome L H k U := by
  obtain ⟨_,cl,sl,nz⟩ := h.reg n i li rfl
  have b {x} (hx : x ∈ extra L i U) := extra_bad g u loc pi sl nc hx
  have inR {x} (hx : x ∈ extra L i U) := loc.1 (restSub _ _ _ (mem_sdiff.mp hx).1)
  by_cases e : ∃ t ∈ extra L i U, label f t ≠ 0
  · obtain ⟨t,ht,br⟩ := e
    have bt := b ht
    have single : extra L i U = {t} := by
      apply Subset.antisymm _ (singleton_subset_iff.mpr ht)
      exact fun x hx => mem_singleton.mpr (h.unique (own i) n (inR hx) (b hx) (inR ht) bt)
    have a : SignedAt L H t U :=
      ⟨i,pi,sl,cl,loc,single,signedSide g u pi sl cl single br,
        h.witnesses g (own i) n u loc nc (mem_sdiff.mp ht).1 bt br⟩
    rcases h.bright bt br with rfl|rfl
    · exact .inr (.inr a)
    · exact .inr (.inl a)
  · push Not at e
    exact .inl (noReading g u pi sl cl nz (h.regular _ h.key).2.2.2
      (fun x hx => mem_singleton.mpr (h.dark (b hx) (e _ hx))))

lemma Data.ownerCase (g : State f L H) (h : Data f L k) (u : U ∈ H)
    (loc : Local (owner i) U) (n : owner i ≠ owner k) (pi : i ∈ pairs)
    (cp : base i ∈ clean L) (xu : pivot i ∈ U) : Outcome L H k U := by
  by_cases nc : NoChild L (owner i) U
  · by_cases a : owner i ∈ touched L
    · obtain ⟨j,lj,ji⟩ := mem_image.mp a
      obtain ⟨pj,_,_,_⟩ := h.reg n j lj ji
      exact h.broken g u (by rw [ji];exact loc) (ji ▸ n) pj lj (by rw [ji];exact nc)
    · exact .inl (h.cleanCase g u loc (mem_sdiff.mpr ⟨own i,a⟩) nc)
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

/- Double -/
section

/- A point shared by the two owners besides the pivot is never a gap.
   If covered, it forces a lost child at the second owner. A two-point
   child there is impossible because the prescribed witness is excluded. -/

noncomputable section
open Finset BalancedCuts
open scoped Classical
namespace TapeRigidity.JD04

variable {f : ℕ → ℕ} {L U : Block} {H : Family} {p k i y : ℕ}

lemma sharedNotGap (pi : i ∈ pairs) (ub : U ⊆ row (owner i))
    (uc : U ⊆ row (owner (mate i))) (yu : y ∈ U) (yn : y ≠ pivot i)
    {q : ℕ} (hq : q ∈ par) : y ≠ gap q :=
  fun e => yn (e.trans (noPivot i pi q hq (e ▸ ub yu) (e ▸ uc yu)))

lemma sharedLost (g : State f L H) (pi : i ∈ pairs)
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
    exact no_corner g u hk hj hq ne qb.symm qc.symm lk n ub uc
      (fun h => xk (h xu)) (fun h => xj (h xu)) (fun h => xq (h xu)) yk yj yq yu cov
  exact ⟨j,hj,lj,yj⟩

lemma sharedNonPair (g : State f L H) (pi : i ∈ pairs)
    (left : ∀ j ∈ below (owner i), j ∈ L → j = i)
    (u : U ∈ H) (ca : Candidate L i U)
    (ub : U ⊆ row (owner i)) (uc : U ⊆ row (owner (mate i)))
    (yu : y ∈ U) (yn : y ≠ pivot i) (cov : Covered L y) :
    ∃ j ∈ below (owner (mate i)), j ∈ L ∧ j ∉ pairs ∧ y ∈ row j := by
  obtain ⟨j,hj,lj,yj⟩ := sharedLost g pi left u ca.2.1 ub uc yu yn cov
  have both {q} (hq : q ∈ par) := sharedNotGap pi ub uc yu yn hq
  have yb := ub yu
  refine ⟨j,hj,lj,?_,yj⟩
  intro pj
  rw [pair_row pj,mem_insert,mem_singleton] at yj
  have e := yj.resolve_left (both (baseP pj))
  obtain ⟨t,_,out⟩ := ca.2.2.2
  rw [avoidShared i pi j pj (unchild hj).2 (e ▸ yb) t] at out
  exact out (e ▸ yu)

lemma doubleOwner (g : State f L H) (hp : p ∈ par) (lp : p ∈ L)
    (only : ∀ q ∈ par, q ∈ L → q = p) (hk : k ∈ below p) (lk : k ∈ L)
    (pi : i ∈ pairs) (li : i ∈ L) (cp : base i ∈ clean L)
    (ip : owner i ≠ p) (mp : owner (mate i) ≠ p)
    (u : U ∈ H) (ca : Candidate L i U)
    (ub : U ⊆ row (owner i)) (uc : U ⊆ row (owner (mate i))) : U ⊆ {pivot i} := by
  obtain ⟨_,_,inj,_,arms⟩ := oneSplit g hp lp only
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
      obtain ⟨j,hj,lj,np,_⟩ := sharedNonPair g pi left u ca ub uc hx ne cov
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
  have z : label f (pivot i) = 0 := darkFixed g (mem_union_left _ (mem_image_of_mem gap cp))
  have h := g.laws _ u
  rw [eq,sum_pair (show pivot i ≠ tip k from gap_tip (baseP pi) (arms _ km).1),z,zero_add] at h
  exact (arms _ km).2.1 h

lemma sharedMany (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (pi : i ∈ pairs) (li : i ∈ L) (u : U ∈ H) (ca : Candidate L i U)
    (ub : U ⊆ row (owner i)) (uc : U ⊆ row (owner (mate i)))
    (yu : y ∈ U) (yn : y ≠ pivot i) :
    ∃ j ∈ below (owner (mate i)), j ∈ L ∧ j ∉ pairs ∧ y ∈ row j := by
  refine sharedNonPair g pi (fun _ h l => su l li (unchild h).2) u ca ub uc yu yn ?_
  by_contra no
  obtain ⟨q,hq,_,e⟩ := uncovered su no
  exact sharedNotGap pi ub uc yu yn hq e

lemma doubleMany (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (pi : i ∈ pairs) (li : i ∈ L)
    (right : ∀ j ∈ below (owner (mate i)), j ∈ L → j ∈ pairs)
    (u : U ∈ H) (ca : Candidate L i U)
    (ub : U ⊆ row (owner i)) (uc : U ⊆ row (owner (mate i))) : U ⊆ {pivot i} := by
  intro y hy
  rw [mem_singleton]
  by_contra ne
  obtain ⟨j,hj,lj,no,_⟩ := sharedMany g su pi li u ca ub uc hy ne
  exact no (right j hj lj)

end TapeRigidity.JD04
end

end

/- ThreeCapacity -/
section

/- Assign a candidate to each arm. When both mates are present, use
   erasure to give the larger index a different candidate. Thus a
   candidate and its pivot together identify the assigned arm. -/

noncomputable section
open Finset BalancedCuts
open scoped Classical
namespace TapeRigidity.JD04

variable {f : ℕ → ℕ} {T L U V W : Block} {H : Family} {p k : ℕ}

set_option maxHeartbeats 3000000 in
lemma mateCount : ∀ p ∈ par, (pairs.filter (fun i => owner (mate i) = p)).card ≤ 2 := by
  decide +kernel

lemma sixEligible (g : State f L H) (hp : p ∈ par) (lp : p ∈ L)
    (only : ∀ q ∈ par, q ∈ L → q = p) (hk : k ∈ below p) (lk : k ∈ L) :
    ∃ T ⊆ L.erase p, 6 ≤ T.card ∧ ∀ i ∈ T, Eligible H L i ∧
      base i ∈ clean L ∧ owner i ≠ p ∧ owner (mate i) ≠ p := by
  obtain ⟨_,size,inj,_,arms⟩ := oneSplit g hp lp only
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

lemma assign (g : State f L H) (ok : ∀ i ∈ T, Eligible H L i) :
    ∃ D : ℕ → Block, (∀ i ∈ T, D i ∈ H ∧ Candidate L i (D i)) ∧
      ∀ i ∈ T, ∀ j ∈ T, D i = D j → pivot i = pivot j → i = j := by
  have first : ∀ i ∈ T, ∃ X ∈ H, Candidate L i X := by
    intro i hi
    obtain ⟨X,hx,c,_⟩ := candidate_for g.recov g.free g.short g.dom (ok i hi) false
    exact ⟨X,hx,c⟩
  choose! C hC cC using first
  have pick : ∀ i ∈ T, ∃ X ∈ H, Candidate L i X ∧ (i < mate i → X = C i) ∧
      (mate i ∈ T → mate i < i → X ≠ C (mate i)) := by
    intro i hi
    by_cases b : mate i ∈ T ∧ mate i < i
    · obtain ⟨X,hx,ne,c⟩ := pair_forces_two g.recov g.free g.short g.dom (ok i hi)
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

lemma atMostTwo (ok : ∀ i ∈ T, Eligible H L i) (all : ∀ i ∈ T, Candidate L i U) :
    (T.image pivot).card ≤ 2 := by
  rcases T.eq_empty_or_nonempty with rfl|⟨i,hi⟩
  · simp
  obtain ⟨q,hq,sub⟩ := (all i hi).parent (ok i hi)
  let S : Block := {gap q,pivot (q+28),pivot (q+56)}
  have incl : T.image pivot ⊆ S := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    have e := parentPivots q hq j (ok j hj).1 (sub (all j hj).2.1)
    simp only [S,mem_insert,mem_singleton]
    exact e.imp_left (congrArg gap)
  have strict : T.image pivot ⊂ S := by
    refine ⟨incl,?_⟩
    intro rev
    obtain ⟨j,hj,e⟩ := mem_image.mp (rev (mem_insert_self _ _))
    have center := armUnique.1 _ (baseP (ok j hj).1) _ hq e
    obtain ⟨k,no,_⟩ := (all j hj).2.2.2
    have hy : Yw j k ∈ S := by cases k <;> simp [Yw,center,S]
    obtain ⟨l,hl,el⟩ := mem_image.mp (rev hy)
    exact no (el ▸ (all l hl).2.1)
  have t := card_lt_card strict
  have n : S.card ≤ 3 := by
    apply le_trans (card_insert_le _ _)
    exact Nat.succ_le_succ ((card_insert_le _ _).trans (by simp))
  omega

end ThreeCapacity

lemma threeCapacity (g : State f L H) (ok : ∀ i ∈ T, Eligible H L i)
    (cover : ∀ i ∈ T, ∀ X ∈ H, Candidate L i X → X = U ∨ X = V ∨ X = W)
    (same : ∀ i ∈ T, ∀ j ∈ T, Candidate L i W → Candidate L j W → pivot i = pivot j) :
    T.card ≤ 5 := by
  obtain ⟨D,hD,inj⟩ := ThreeCapacity.assign g ok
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

/- One -/
section

/- Besides its own gap each parent contains two other gaps. A reading
   charged to a missing gap therefore serves at most one clean pivot.
   Two exceptional points and the rank allowance can account for at
   most five arms, whereas at least six survive the exclusions. -/

noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04

variable {f : ℕ → ℕ} {L K J U V : Block} {H : Family} {p q r i j k x y t : ℕ}

lemma SignedAt.sole (s : SignedAt L H (gap p) U) (hp : p ∈ par) (lp : p ∈ L)
    (ci : base i ∈ clean L) (cj : base j ∈ clean L) (xi : pivot i ∈ U) (xj : pivot j ∈ U) :
    pivot i = pivot j := by
  obtain ⟨a,pa,sl,_,loc,e,_⟩ := s
  have hx : gap p ∈ extra L a U := e.symm ▸ mem_singleton_self _
  have xu := restSub _ _ _ (mem_sdiff.mp hx).1
  have ne : p ≠ owner a := fun e => parentIntact pa sl (e ▸ lp)
  have choices := ManyLocal.gapPositions _ (own a) p hp ne (loc.1 xu)
  have hit {q} (c : q ∈ clean L) (hq : gap q ∈ U) :=
    ManyLocal.gapPositions _ (own a) q (clean_sub c)
      (fun e => untouched c e.symm sl.1) (loc.1 hq)
  have off {q} (c : q ∈ clean L) : gap q ≠ gap p :=
    fun e => intact c ((armUnique.1 _ hp _ (clean_sub c) e.symm) ▸ lp)
  have m := hit ci xi
  have n := hit cj xj
  have b := off ci
  have d := off cj
  unfold pivot
  rcases choices with h|h
  · exact (m.resolve_left (fun t => b (t.trans h.symm))).trans
      (n.resolve_left (fun t => d (t.trans h.symm))).symm
  · exact (m.resolve_right (fun t => b (t.trans h.symm))).trans
      (n.resolve_right (fun t => d (t.trans h.symm))).symm

namespace SingleParent

lemma Data.localCase (g : State f L H) (h : Data f L k)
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
    (fun l => (h.ownerCase g u l ip pi cp xu).resolve_right s)
    (fun l => (h.ownerCase g u l mp (mateP pi) cm xm).resolve_right s)
    (doubleOwner g (own k) h.missing h.only hk h.lost pi li cp ip mp u ca) ca
  intro loc
  exact h.cleanCase g u loc cp (fun _ hj _ sub => gap_miss (baseP pi) hj (sub xu))

lemma Data.impossible (g : State f L H) (h : Data f L k) : False := by
  obtain ⟨T,_,six,ok⟩ := sixEligible g (own k) h.missing h.only (child (pair_kid h.pair)) h.lost
  let C := fun X => X ∈ H ∧ ∃ i ∈ T, Candidate L i X
  have new : ∀ X, C X → X ∈ H ∧ Fresh L X := by
    rintro X ⟨u,_,_,ca⟩
    exact ⟨u,ca.1⟩
  have all : ∀ X, C X → Outcome L H k X := by
    rintro X ⟨u,i,hi,ca⟩
    obtain ⟨e,c,a,b⟩ := ok i hi
    exact h.localCase g e.1 e.2.1 c a b u ca
  have matchAt (t) : ∀ X Y, C X → C Y → SignedAt L H t X → SignedAt L H t Y →
      SameReading L X Y := fun _ _ u v => sameSigned g u.1 v.1
  obtain ⟨U,V,W,cover,s⟩ := coverTwo g new all (matchAt (tip k)) (matchAt (gap (owner k)))
  have bound : T.card ≤ 5 := by
    refine threeCapacity (U := U) (V := V) (W := W) g (fun i hi => (ok i hi).1)
      (fun i hi X u ca => cover X ⟨u,i,hi,ca⟩) ?_
    intro i hi j hj ci cj
    rcases s with rfl|⟨_,sw⟩
    · exact (notMem_empty _ ci.2.1).elim
    · exact sw.sole (own k) h.missing (ok i hi).2.1 (ok j hj).2.1 ci.2.1 cj.2.1
  omega

end SingleParent

theorem oneParent (g : State f L H) (hp : p ∈ par) (lp : p ∈ L)
    (only : ∀ q ∈ par, q ∈ L → q = p) : False := by
  by_cases empty : ∀ i ∈ below p, i ∉ L
  · exact oneSimple g hp lp only empty
  push Not at empty
  obtain ⟨k,hk,lk⟩ := empty
  exact (SingleParent.mkData g hp lp only hk lk).impossible g

end TapeRigidity.JD04
end

end

/- Adaptive -/
section

/- The two owners meet outside the pivot. Every such point works in
   the separation test. Choose the one in the other owner's lost child
   if it exists, so even that child cannot account for a second point
   in a cut lying in both owners. -/

noncomputable section
open Finset BalancedCuts
open scoped Classical
namespace TapeRigidity.JD04

variable {f : ℕ → ℕ} {L U V T : Block} {H : Family} {i j z : ℕ} {k : Bool}

def ZCandidate (L : Block) (i : ℕ) (U : Block) :=
  Fresh L U ∧ pivot i ∈ U ∧
    (U ⊆ row (base i) ∨ U ⊆ row (owner i) ∨ U ⊆ row (owner (mate i))) ∧
    (∃ k : Bool, Yw i k ∉ U) ∧
    (U ⊆ row (owner i) → U ⊆ row (owner (mate i)) → U ⊆ {pivot i})

namespace Adaptive

def shared (i : ℕ) : Block :=
  (row (owner i) ∩ row (owner (mate i))).erase (pivot i)

def word (i z : ℕ) (k : Bool) :=
  (column (pivot i) ^^^ column (Yw i k)) &&& (column (pivot i) ^^^ column z)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 28000000 in
lemma allWords : ∀ i ∈ pairs, ∀ z ∈ shared i, ∀ k : Bool,
    word i z k = 2^i ||| 2^(mate i) := by decide +kernel

lemma shared_mem : z ∈ shared i ↔
    z ≠ pivot i ∧ z ∈ row (owner i) ∧ z ∈ row (owner (mate i)) := by
  rw [shared,mem_erase,mem_inter]

lemma select (su : Set.InjOn owner (↑L : Set ℕ)) (pi : i ∈ pairs) :
    ∃ z ∈ shared i, ∀ j ∈ below (owner (mate i)), j ∈ L →
      ∀ y ∈ shared i, y ∈ row j → y = z := by
  by_cases h : ∃ j ∈ below (owner (mate i)), j ∈ L ∧ ∃ z ∈ shared i, z ∈ row j
  · obtain ⟨j,hj,lj,z,hz,zj⟩ := h
    refine ⟨z,hz,?_⟩
    intro m hm lm y hy ym
    have e := su lm lj ((unchild hm).2.trans (unchild hj).2.symm)
    subst m
    exact transversal (unchild hj).1 (own i)
      (fun e => own_ne pi ((unchild hj).2.symm.trans e).symm)
      ym (shared_mem.mp hy).2.1 zj (shared_mem.mp hz).2.1
  · obtain ⟨_,_,_,zb,zp,zq,_⟩ := Witness.testData i pi false
    refine ⟨Zw i false,shared_mem.mpr ⟨?_,zp,zq⟩,?_⟩
    · exact fun e => zb (e.symm ▸ (memberGap (baseP pi) : pivot i ∈ row (base i)))
    · exact fun j hj lj y hy yj => (h ⟨j,hj,lj,y,hy,yj⟩).elim

def Sep (i z : ℕ) (k : Bool) (U : Block) :=
  (pivot i ∈ U ∧ Yw i k ∉ U ∧ z ∉ U) ∨ (pivot i ∉ U ∧ Yw i k ∈ U ∧ z ∈ U)

lemma oldSep (pi : i ∈ pairs) (hz : z ∈ shared i) (hj : j ∈ rows)
    (h : Sep i z k (row j)) : j = i ∨ j = mate i := by
  have y := (Witness.testData i pi k).1
  have zp := (shared_mem.mp hz).2.1
  have bit : (word i z k).testBit j = true := by
    rw [word,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_xor]
    unfold Sep at h
    rw [← Witness.column_iff (x := pivot i) (gp (baseP pi)) hj,
      ← Witness.column_iff (rowSub (par_rows (baseP pi)) y) hj,
      ← Witness.column_iff (rowSub (par_rows (own i)) zp) hj] at h
    rcases h with ⟨a,b,c⟩ | ⟨a,b,c⟩
    · simp [a,Bool.eq_false_iff.mpr b,Bool.eq_false_iff.mpr c]
    · simp [Bool.eq_false_iff.mpr a,b,c]
  rw [allWords i pi z hz k,Nat.testBit_or,Bool.or_eq_true] at bit
  simpa [Nat.testBit_two_pow,eq_comm] using bit

lemma close (g : State f L H) (ok : Eligible H L i) (hz : z ∈ shared i)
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

lemma erasure (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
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
  obtain ⟨xu,ny,nz,loc⟩ := close g ok hz u (show Sep i z k U from s)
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
    obtain ⟨j,hj,lj,tj⟩ := sharedLost g pi (fun _ h l => su l li (unchild h).2)
      u xu ub uc ht nt cov
    have e := avoid j hj lj t (shared_mem.mpr ⟨nt,ub ht,uc ht⟩) tj
    exact nz (e ▸ ht)

end Adaptive

lemma zCandidate_for (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (ok : Eligible H L i) (k : Bool) :
    ∃ U ∈ H, ZCandidate L i U ∧ Yw i k ∉ U := by
  have ex : ∃ e ∈ H, mate i ∈ L ∨ e = row (mate i) ∨ row (mate i) ∉ H := by
    by_cases h : row (mate i) ∈ H
    · exact ⟨_,h,.inr (.inl rfl)⟩
    · exact ⟨_,ok.2.2.1,.inr (.inr h)⟩
  obtain ⟨e,he,em⟩ := ex
  obtain ⟨U,h,m⟩ := Adaptive.erasure g su ok k he em
  exact ⟨U,(mem_erase.mp h).2,m⟩

lemma zPair_forces_two (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (ok : Eligible H L i) (li : mate i ∈ L) (u : U ∈ H) :
    ∃ V ∈ H, V ≠ U ∧ ZCandidate L i V := by
  obtain ⟨V,v,cv,_⟩ := Adaptive.erasure g su ok false u (.inl li)
  exact ⟨V,(mem_erase.mp v).2,(mem_erase.mp v).1,cv⟩

lemma ZCandidate.parent (ok : Eligible H L i) (h : ZCandidate L i U) :
    ∃ p ∈ par, U ⊆ row p := by
  rcases h.2.2.1 with a|a|a
  · exact ⟨_,baseP ok.1,a⟩
  · exact ⟨_,own i,a⟩
  · exact ⟨_,own (mate i),a⟩

theorem zCapacity (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (ok : ∀ i ∈ T, Eligible H L i)
    (single : ∀ i ∈ T, ∀ j ∈ T, ∀ U ∈ H, ∀ V ∈ H,
        ZCandidate L i U → ZCandidate L j V → U = V) : T.card ≤ 2 := by
  rcases T.eq_empty_or_nonempty with rfl|⟨i,hi⟩
  · simp
  obtain ⟨U,u,cu,_⟩ := zCandidate_for g su (ok _ hi) false
  obtain ⟨p,hp,up⟩ := cu.parent (ok _ hi)
  have distinct : Set.InjOn pivot (↑T : Set ℕ) := by
    intro j hj k hk eq
    have pj := (ok j hj).1
    have pk := (ok k hk).1
    have b := armUnique.1 _ (baseP pk) _ (baseP pj) eq.symm
    rcases armOptions pj pk b with s|s
    · exact s.symm
    have m : mate j ∈ L := s ▸ (ok k hk).2.1
    obtain ⟨V,v,ne,cv⟩ := zPair_forces_two g su (ok _ hj) m u
    exact (ne (single j hj i hi V v U u cv cu)).elim
  have data (j : ℕ) (hj : j ∈ T) (k : Bool) : pivot j ∈ U ∧ Yw j k ∉ U := by
    obtain ⟨V,v,cv,out⟩ := zCandidate_for g su (ok _ hj) k
    rw [single i hi j hj U u V v cu cv]
    exact ⟨cv.2.1,out⟩
  have inU (j : ℕ) (hj : j ∈ T) := (data _ hj false).1
  have possible (j : ℕ) (hj : j ∈ T) :=
    parentPivots p hp j (ok _ hj).1 (up (inU _ hj))
  rw [← card_image_of_injOn distinct]
  by_cases center : ∃ j ∈ T, base j = p
  · obtain ⟨j,hj,hjp⟩ := center
    have n₁ : pivot (p+28) ∉ U := by simpa [Yw,hjp] using (data _ hj false).2
    have n₂ : pivot (p+56) ∉ U := by simpa [Yw,hjp] using (data _ hj true).2
    have sub : T.image pivot ⊆ {gap p} := by
      intro x hx
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
      rcases possible _ ht with h|h|h
      · exact mem_singleton.mpr (congrArg gap h)
      · exact (n₁ (h ▸ inU _ ht)).elim
      · exact (n₂ (h ▸ inU _ ht)).elim
    exact (card_le_card sub).trans (by simp)
  · have sub : T.image pivot ⊆ {pivot (p+28),pivot (p+56)} := by
      intro x hx
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
      rw [mem_insert,mem_singleton]
      exact (possible _ ht).resolve_left fun h => center ⟨t,ht,h⟩
    exact (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))

theorem zTwoCandidates (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (ok : ∀ i ∈ T, Eligible H L i) (many : 2 < T.card) :
    ∃ i ∈ T, ∃ j ∈ T, ∃ U ∈ H, ∃ V ∈ H,
      U ≠ V ∧ ZCandidate L i U ∧ ZCandidate L j V := by
  by_contra no
  apply many.not_ge
  apply zCapacity g su ok
  intro i hi j hj U u V v a b
  by_contra ne
  exact no ⟨i,hi,j,hj,U,u,V,v,ne,a,b⟩

end TapeRigidity.JD04

end

end

/- AdaptiveLocal -/
section

/- A local cut in the mate's owner contains the whole mate whenever
   the mate survives. The tip then gives a common private witness
   forcing all such cuts at that pivot to be nested. -/

noncomputable section
open Finset BalancedCuts
open scoped Classical
namespace TapeRigidity.JD04

variable {f : ℕ → ℕ} {L U V : Block} {H : Family} {i : ℕ}

lemma ZCandidate.sites (pi : i ∈ pairs) (ca : ZCandidate L i U) :
    U ⊆ {pivot i} ∨ Local (base i) U ∨ Local (owner i) U ∨ Local (owner (mate i)) U := by
  obtain ⟨_,xu,loc,_,both⟩ := ca
  by_cases small : U ⊆ {pivot i}
  · exact .inl small
  right
  have left (s : U ⊆ row (base i)) (t : U ⊆ row (owner i)) : False :=
    small (fun _ hx => mem_singleton.mpr (privateEdge pi (s hx) (t hx)))
  have right (s : U ⊆ row (base i)) (t : U ⊆ row (owner (mate i))) : False := by
    apply small
    intro y hy
    rw [mem_singleton,← pivot_mate pi]
    exact privateEdge (mateP pi) (by rw [sameBase pi];exact s hy) (t hy)
  have pick {q} (hq : q ∈ par) (sub : U ⊆ row q) :
      q = base i ∨ q = owner i ∨ q = owner (mate i) := by
    have h := stems_mem.mpr ⟨hq,sub xu⟩
    simpa only [pivotStems pi,mem_insert,mem_singleton] using h
  rcases loc with s|s|s
  · refine .inl ⟨s,?_⟩
    intro q hq h
    rcases pick hq h with e|e|e
    · exact e
    · exact (left s (e ▸ h)).elim
    · exact (right s (e ▸ h)).elim
  · refine .inr (.inl ⟨s,?_⟩)
    intro q hq h
    rcases pick hq h with e|e|e
    · exact (left (e ▸ h) s).elim
    · exact e
    · exact (small (both s (e ▸ h))).elim
  · refine .inr (.inr ⟨s,?_⟩)
    intro q hq h
    rcases pick hq h with e|e|e
    · exact (right (e ▸ h) s).elim
    · exact (small (both (e ▸ h) s)).elim
    · exact e

lemma pivotNoChild (pi : i ∈ pairs) (xu : pivot i ∈ U)
    (nu : Fresh L U) (loc : Local (owner i) U) : NoChild L (owner i) U := by
  intro j hj nj sub
  have e := child_unique hj (child (pair_kid pi)) (sub xu) (in_pair pi).1
  subst j
  have tu : tip i ∈ U := by
    by_contra h
    apply base_ne pi
    apply loc.2 _ (baseP pi)
    intro x hx
    have t := sub hx
    rw [pair_row pi,mem_insert,mem_singleton] at t
    rw [t.resolve_right (fun e => h (e ▸ hx))]
    exact memberGap (baseP pi)
  apply nu i (kids_rows (pair_kid pi)) nj
  exact Subset.antisymm (by rw [pair_row pi];exact insert_subset xu (singleton_subset_iff.mpr tu)) sub

lemma zCases (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (br : ∀ p ∈ touched L, label f (gap p) ≠ 0) (pi : i ∈ pairs)
    (cp : base i ∈ clean L) (u : U ∈ H) (ca : ZCandidate L i U) :
    Controlled L U ∨ (Local (owner i) U ∧ NoChild L (owner i) U) ∨
      (Local (owner (mate i)) U ∧ NoChild L (owner (mate i)) U ∧ owner (mate i) ∈ touched L) := by
  have xu := ca.2.1
  rcases ca.sites pi with small|loc|loc|loc
  · have fx : pivot i ∈ fixed L := mem_union_left _ (mem_image_of_mem gap cp)
    exact .inl (controlledFixed (small.trans (singleton_subset_iff.mpr fx))
      (show U ⊆ {pivot i,pivot i} from fun _ h => mem_insert_of_mem (small h)))
  · have nc : NoChild L (base i) U := fun _ hj _ s => gap_miss (baseP pi) hj (s xu)
    left
    apply ManyLocal.cleanCase g su br u loc cp nc
    obtain ⟨k,h⟩ := ca.2.2.2.1
    cases k
    · change pivot (base i+28) ∉ U at h
      exact .inl (fun _ hx _ e => h (e ▸ hx))
    · change pivot (base i+56) ∉ U at h
      exact .inr (fun _ hx _ e => h (e ▸ hx))
  · exact .inr (.inl ⟨loc,pivotNoChild pi xu ca.1 loc⟩)
  · have mi := mateP pi
    have xm : pivot (mate i) ∈ U := by rw [pivot_mate pi];exact xu
    have cm : base (mate i) ∈ clean L := by rw [sameBase pi];exact cp
    by_cases h : owner (mate i) ∈ touched L
    · exact .inr (.inr ⟨loc,pivotNoChild mi xm ca.1 loc,h⟩)
    have cl : owner (mate i) ∈ clean L := mem_sdiff.mpr ⟨own _,h⟩
    exact .inl (ManyLocal.mateCase g su br mi cm (intact cl)
      (fun _ lj e => (untouched cl e lj).elim)
      (fun lm => (untouched cl rfl lm).elim) u loc xm)

lemma zMateRow (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (pi : i ∈ pairs) (cp : base i ∈ clean L) (mi : mate i ∉ L)
    (u : U ∈ H) (ca : ZCandidate L i U) (lu : Local (owner (mate i)) U) :
    row (mate i) ⊆ U := by
  have p := mateP pi
  have h := child (pair_kid p)
  have x : pivot (mate i) ∈ U := by rw [pivot_mate pi];exact ca.2.1
  have c : base (mate i) ∈ clean L := by rw [sameBase pi];exact cp
  exact nesting g u lu h mi (pivotNoChild p x ca.1 lu _ h mi)
    (in_pair p).1 x (ManyLocal.pivotCovered su c)

lemma zQNested (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (ok : Eligible H L i) (cp : base i ∈ clean L) (mi : mate i ∉ L)
    (u : U ∈ H) (v : V ∈ H) (ca : ZCandidate L i U) (cb : ZCandidate L i V)
    (lu : Local (owner (mate i)) U) (lv : Local (owner (mate i)) V) : U ⊆ V ∨ V ⊆ U := by
  obtain ⟨pi,_,hb,hp,_⟩ := ok
  have pm := mateP pi
  have qb : owner (mate i) ≠ base i := by rw [← sameBase pi];exact (base_ne pm).symm
  obtain ⟨y,ym,yb,yp⟩ := separate_child (pair_kid pm) (baseP pi) (own i)
    qb (own_ne pi).symm (in_pair pm).1
    (by rw [pivot_mate pi];exact memberGap (baseP pi))
    (by rw [pivot_mate pi];exact in_owner pi)
  exact weak_same_nested g.dom g.free u v lu.1 lv.1 (own _) (baseP pi) (own i)
    qb (own_ne pi).symm (base_ne pi) hb hp ca.2.1 cb.2.1 (memberGap (baseP pi)) (in_owner pi)
    ⟨y,zMateRow g su pi cp mi u ca lu ym,yb,yp⟩
    ⟨y,zMateRow g su pi cp mi v cb lv ym,yb,yp⟩

end TapeRigidity.JD04
end

end

/- ManySigned -/
section

/- Each regular owner has at most one uncovered point. If a local
   candidate splits a child there, the uncovered point determines the
   reading after fixing the whole children. -/

noncomputable section
open Finset BalancedCuts
open scoped Classical
namespace TapeRigidity.JD04.ManySigned

variable {f : ℕ → ℕ} {L U V T : Block} {H : Family} {i j p q x y t : ℕ}

lemma unique (su : Set.InjOn owner (↑L : Set ℕ)) (pi : i ∈ pairs)
    (sl : SingleLoss L i) (cp : base i ∈ clean L)
    (hx : x ∈ row (owner i)) (bx : ¬ Covered L x)
    (hy : y ∈ row (owner i)) (by' : ¬ Covered L y) : x = y := by
  have c := ManyLocal.pivotCovered su cp
  have a := ManyLocal.twoPositions su (own i) (parentIntact pi sl) hx bx
  have b := ManyLocal.twoPositions su (own i) (parentIntact pi sl) hy by'
  rcases ManyLocal.pairIndex pi rfl with e|e
  · rw [e] at c
    exact (a.resolve_left (fun h => bx (h.symm ▸ c))).trans
      (b.resolve_left (fun h => by' (h.symm ▸ c))).symm
  · rw [e] at c
    exact (a.resolve_right (fun h => bx (h.symm ▸ c))).trans
      (b.resolve_right (fun h => by' (h.symm ▸ c))).symm

def At (L : Block) (H : Family) (t : ℕ) (U : Block) : Prop :=
  ∃ i, i ∈ pairs ∧ SingleLoss L i ∧ base i ∈ clean L ∧ Local (owner i) U ∧
    extra L i U = {t} ∧ (gap (owner i) ∈ U ↔ tip i ∉ U) ∧
    ∃ j ∈ below (owner i), row j ∈ H ∧ U ∩ row j = {t} ∧ ¬ U ⊆ row j

/- A second parent through the gap either survives or supplies a
   surviving child at the gap. Both alternatives force nesting. -/
lemma nested (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ)) (hp : p ∈ par)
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

lemma same (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ)) (hp : p ∈ par)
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
  have nest := nested g su hp u v lu lv hj rj ju kv uj vk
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

lemma witness (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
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
  have sub := nesting g u loc hj lj (nc _ hj lj) xj xu cov
  exact (mem_sdiff.mp ht).2 (mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨hj,lj,sub⟩,tj⟩)

lemma At.sole (s : At L H (gap p) U) (hp : p ∈ par) (lp : p ∈ L)
    (ci : base i ∈ clean L) (cj : base j ∈ clean L) (xi : pivot i ∈ U) (xj : pivot j ∈ U) :
    pivot i = pivot j := by
  obtain ⟨a,pa,sl,_,loc,e,_⟩ := s
  have hx : gap p ∈ extra L a U := e.symm ▸ mem_singleton_self _
  have xu := restSub _ _ _ (mem_sdiff.mp hx).1
  have ne : p ≠ owner a := fun e => parentIntact pa sl (e ▸ lp)
  have choices := ManyLocal.gapPositions _ (own a) p hp ne (loc.1 xu)
  have hit {q} (c : q ∈ clean L) (hq : gap q ∈ U) :=
    ManyLocal.gapPositions _ (own a) q (clean_sub c)
      (fun e => untouched c e.symm sl.1) (loc.1 hq)
  have off {q} (c : q ∈ clean L) : gap q ≠ gap p :=
    fun e => intact c ((armUnique.1 _ hp _ (clean_sub c) e.symm) ▸ lp)
  have m := hit ci xi
  have n := hit cj xj
  have b := off ci
  have d := off cj
  unfold pivot
  rcases choices with h|h
  · exact (m.resolve_left (fun t => b (t.trans h.symm))).trans
      (n.resolve_left (fun t => d (t.trans h.symm))).symm
  · exact (m.resolve_right (fun t => b (t.trans h.symm))).trans
      (n.resolve_right (fun t => d (t.trans h.symm))).symm

lemma broken (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (br : ∀ p ∈ touched L, label f (gap p) ≠ 0)
    (pi : i ∈ pairs) (li : i ∈ L) (cp : base i ∈ clean L)
    (u : U ∈ H) (loc : Local (owner i) U) (nc : NoChild L (owner i) U) :
    Controlled L U ∨ ∃ p ∈ par ∩ L, At L H (gap p) U := by
  have sl := singleOfInj su li
  have bad {x} (hx : x ∈ extra L i U) := extra_bad g u loc pi sl nc hx
  have inR {x} (hx : x ∈ extra L i U) := loc.1 (restSub _ _ _ (mem_sdiff.mp hx).1)
  rcases (extra L i U).eq_empty_or_nonempty with e|⟨t,ht⟩
  · have nz : label f (tip i) ≠ 0 := by
      intro z
      apply br (owner i) (mem_image_of_mem owner li)
      simpa only [z,add_zero] using labelBalance g pi sl cp
    exact .inl (noReading g u pi sl cp nz cp (by rw [e];exact empty_subset _))
  have bt := bad ht
  have single : extra L i U = {t} := by
    apply Subset.antisymm _ (singleton_subset_iff.mpr ht)
    exact fun x hx => mem_singleton.mpr (unique su pi sl cp (inR hx) (bad hx) (inR ht) bt)
  have a : At L H t U :=
    ⟨i,pi,sl,cp,loc,single,signedSide g u pi sl cp single (ManyLocal.lit su br bt),
      witness g su pi sl cp u loc nc (mem_sdiff.mp ht).1 bt⟩
  obtain ⟨p,hp,lp,rfl⟩ := uncovered su bt
  exact .inr ⟨p,mem_inter.mpr ⟨hp,lp⟩,a⟩

lemma outcome (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (br : ∀ p ∈ touched L, label f (gap p) ≠ 0)
    (pi : i ∈ pairs) (li : i ∈ L) (cp : base i ∈ clean L)
    (regQ : ∀ j ∈ L, owner j = owner (mate i) → j ∈ pairs ∧ base j ∈ clean L)
    (u : U ∈ H) (ca : ZCandidate L i U) :
    Controlled L U ∨ ∃ p ∈ par ∩ L, At L H (gap p) U := by
  rcases zCases g su br pi cp u ca with c|⟨l,n⟩|⟨l,n,t⟩
  · exact .inl c
  · exact broken g su br pi li cp u l n
  · obtain ⟨j,lj,e⟩ := mem_image.mp t
    obtain ⟨pj,cj⟩ := regQ j lj e
    rw [← e] at l n
    exact broken g su br pj lj cj u l n



lemma assign (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ)) (ok : ∀ i ∈ T, Eligible H L i) :
    ∃ D : ℕ → Block, (∀ i ∈ T, D i ∈ H ∧ ZCandidate L i (D i)) ∧
      ∀ i ∈ T, ∀ j ∈ T, D i = D j → pivot i = pivot j → i = j := by
  have first : ∀ i ∈ T, ∃ X ∈ H, ZCandidate L i X := by
    intro i hi
    obtain ⟨X,hx,c,_⟩ := zCandidate_for g su (ok i hi) false
    exact ⟨X,hx,c⟩
  choose! C hC cC using first
  have pick : ∀ i ∈ T, ∃ X ∈ H, ZCandidate L i X ∧ (i < mate i → X = C i) ∧
      (mate i ∈ T → mate i < i → X ≠ C (mate i)) := by
    intro i hi
    by_cases b : mate i ∈ T ∧ mate i < i
    · obtain ⟨X,hx,ne,c⟩ := zPair_forces_two g su (ok i hi)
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

lemma atMostTwo (ok : ∀ i ∈ T, Eligible H L i) (all : ∀ i ∈ T, ZCandidate L i U) :
    (T.image pivot).card ≤ 2 := by
  rcases T.eq_empty_or_nonempty with rfl|⟨i,hi⟩
  · simp
  obtain ⟨q,hq,sub⟩ := (all i hi).parent (ok i hi)
  let S : Block := {gap q,pivot (q+28),pivot (q+56)}
  have incl : T.image pivot ⊆ S := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    have e := parentPivots q hq j (ok j hj).1 (sub (all j hj).2.1)
    simp only [S,mem_insert,mem_singleton]
    exact e.imp_left (congrArg gap)
  have strict : T.image pivot ⊂ S := by
    refine ⟨incl,?_⟩
    intro rev
    obtain ⟨j,hj,e⟩ := mem_image.mp (rev (mem_insert_self _ _))
    have center := armUnique.1 _ (baseP (ok j hj).1) _ hq e
    obtain ⟨k,no⟩ := (all j hj).2.2.2.1
    have hy : Yw j k ∈ S := by cases k <;> simp [Yw,center,S]
    obtain ⟨l,hl,el⟩ := mem_image.mp (rev hy)
    exact no (el ▸ (all l hl).2.1)
  have t := card_lt_card strict
  have n : S.card ≤ 3 := by
    apply le_trans (card_insert_le _ _)
    exact Nat.succ_le_succ ((card_insert_le _ _).trans (by simp))
  omega


/- Choose one representative for each exceptional point used by a
   candidate. Outside those representatives, the rank bound allows a
   single further candidate. -/
lemma cover (g : State f L H) {M : Block} (small : M.card ≤ 16)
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
  exact uniqueModulo g (size.trans small) extras (good U cu).1 (good V cv).1
    (good U cu).2 (good V cv).2 uz vz (dep cu) (dep cv)

lemma count (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (ok : ∀ i ∈ T, Eligible H L i)
    {M : Block} (small : M.card ≤ 16) {A : ℕ → Block → Prop}
    (outcomes : ∀ i ∈ T, ∀ U ∈ H, ZCandidate L i U → Controlled L U ∨ ∃ p ∈ M, A p U)
    (same : ∀ p ∈ M, ∀ U ∈ H, ∀ V ∈ H, A p U → A p V → SameReading L U V)
    (sole : ∀ p ∈ M, ∀ U, A p U → ∀ i ∈ T, ∀ j ∈ T,
      ZCandidate L i U → ZCandidate L j U → pivot i = pivot j) :
    T.card ≤ M.card + 2 := by
  let C := fun U => U ∈ H ∧ ∃ i ∈ T, ZCandidate L i U
  have good : ∀ U, C U → U ∈ H ∧ Fresh L U := by
    rintro U ⟨u,_,_,ca⟩
    exact ⟨u,ca.1⟩
  have casesU : ∀ U, C U → Controlled L U ∨ ∃ p ∈ M, A p U := by
    rintro U ⟨u,i,hi,ca⟩
    exact outcomes i hi U u ca
  obtain ⟨Z,size,trace,agree⟩ := cover g small good casesU
    (fun p hp U V cu cv => same p hp U cu.1 V cv.1)
  obtain ⟨D,hD,inj⟩ := assign g su ok
  let S (X : Block) := T.filter fun i => D i = X
  have sub (X : Block) : S X ⊆ T := filter_subset _ _
  have cand {X : Block} {i : ℕ} (hi : i ∈ S X) : ZCandidate L i X :=
    (mem_filter.mp hi).2 ▸ (hD i (sub X hi)).2
  have two (X : Block) : (S X).card ≤ 2 := by
    have e : Set.InjOn pivot (↑(S X) : Set ℕ) := fun i hi j hj =>
      inj i (sub X hi) j (sub X hj) ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
    rw [← card_image_of_injOn e]
    exact atMostTwo (fun i hi => ok i (sub X hi)) (fun _ hi => cand hi)
  have one : ∀ X ∈ Z, (S X).card ≤ 1 := by
    intro X hx
    obtain ⟨p,hp,a⟩ := trace _ hx
    apply card_le_one.mpr
    intro i hi j hj
    exact inj i (sub X hi) j (sub X hj) ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
      (sole p hp X a i (sub X hi) j (sub X hj) (cand hi) (cand hj))
  obtain ⟨X,_,rep⟩ := oneRep (fun U => C U ∧ U ∉ Z)
  have incl : T ⊆ Z.biUnion S ∪ S X := by
    intro i hi
    by_cases z : D i ∈ Z
    · exact mem_union_left _ (mem_biUnion.mpr ⟨D i,z,mem_filter.mpr ⟨hi,rfl⟩⟩)
    have ci : C (D i) := ⟨(hD i hi).1,i,hi,(hD i hi).2⟩
    obtain ⟨cx,nx⟩ := rep _ ⟨ci,z⟩
    exact mem_union_right _ (mem_filter.mpr ⟨hi,agree _ _ ci cx z nx⟩)
  have many : (Z.biUnion S).card ≤ M.card := by
    apply le_trans card_biUnion_le
    apply le_trans (sum_le_sum one)
    simpa using size
  exact (card_le_card incl).trans ((card_union_le _ _).trans (Nat.add_le_add many (two X)))

theorem bound (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (ok : ∀ i ∈ T, Eligible H L i) (cl : ∀ i ∈ T, base i ∈ clean L)
    (outcomes : ∀ i ∈ T, ∀ U ∈ H, ZCandidate L i U →
      Controlled L U ∨ ∃ p ∈ par ∩ L, At L H (gap p) U) :
    T.card ≤ (par ∩ L).card + 2 := by
  have sm : (par ∩ L).card ≤ 16 :=
    (card_le_card inter_subset_right).trans (g.ten.trans (by decide))
  refine count (A := fun p => At L H (gap p)) g su ok sm outcomes
    (fun _ hp _ u _ v => same g su (mem_inter.mp hp).1 u v) ?_
  intro p hp U a i hi j hj ci cj
  exact a.sole (mem_inter.mp hp).1 (mem_inter.mp hp).2 (cl _ hi) (cl _ hj) ci.2.1 cj.2.1

end TapeRigidity.JD04.ManySigned
end

end

/- Decomp -/
section

noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04

variable {f : ℕ → ℕ} {L J K U V T W : Block} {H : Family} {p i : ℕ} {d : Signal}

/- Disjoint unions of intact rows are silent. After adjoining uncovered
   gaps, either orientation of the cut is measured by the same gap sum
   up to sign. The children to reserve depend only on the missing parents. -/

def wideKids (L : Block) := (par ∩ L).biUnion below

def carrierRows (L : Block) := (par \ L) ∪ wideKids L

structure Decomp (L U J T : Block) : Prop where
  rows : J ⊆ carrierRows L
  disjoint : Set.PairwiseDisjoint (↑J : Set ℕ) row
  gaps : T ⊆ par ∩ L
  separate : Disjoint (J.biUnion row) (T.image gap)
  face : U = J.biUnion row ∪ T.image gap ∨ pts \ U = J.biUnion row ∪ T.image gap

lemma mem_wideKids : i ∈ wideKids L ↔ i ∈ kids ∧ owner i ∈ L := by
  constructor
  · intro h
    obtain ⟨p,hp,hi⟩ := mem_biUnion.mp h
    obtain ⟨ki,ip⟩ := unchild hi
    exact ⟨ki,ip.symm ▸ (mem_inter.mp hp).2⟩
  · rintro ⟨ki,li⟩
    exact mem_biUnion.mpr ⟨owner i,mem_inter.mpr ⟨own i,li⟩,child ki⟩

lemma mem_carrierRows : i ∈ carrierRows L ↔
    (i ∈ par ∧ i ∉ L) ∨ (i ∈ kids ∧ owner i ∈ L) := by
  rw [carrierRows,mem_union,mem_sdiff,mem_wideKids]

lemma wideKids_sub (L : Block) : wideKids L ⊆ kids :=
  fun _ hi => (mem_wideKids.mp hi).1

lemma wideKids_card (L : Block) : (wideKids L).card ≤ (par ∩ L).card * 6 := by
  apply card_biUnion_le.trans
  exact (sum_le_card_nsmul _ (fun p => (below p).card) 6
    (fun p hp => sizes.2.2 p (mem_inter.mp hp).1)).trans (by rw [smul_eq_mul])

lemma wideKids_toll (L : Block) : toll (wideKids L) ≤ (par ∩ L).card * 19 := by
  suffices a : ∀ B : Block, B ⊆ par → toll (B.biUnion below) ≤ B.card * 19 from
    a _ inter_subset_left
  intro B
  induction B using Finset.induction_on with
  | empty => simp [toll]
  | @insert p B hp ih =>
    intro s
    rw [biUnion_insert,card_insert_of_notMem hp]
    obtain ⟨m,k⟩ := insert_subset_iff.mp s
    exact (toll_union _ _).trans (by have := ih k;have := toll_below m;omega)

lemma wideKid_kept (su : Set.InjOn owner (↑L : Set ℕ)) (hi : i ∈ wideKids L) : i ∉ L := by
  intro li
  obtain ⟨ki,lo⟩ := mem_wideKids.mp hi
  have e : i = owner i := su li lo (own_par (own i)).symm
  exact Nat.not_le_of_lt (mem_range.mp (own i)) (e ▸ (mem_Ico.mp ki).1)

lemma carrier_label (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (i : ℕ) (hi : i ∈ carrierRows L) : ∑ x ∈ row i, label f x = 0 := by
  apply g.laws
  rcases mem_union.mp hi with a|a
  · exact g.ret _ (par_rows (mem_sdiff.mp a).1) (mem_sdiff.mp a).2
  · exact g.ret _ (kids_rows (wideKids_sub L a)) (wideKid_kept su a)

lemma carrier_signal (su : Set.InjOn owner (↑L : Set ℕ)) (gd : Guard L (wideKids L) d)
    (i : ℕ) (hi : i ∈ carrierRows L) : ∑ x ∈ row i, d x = 0 := by
  rcases mem_union.mp hi with a|a
  · exact gd.parents _ (mem_sdiff.mp a).1 (mem_sdiff.mp a).2
  · exact gd.children _ a (wideKid_kept su a)

lemma gap_total_of_carriers {G : Type} [AddCommMonoid G] (w : ℕ → G)
    (zero : ∀ i ∈ carrierRows L, ∑ x ∈ row i, w x = 0)
    (all : ∑ p ∈ par, ∑ x ∈ row p, w x = 0) : ∑ p ∈ par ∩ L, w (gap p) = 0 := by
  calc
    _ = ∑ p ∈ par ∩ L, ∑ x ∈ row p, w x := by
      apply sum_congr rfl
      intro p hp
      rw [kids_total w (mem_inter.mp hp).1,
        sum_eq_zero (fun i hi => zero i (mem_union_right _ (mem_biUnion.mpr ⟨p,hp,hi⟩))),add_zero]
    _ = ∑ p ∈ par, ∑ x ∈ row p, w x := by
      apply sum_subset inter_subset_left
      exact fun p hp hn => zero p (mem_union_left _
        (mem_sdiff.mpr ⟨hp,fun h => hn (mem_inter.mpr ⟨hp,h⟩)⟩))
    _ = 0 := all

lemma label_gap_total (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ)) :
    ∑ p ∈ par ∩ L, label f (gap p) = 0 :=
  gap_total_of_carriers (label f) (carrier_label g su) (parentLabels g)

lemma signal_gap_total (su : Set.InjOn owner (↑L : Set ℕ)) (gd : Guard L (wideKids L) d) :
    ∑ p ∈ par ∩ L, d (gap p) = 0 :=
  gap_total_of_carriers d (carrier_signal su gd) (by rw [sum_parents,gd.total,mul_zero])

def SignedEq {G : Type} [AddCommGroup G] (a b : G) := a = b ∨ a = -b

lemma SignedEq.symm {G : Type} [AddCommGroup G] {a b : G} (e : SignedEq a b) :
    SignedEq b a := by
  rcases e with h|h
  · exact .inl h.symm
  · exact .inr (by rw [h,neg_neg])

lemma SignedEq.trans {G : Type} [AddCommGroup G] {a b c : G}
    (e : SignedEq a b) (k : SignedEq b c) : SignedEq a c := by
  rcases e with h|h
  · rwa [h]
  rcases k with r|r
  · exact .inr (by rw [h,r])
  · exact .inl (by rw [h,r,neg_neg])

lemma SignedEq.zero {G : Type} [AddCommGroup G] {a b : G}
    (e : SignedEq a b) (z : b = 0) : a = 0 := by
  rcases e with h|h <;> simp [h,z]

lemma Decomp.reading {G : Type} [AddCommGroup G] (h : Decomp L U J T)
    (dom : U ⊆ pts) (w : ℕ → G) (zero : ∀ i ∈ carrierRows L, ∑ x ∈ row i, w x = 0)
    (all : ∑ x ∈ pts, w x = 0) : SignedEq (∑ x ∈ U, w x) (∑ p ∈ T, w (gap p)) := by
  have inj : Set.InjOn gap (↑T : Set ℕ) := fun p hp q hq =>
    armUnique.1 p (mem_inter.mp (h.gaps hp)).1 q (mem_inter.mp (h.gaps hq)).1
  have side : ∑ x ∈ J.biUnion row ∪ T.image gap, w x = ∑ p ∈ T, w (gap p) := by
    rw [sum_union h.separate,sum_biUnion h.disjoint,
      sum_eq_zero (fun i hi => zero i (h.rows hi)),zero_add,sum_image inj]
  rcases h.face with e|e
  · exact .inl (by rw [e,side])
  · rw [← e,sum_sdiff_eq_sub dom,all,zero_sub] at side
    exact .inr (by rw [← side,neg_neg])

lemma Decomp.silent (h : Decomp L U J T) (g : State f L H)
    (su : Set.InjOn owner (↑L : Set ℕ)) (u : U ∈ H) : ∑ p ∈ T, label f (gap p) = 0 :=
  (h.reading (mem_powerset.mp (g.dom u)) _ (carrier_label g su) (totalLabel g)).symm.zero
    (g.laws _ u)

lemma Decomp.sign (h : Decomp L U J T) (su : Set.InjOn owner (↑L : Set ℕ))
    (dom : U ⊆ pts) (gd : Guard L (wideKids L) d) :
    SignedEq (∑ x ∈ U, d x) (∑ p ∈ T, d (gap p)) :=
  h.reading dom d (carrier_signal su gd) gd.total

lemma not_one_gap (br : ∀ p ∈ touched L, label f (gap p) ≠ 0)
    (sub : T ⊆ par ∩ L) (zero : ∑ p ∈ T, label f (gap p) = 0) : T.card ≠ 1 := by
  intro one
  obtain ⟨p,rfl⟩ := card_eq_one.mp one
  obtain ⟨hp,lp⟩ := mem_inter.mp (sub (mem_singleton_self _))
  apply br p (mem_image.mpr ⟨p,lp,own_par hp⟩)
  simpa using zero

lemma Decomp.cases (h : Decomp L U J T) (g : State f L H)
    (su : Set.InjOn owner (↑L : Set ℕ)) (br : ∀ p ∈ touched L, label f (gap p) ≠ 0)
    (u : U ∈ H) (m : (par ∩ L).card ≤ 4) :
    T = ∅ ∨ T = par ∩ L ∨ ((par ∩ L).card = 4 ∧ T.card = 2) := by
  have z := h.silent g su u
  have a := not_one_gap br h.gaps z
  have b := not_one_gap br (T := (par ∩ L) \ T) sdiff_subset (by
    rw [sum_sdiff_eq_sub h.gaps,label_gap_total g su,z,sub_zero])
  have c := card_sdiff_add_card_eq_card h.gaps
  by_cases low : T.card = 0
  · exact .inl (card_eq_zero.mp low)
  by_cases high : ((par ∩ L) \ T).card = 0
  · exact .inr (.inl (eq_of_subset_of_card_le h.gaps (by omega)))
  exact .inr (.inr (by omega))

lemma Decomp.controlled (h : Decomp L U J T) (g : State f L H)
    (su : Set.InjOn owner (↑L : Set ℕ)) (br : ∀ p ∈ touched L, label f (gap p) ≠ 0)
    (u : U ∈ H) (m : (par ∩ L).card ≤ 3) : Controlled L U := by
  refine ⟨wideKids L,wideKids_sub L,?_,?_,?_⟩
  · have := wideKids_card L
    omega
  · have := wideKids_toll L
    omega
  intro d gd
  apply (h.sign su (mem_powerset.mp (g.dom u)) gd).zero
  rcases h.cases g su br u (by omega) with he|he|he
  · rw [he,sum_empty]
  · rw [he,signal_gap_total su gd]
  · omega

lemma Decomp.same (h : Decomp L U J T) (k : Decomp L V K W)
    (su : Set.InjOn owner (↑L : Set ℕ)) (us : U ⊆ pts) (vs : V ⊆ pts)
    (e : T = W ∨ T = (par ∩ L) \ W) (gd : Guard L (wideKids L) d) :
    SignedEq (∑ x ∈ U, d x) (∑ x ∈ V, d x) := by
  apply (h.sign su us gd).trans
  refine SignedEq.trans ?_ (k.sign su vs gd).symm
  rcases e with r|r
  · exact .inl (by rw [r])
  · exact .inr (by rw [r,sum_sdiff_eq_sub k.gaps,signal_gap_total su gd,zero_sub])

end TapeRigidity.JD04
end

end

/- Wide -/
section

/- At each covered point, take one retained direction for each parent.
   A missing parent contributes the child at the point. In any roof
   involving a child, transversality forces a full direction on that side. -/

noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04

variable {f : ℕ → ℕ} {L K J U V : Block} {H : Family} {p q r i j k x y t : ℕ}

namespace Wide

def Route (L : Block) (p i : ℕ) : Prop :=
  p ∈ par ∧ ((p ∉ L ∧ i = p) ∨ (p ∈ L ∧ i ∈ below p))

lemma Route.sub (a : Route L p i) : row i ⊆ row p := by
  rcases a.2 with ⟨_,rfl⟩|⟨_,h⟩
  · exact Subset.refl _
  · exact inside h

lemma Route.index (a : Route L p i) : i ∈ rows := by
  rcases a.2 with ⟨_,rfl⟩|⟨_,h⟩
  · exact par_rows a.1
  · exact kids_rows (unchild h).1

lemma route (g : State f L H) (cov : Covered L x)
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

def Support (L : Block) (x : ℕ) (V : Block) :=
  (∃ p ∈ par ∩ L, x = gap p) ∨
  (∃ p i, Route L p i ∧ x ∈ row i ∧ row i ⊆ V) ∨
  (∃ e ∈ corners, x ∈ bits e.1 ∧ bits e.2 ⊆ V ∧
    ∀ p ∈ par, x ∈ row p → p ∉ L)

lemma pairwise (a : Route L p i) (b : Route L q j) (pq : p ≠ q)
    (xi : x ∈ row i) (xj : x ∈ row j) (lost : p ∈ L ∨ q ∈ L) :
    ∀ t ∈ row i, t ∈ row j → t = x := by
  intro t ti tj
  rcases lost with lp|lq
  · obtain ⟨_,h⟩ := a.2.resolve_left (fun z => z.1 lp)
    obtain ⟨ki,ip⟩ := unchild h
    exact transversal ki b.1 (ip ▸ pq) ti (b.sub tj) xi (b.sub xj)
  · obtain ⟨_,h⟩ := b.2.resolve_left (fun z => z.1 lq)
    obtain ⟨kj,jq⟩ := unchild h
    exact transversal kj a.1 (jq ▸ pq.symm) tj (a.sub ti) xj (a.sub xi)

lemma handleRoof (a : Route L p i) (b : Route L q j) (c : Route L r k)
    (pr : p ≠ r) (qr : q ≠ r)
    (xi : x ∈ row i) (xj : x ∈ row j) (xk : x ∈ row k)
    (roof : Roof (row i) (row j) (row k) V)
    (ok : checks x (bitrow p) (bitrow q) (bitrow r) corners = true)
    (allThree : ∀ s ∈ par, x ∈ row s → s = p ∨ s = q ∨ s = r) :
    Support L x V := by
  right
  have xv := roof.2.1 (mem_inter.mpr ⟨xi,xj⟩)
  by_cases e : p ∈ L ∨ r ∈ L
  · left
    refine ⟨p,i,a,xi,?_⟩
    intro t ht
    by_cases h : t ∈ row k
    · rw [pairwise a c pr xi xk e t ht h]
      exact xv
    · exact roof.2.2.1 (mem_sdiff.mpr ⟨ht,h⟩)
  by_cases e' : q ∈ L ∨ r ∈ L
  · left
    refine ⟨q,j,b,xj,?_⟩
    intro t ht
    by_cases h : t ∈ row k
    · rw [pairwise b c qr xj xk e' t ht h]
      exact xv
    · exact roof.2.2.2 (mem_sdiff.mpr ⟨ht,h⟩)
  obtain ⟨np,nr⟩ := not_or.mp e
  have nq := (not_or.mp e').1
  have safe : ∀ s ∈ par, x ∈ row s → s ∉ L := by
    intro s hs xs
    rcases allThree s hs xs with rfl|rfl|rfl
    · exact np
    · exact nq
    · exact nr
  obtain rfl := (a.2.resolve_right (fun h => np h.1)).2
  obtain rfl := (b.2.resolve_right (fun h => nq h.1)).2
  obtain rfl := (c.2.resolve_right (fun h => nr h.1)).2
  rcases check_sound a.1 b.1 c.1 xi xj roof ok with ⟨t,ht,xt,sub⟩|⟨m,hm,xm,sub⟩
  · exact .inl ⟨t,t,⟨ht,.inl ⟨safe _ ht xt,rfl⟩⟩,xt,sub⟩
  · exact .inr ⟨m,hm,xm,sub,safe⟩

set_option maxHeartbeats 2400000 in
lemma support (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (u : U ∈ H) (wide : ∀ s ∈ par, ¬ U ⊆ row s) (hx : x ∈ pts) :
    Support L x (face pts U x) := by
  by_cases cov : Covered L x
  case neg =>
    obtain ⟨m,hm,lm,e⟩ := uncovered su cov
    exact .inl ⟨m,mem_inter.mpr ⟨hm,lm⟩,e⟩
  obtain ⟨hp,hq,hr,pq,pr,qr,a,b,c⟩ := indices x hx
  obtain ⟨i,ai,ri,xi,ci,d,di,dq,dr⟩ := route g cov hp hq hr pq pr a b c
  obtain ⟨j,aj,rj,xj,cj,e,ej,ep,er⟩ := route g cov hq hp hr pq.symm qr b a c
  obtain ⟨k,ak,rk,xk,ck,f',fk,fp,fq⟩ := route g cov hr hp hq pr.symm qr.symm c a b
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

/- MakeDecomp -/
section

/- Select every available whole row on the chosen side. Only gaps not
   already covered by those rows contribute to the residual sum. -/

noncomputable section
open Finset BalancedCuts
open scoped Classical
namespace TapeRigidity.JD04.Wide

variable {L U X A B : Block} {p i : ℕ}

lemma Route.carrier (a : Route L p i) : i ∈ carrierRows L := by
  rcases a.2 with ⟨h,rfl⟩|⟨h,b⟩
  · exact mem_union_left _ (mem_sdiff.mpr ⟨a.1,h⟩)
  · exact mem_union_right _ (mem_biUnion.mpr ⟨p,mem_inter.mpr ⟨a.1,h⟩,b⟩)

lemma carrier_iff : i ∈ carrierRows L ↔ ∃ p, Route L p i := by
  constructor
  · intro h
    rcases mem_carrierRows.mp h with ⟨p,n⟩|⟨k,l⟩
    · exact ⟨i,p,.inl ⟨n,rfl⟩⟩
    · exact ⟨owner i,own i,.inr ⟨l,child k⟩⟩
  · rintro ⟨p,a⟩
    exact a.carrier

lemma makeDecompCore (h : X = U ∨ X = pts \ U)
    (dis : Set.PairwiseDisjoint (↑A : Set ℕ) row) (sub : B ⊆ par ∩ L)
    (cover : ∀ x ∈ X, (∃ p ∈ B, x = gap p) ∨
      ∃ i ∈ A, i ∈ carrierRows L ∧ x ∈ row i ∧ row i ⊆ X) :
    ∃ J T, Decomp L U J T ∧ T ⊆ B ∧ J ⊆ A ∧
      (∀ i ∈ A, i ∈ carrierRows L → row i ⊆ X → i ∈ J) ∧
      (∀ p ∈ T, gap p ∈ X ∧ gap p ∉ J.biUnion row) := by
  let J := A.filter (fun i => i ∈ carrierRows L ∧ row i ⊆ X)
  let T := B.filter (fun p => gap p ∈ X ∧ gap p ∉ J.biUnion row)
  have jsub : J ⊆ A := filter_subset _ _
  have tsub : T ⊆ B := filter_subset _ _
  have tgap : ∀ p ∈ T, gap p ∈ X ∧ gap p ∉ J.biUnion row :=
    fun _ hp => (mem_filter.mp hp).2
  have inside : J.biUnion row ⊆ X := by
    intro x hx
    obtain ⟨i,hi,xi⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp hi).2.2 xi
  have eq : X = J.biUnion row ∪ T.image gap := by
    apply Subset.antisymm
    · intro x hx
      by_cases hx' : x ∈ J.biUnion row
      · exact mem_union_left _ hx'
      rcases cover x hx with ⟨p,hp,rfl⟩|⟨i,ia,ic,xi,s⟩
      · exact mem_union_right _ (mem_image_of_mem gap (show p ∈ T from
          mem_filter.mpr ⟨hp,hx,hx'⟩))
      · exact mem_union_left _ (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨ia,ic,s⟩,xi⟩)
    · apply union_subset inside
      intro x hx
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
      exact (tgap p hp).1
  refine ⟨J,T,⟨fun _ hi => (mem_filter.mp hi).2.1,?_,tsub.trans sub,?_,?_⟩,
    tsub,jsub,fun _ ia ic s => mem_filter.mpr ⟨ia,ic,s⟩,tgap⟩
  · exact fun _ hi _ hj ne => dis (jsub hi) (jsub hj) ne
  · apply disjoint_left.mpr
    intro x xj xt
    obtain ⟨p,hp,rfl⟩ := mem_image.mp xt
    exact (tgap p hp).2 xj
  · exact h.imp (fun e => e.symm.trans eq) (fun e => e.symm.trans eq)

lemma makeDecompWithin (h : X = U ∨ X = pts \ U)
    (dis : Set.PairwiseDisjoint (↑A : Set ℕ) row) (sub : B ⊆ par ∩ L)
    (cover : ∀ x ∈ X, (∃ p ∈ B, x = gap p) ∨
      ∃ i ∈ A, i ∈ carrierRows L ∧ x ∈ row i ∧ row i ⊆ X) :
    ∃ J T, Decomp L U J T ∧ T ⊆ B := by
  obtain ⟨J,T,a,b,_⟩ := makeDecompCore h dis sub cover
  exact ⟨J,T,a,b⟩

lemma makeDecomp (h : X = U ∨ X = pts \ U)
    (dis : Set.PairwiseDisjoint (↑A : Set ℕ) row)
    (cover : ∀ x ∈ X, (∃ p ∈ par ∩ L, x = gap p) ∨
      ∃ i ∈ A, i ∈ carrierRows L ∧ x ∈ row i ∧ row i ⊆ X) :
    ∃ J T, Decomp L U J T := by
  obtain ⟨J,T,a,_⟩ := makeDecompWithin h dis (Subset.refl _) cover
  exact ⟨J,T,a⟩

end TapeRigidity.JD04.Wide
end

end
