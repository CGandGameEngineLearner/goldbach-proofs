import Mathlib
import Conjectures.PaperProblems.StrictVectorDomination

/-!
# A weighted local bound for minimum vector domination

For the outside-only vector domination convention see Cicalese, Milanič
and Vaccaro, arXiv:1012.1529. The local estimate below was developed
while studying the first-quartile questions from Written on the Wall II
(389a). It does not resolve those questions in general.

We use the earlier approved StrictVectorDomination module for
the elementary neighborhood and pair lemmas and for its Choice API.
In particular, we use its lemmas about incidences at a chosen column
and replacing a deficient set of columns. Here neither minimum degree
nor bounded demand nor existence of an extremal cut is required.
The counting lemma and the capacitated selection also apply to
arbitrary finite incidence families.
-/

/-!
# Counting incidences when two hits are required

Rows are finite sets of columns. If each collection of columns hits at most its own
size in rows at least twice, the sum of the row sizes minus one (floored at zero)
is at most twice the number of columns minus two. The rows need not be distinct.
-/

namespace TwoHitRank
open Finset QuotaDomination.Rows
open scoped Classical

variable {I J : Type*} {e : I → Finset J} {X F H : Finset I} {Y S T U : Finset J}

/-- Rows with at least two distinct entries in the indicated set. -/
noncomputable def hit (e : I → Finset J) (X : Finset I) (U : Finset J) :=
  X.filter fun x => 2 ≤ (e x ∩ U).card

@[simp] theorem mem_hit {x : I} :
    x ∈ hit e X U ↔ x ∈ X ∧ 2 ≤ (e x ∩ U).card := mem_filter

theorem hit_mono (e : I → Finset J) (X : Finset I) (ut : U ⊆ T) :
    hit e X U ⊆ hit e X T := by
  intro x hx
  obtain ⟨xm,s⟩ := mem_hit.mp hx
  exact mem_hit.mpr ⟨xm,s.trans (card_le_card (inter_subset_inter Subset.rfl ut))⟩

theorem short_in (e : I → Finset J) (small : (touch e F S).card < S.card) :
    ∃ U ⊆ S, Short e F U := by
  let L := S.powerset.filter fun U => (touch e F U).card < U.card
  obtain ⟨U,hu,best⟩ := L.exists_min_image card
    ⟨S,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,small⟩⟩
  obtain ⟨us,hu⟩ := mem_filter.mp hu
  refine ⟨U,mem_powerset.mp us,hu,?_⟩
  intro T tu ts
  exact le_of_not_gt fun h => ts.not_ge
    (best T (mem_filter.mpr ⟨mem_powerset.mpr (tu.trans (mem_powerset.mp us)),h⟩))

theorem short_cut (p : ∀ x ∈ F, (e x).card = 2) (us : U ⊆ S) (h : Short e F U) :
    (touch e F (S \ U)).card + U.card ≤ (touch e F S).card + 1 := by
  have dis : Disjoint (touch e F (S \ U)) (touch e F U) := by
    apply disjoint_left.mpr
    intro x hx hu
    obtain ⟨_,y,hy,ye⟩ := touch_iff.mp hx
    exact (mem_sdiff.mp hy).2 ((inside_iff.mp (h.internal p hu)).2 ye)
  have sub := union_subset (touch_mono e F (sdiff_subset (t := U) (s := S)))
    (touch_mono e F us)
  have c := card_le_card sub
  rw [card_union_of_disjoint dis] at c
  obtain ⟨y,hy⟩ := card_pos.mp (Nat.zero_lt_of_lt h.fail)
  have := (h.complete hy).2
  omega

/-- Each minimal deficiency in the pair rows captures a larger row with at most
one entry outside it. Disjoint deficiencies cannot capture the same larger row. -/
theorem packing (p : ∀ x ∈ F, (e x).card = 2)
    (heavy : ∀ x ∈ H, 3 ≤ (e x).card)
    (room : (touch e F S).card + H.card ≤ S.card)
    (capture : ∀ U ⊆ S, Short e F U → ∃ x ∈ H, (e x \ U).card ≤ 1) :
    ∑ x ∈ H, ((e x).card - 1) ≤ S.card := by
  induction H using Finset.strongInductionOn generalizing S
  · rename_i H ih
    rcases H.eq_empty_or_nonempty with rfl|hn
    · simp
    have hp := card_pos.mpr hn
    obtain ⟨U,us,h⟩ := short_in e (F := F) (S := S) (by omega)
    obtain ⟨x,xm,xu⟩ := capture U us h
    have cap : ∀ T ⊆ S \ U, Short e F T → ∃ y ∈ H.erase x, (e y \ T).card ≤ 1 := by
      intro T ts ht
      obtain ⟨y,ym,yt⟩ := capture T (ts.trans sdiff_subset) ht
      refine ⟨y,mem_erase.mpr ⟨?_,ym⟩,yt⟩
      rintro rfl
      have sub : e y ⊆ (e y \ T) ∪ (e y \ U) := by
        intro v hv
        by_cases vt : v ∈ T
        · exact mem_union_right _ (mem_sdiff.mpr ⟨hv,(mem_sdiff.mp (ts vt)).2⟩)
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hv,vt⟩)
      have a := (card_le_card sub).trans (card_union_le ..)
      have b := heavy y ym
      omega
    have cut := short_cut p us h
    have pr := card_le_card us
    have enough : (touch e F (S \ U)).card + (H.erase x).card ≤ (S \ U).card := by
      rw [card_erase_of_mem xm,card_sdiff_of_subset us]
      omega
    have rest := ih (H.erase x) (erase_ssubset xm)
      (fun y hy => heavy _ (mem_of_mem_erase hy)) enough cap
    rw [card_sdiff_of_subset us] at rest
    have part : e x ⊆ (e x \ U) ∪ U := by
      intro v hv
      by_cases vu : v ∈ U
      · exact mem_union_right _ vu
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hv,vu⟩)
    have a := (card_le_card part).trans (card_union_le ..)
    rw [← add_sum_erase H _ xm]
    omega

/-- A collection with no excess which maximizes the number of rows hit minus
the number of columns among its nonempty subsets has a light column. -/
theorem light_closed (yn : Y.Nonempty)
    (internal : ∀ x ∈ X, e x ⊆ Y)
    (active : ∀ x ∈ X, 2 ≤ (e x).card)
    (fit : X.card ≤ Y.card)
    (opt : ∀ U ⊆ Y, U.Nonempty → (hit e X U).card + Y.card ≤ X.card + U.card) :
    ∃ y ∈ Y, (atCol e X y).card ≤ 2 := by
  let F := X.filter fun x => (e x).card = 2
  let H := X \ F
  have fx : F ⊆ X := filter_subset ..
  have hx : H ⊆ X := sdiff_subset
  have low (x) (h : x ∈ F) : (e x).card = 2 := (mem_filter.mp h).2
  have high (x) (h : x ∈ H) : 3 ≤ (e x).card := by
    have a := active x (hx h)
    have ne : (e x).card ≠ 2 := fun he =>
      (mem_sdiff.mp h).2 (mem_filter.mpr ⟨hx h,he⟩)
    omega
  have hsize : F.card + H.card = X.card := by
    rw [add_comm]
    exact card_sdiff_add_card_eq_card fx

  by_contra! many
  have tot : 3 * Y.card ≤ ∑ x ∈ X, (e x).card := by
    have t (x) (xm : x ∈ X) : (Y.filter fun y => y ∈ e x) = e x := by
      ext y
      exact mem_filter.trans ⟨And.right,fun a => ⟨internal x xm a,a⟩⟩
    have b : (∑ _ ∈ Y, 3) ≤ ∑ y ∈ Y, (atCol e X y).card :=
      sum_le_sum fun y hy => many y hy
    rw [sum_const,smul_eq_mul,mul_comm] at b
    refine b.trans_eq ?_
    simp only [atCol,card_filter]
    rw [sum_comm]
    exact sum_congr rfl fun x xm => by rw [← card_filter,t x xm]
  have split : (∑ x ∈ X, (e x).card) =
      F.card * 2 + ∑ x ∈ H, (e x).card := by
    have t : (∑ x ∈ F, (e x).card) = ∑ _ ∈ F, 2 := sum_congr rfl low
    rw [← sum_sdiff fx,t,sum_const,smul_eq_mul,add_comm]
  rw [split] at tot
  have hn : H.Nonempty := by
    by_contra emp
    rw [not_nonempty_iff_eq_empty.mp emp,sum_empty] at tot
    have := card_le_card fx
    have := card_pos.mpr yn
    omega
  have cap : ∀ U ⊆ Y, Short e F U → ∃ x ∈ H, (e x \ U).card ≤ 1 := by
    intro U uy sh
    by_cases full : Y ⊆ U
    · obtain ⟨x,xh⟩ := hn
      refine ⟨x,xh,?_⟩
      rw [sdiff_eq_empty_iff_subset.mpr ((internal x (hx xh)).trans full)]
      simp
    obtain ⟨v,vy,vu⟩ := not_subset.mp full
    have b := opt _ sdiff_subset ⟨v,mem_sdiff.mpr ⟨vy,vu⟩⟩
    by_contra! no
    have sub : X \ touch e F U ⊆ hit e X (Y \ U) := by
      intro x h
      obtain ⟨xm,miss⟩ := mem_sdiff.mp h
      refine mem_hit.mpr ⟨xm,?_⟩
      rw [← inter_sdiff_assoc,inter_eq_left.mpr (internal x xm)]
      by_cases xf : x ∈ F
      · have dis : Disjoint (e x) U := disjoint_left.mpr fun u hu he =>
          miss (touch_iff.mpr ⟨xf,u,he,hu⟩)
        rw [sdiff_eq_self_of_disjoint dis]
        exact active x xm
      exact no x (mem_sdiff.mpr ⟨xm,xf⟩)
    have q := card_le_card sub
    rw [card_sdiff_of_subset (show touch e F U ⊆ X from Subset.trans (filter_subset ..) fx)] at q
    rw [card_sdiff_of_subset uy] at b
    have := sh.fail
    have := card_le_card uy
    omega

  have budget := packing (S := Y) low high
    (by have : (touch e F Y).card ≤ F.card := card_filter_le ..; omega) cap
  have add : (∑ x ∈ H, (e x).card) = (∑ x ∈ H, ((e x).card - 1)) + H.card := by
    rw [show H.card = ∑ _ ∈ H, 1 from by simp]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x h
    have := high x h
    omega
  have := card_pos.mpr hn
  omega

/-- Choose a nonempty subset maximizing excess, and among ties maximize its size. -/
theorem choose_closed (e : I → Finset J) (X : Finset I) (yn : Y.Nonempty) :
    ∃ S ⊆ Y, S.Nonempty ∧ (∀ T ⊆ Y, T.Nonempty →
      (hit e X T).card + S.card ≤ (hit e X S).card + T.card) ∧
      (∀ x ∈ hit e X Y, ∀ y ∈ S, y ∈ e x → x ∈ hit e X S) := by
  let L := Y.powerset.filter Finset.Nonempty
  let f (T : Finset J) := (hit e X T).card + (Y.card - T.card)
  obtain ⟨W,hw,best⟩ := L.exists_max_image f
    ⟨Y,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,yn⟩⟩
  let M := L.filter fun T => f T = f W
  obtain ⟨S,hs,large⟩ := M.exists_max_image card ⟨W,mem_filter.mpr ⟨hw,rfl⟩⟩
  obtain ⟨sm,eq⟩ := mem_filter.mp hs
  obtain ⟨su,sn⟩ := mem_filter.mp sm
  have sy := mem_powerset.mp su
  have sp := card_le_card sy
  have mem (T) (ty : T ⊆ Y) (tn : T.Nonempty) : T ∈ L :=
    mem_filter.mpr ⟨mem_powerset.mpr ty,tn⟩
  refine ⟨S,sy,sn,?_,?_⟩
  · intro T ty tn
    have p := (best T (mem T ty tn)).trans_eq eq.symm
    have := card_le_card ty
    unfold f at p
    omega
  intro x hx y ys ye
  by_contra miss
  obtain ⟨xm,xp⟩ := mem_hit.mp hx
  have xs : ¬ e x ∩ Y ⊆ S := by
    intro sub
    apply miss
    exact mem_hit.mpr ⟨xm,xp.trans (card_le_card (subset_inter inter_subset_left sub))⟩
  obtain ⟨z,zz,zs⟩ := not_subset.mp xs
  obtain ⟨ze,zy⟩ := mem_inter.mp zz
  have ins : insert z S ∈ L := mem _ (insert_subset zy sy) (insert_nonempty ..)
  have two : ({z,y} : Finset J) ⊆ e x ∩ insert z S := by
    exact insert_subset (mem_inter.mpr ⟨ze,mem_insert_self ..⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨ye,mem_insert_of_mem ys⟩))
  have ready : x ∈ hit e X (insert z S) := mem_hit.mpr ⟨xm,by
    rw [← card_pair (show z ≠ y by rintro rfl; contradiction)]
    exact card_le_card two⟩
  have sub : insert x (hit e X S) ⊆ hit e X (insert z S) :=
    insert_subset ready (hit_mono _ _ (subset_insert ..))
  have lt := card_le_card sub
  rw [card_insert_of_notMem miss] at lt
  have high : f (insert z S) = f W := by
    apply le_antisymm (best _ ins)
    rw [← eq]
    unfold f
    rw [card_insert_of_notMem zs]
    omega
  exact (card_lt_card (ssubset_insert zs)).not_ge
    (large _ (mem_filter.mpr ⟨ins,high⟩))

/-- If no column set hits more rows than its own size, some column is in
at most two of the rows still having at least two entries. -/
theorem light (yn : Y.Nonempty) (fit : ∀ S ⊆ Y, (hit e X S).card ≤ S.card) :
    ∃ y ∈ Y, (atCol e (hit e X Y) y).card ≤ 2 := by
  obtain ⟨S,sy,sn,opt,close⟩ := choose_closed e X yn
  let g (x : I) := e x ∩ S
  have active : ∀ x ∈ hit e X S, 2 ≤ (g x).card :=
    fun _ h => (mem_hit.mp h).2
  have best (U) (us : U ⊆ S) (un : U.Nonempty) :
      (hit g (hit e X S) U).card + S.card ≤ (hit e X S).card + U.card := by
    apply le_trans _ (opt _ (us.trans sy) un)
    apply Nat.add_le_add_right
    apply card_le_card
    intro x hx
    obtain ⟨xm,xp⟩ := mem_hit.mp hx
    unfold g at xp
    rw [inter_assoc,inter_eq_right.mpr us] at xp
    exact mem_hit.mpr ⟨(mem_hit.mp xm).1,xp⟩
  obtain ⟨y,ys,lt⟩ := light_closed sn (fun _ _ => inter_subset_right) active (fit _ sy) best
  refine ⟨y,sy ys,(card_le_card ?_).trans lt⟩
  intro x hx
  obtain ⟨xm,xy⟩ := atCol_iff.mp hx
  exact atCol_iff.mpr ⟨close x xm y ys xy,mem_inter.mpr ⟨xy,ys⟩⟩

/-- The column rank counts how many entries can be discarded before each
row has at most one remaining. -/
noncomputable def rank (e : I → Finset J) (X : Finset I) (Y : Finset J) :=
  ∑ x ∈ X, ((e x ∩ Y).card - 1)

theorem rank_erase (e : I → Finset J) (X : Finset I) {y : J} (hy : y ∈ Y) :
    rank e X Y = rank e X (Y.erase y) + (atCol e (hit e X Y) y).card := by
  have eq : atCol e (hit e X Y) y = X.filter fun x =>
      2 ≤ (e x ∩ Y).card ∧ y ∈ e x := by
    ext x
    rw [atCol_iff,mem_hit,mem_filter,and_assoc]
  unfold rank
  rw [eq,card_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  have set : e x ∩ Y.erase y = (e x ∩ Y).erase y := by
    ext u
    simp only [mem_erase, mem_inter]
    tauto
  rw [set]
  by_cases m : y ∈ e x
  · rw [card_erase_of_mem (mem_inter.mpr ⟨m,hy⟩)]
    simp only [m,and_true]
    split <;> omega
  · rw [erase_eq_of_notMem (show y ∉ e x ∩ Y from fun h => m (mem_inter.mp h).1)]
    simp [m]

/-- The bound is attained by two rows each containing all the columns. -/
theorem rank_bound (fit : ∀ S ⊆ Y, (hit e X S).card ≤ S.card) :
    rank e X Y ≤ 2 * (Y.card - 1) := by
  induction Y using Finset.strongInductionOn
  · rename_i Y ih
    by_cases few : Y.card ≤ 1
    · have zero (x : I) (_h : x ∈ X) : (e x ∩ Y).card - 1 = 0 :=
        Nat.sub_eq_zero_of_le ((card_le_card inter_subset_right).trans few)
      rw [rank,sum_eq_zero zero]
      exact Nat.zero_le _
    have pos : Y.Nonempty := card_pos.mp (by omega)
    obtain ⟨y,hy,ly⟩ := light pos fit
    have a := ih (Y.erase y) (erase_ssubset hy)
      (fun S hs => fit S (hs.trans (erase_subset ..)))
    rw [rank_erase _ _ hy]
    rw [card_erase_of_mem hy] at a
    omega

/-- Sufficient condition for a set of columns to serve strictly more rows
than its cardinality with two distinct hits per row. -/
theorem exists_gain (large : 2 * (Y.card - 1) < rank e X Y) :
    ∃ U ⊆ Y, U.card < (hit e X U).card := by
  by_contra! none
  exact large.not_ge (rank_bound none)

end TwoHitRank

namespace TwoHitRank
open Finset QuotaDomination QuotaDomination.Rows
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {A B X Y S : Finset V}

/-- Count all incidences in the two parts. This choice of parameter in
Choice gives an objective proportional to the number of selected incidences. -/
noncomputable def totalAt (G : SimpleGraph V) (A B : Finset V) (v : V) :=
  near G A v + near G B v

/-- A rank violation gives a minimally overfull collection. -/
theorem choose_exchange {W : Finset V} (wb : W ⊆ B)
    (large : 2 * (W.card - 1) < ∑ x ∈ A, (near G W x - 1)) :
    ∃ X Y, Choice G (totalAt G A B) A B X Y := by
  let r (x : V) := W.filter (G.Adj x)
  have eq : rank r A W = ∑ x ∈ A, (near G W x - 1) := by
    apply sum_congr rfl
    intro x _
    rw [inter_eq_left.mpr (show r x ⊆ W from filter_subset ..)]
    rfl
  rw [← eq] at large
  obtain ⟨P,pb,ex⟩ := exists_gain large
  let M := B.powerset.filter fun T => T.card < (ready G A T).card
  have sub : hit r A P ⊆ ready G A P := by
    intro x hx
    obtain ⟨xm,xp⟩ := mem_hit.mp hx
    refine ready_iff.mpr ⟨xm,xp.trans (card_le_card ?_)⟩
    intro v hv
    obtain ⟨vr,vp⟩ := mem_inter.mp hv
    exact mem_filter.mpr ⟨vp,(mem_filter.mp vr).2⟩
  have first : P ∈ M := mem_filter.mpr
    ⟨mem_powerset.mpr (pb.trans wb),ex.trans_le (card_le_card sub)⟩
  obtain ⟨T,ht,gt⟩ := M.exists_min_image card ⟨P,first⟩
  obtain ⟨tb,larger⟩ := mem_filter.mp ht
  obtain ⟨X,xr,hx⟩ := exists_subset_card_eq (Nat.succ_le_of_lt larger)
  let W := B.powerset.filter fun Y => Y.card = T.card ∧ ∀ x ∈ X, 2 ≤ near G Y x
  have tp : T ∈ W :=
    mem_filter.mpr ⟨tb,rfl,fun x h => (ready_iff.mp (xr h)).2⟩
  obtain ⟨Y,hy,hy'⟩ := W.exists_max_image
    (fun U => ∑ y ∈ U, score G (totalAt G A B) A X y) ⟨T,tp⟩
  obtain ⟨ys,sz,yy⟩ := mem_filter.mp hy
  refine ⟨X,Y,fun x h => (ready_iff.mp (xr h)).1,mem_powerset.mp ys,by omega,yy,?_,?_⟩
  · intro U us sm
    by_contra! big
    have := gt U (mem_filter.mpr ⟨mem_powerset.mpr us,big⟩)
    omega
  · intro U us sm good
    exact hy' U (mem_filter.mpr ⟨mem_powerset.mpr us,sm.trans sz,good⟩)

/-- No column outside a smallest exchange, with ties broken by incidence
count, sees four of its rows. -/
theorem at_most_three (h : Choice G (totalAt G A B) A B X Y)
    {z : V} (zb : z ∈ B) (out : z ∉ Y) : near G X z ≤ 3 := by
  by_contra! big
  obtain ⟨e,p,a⟩ := h.form
  let F := X.filter fun x => ¬ G.Adj z x
  let T := Y.filter fun y => (atCol e X y).card ≤ 2
  have fs : F.card + near G X z = X.card := by
    rw [add_comm]
    exact card_filter_add_card_filter_not (G.Adj z)
  have tx : Y.card ≤ T.card + 2 := p.light
  have size := h.more
  obtain ⟨U,ut,sh⟩ := short_exists e (F := F) (S := T) (by omega)
  have uy : U ⊆ Y := ut.trans (filter_subset ..)
  have hit : Blocked G (totalAt G A B) A B X Y z := by
    refine ⟨zb,out,?_⟩
    unfold totalAt
    have := near_sub G h.yb z
    omega
  have ne := card_pos.mp (Nat.zero_lt_of_lt sh.fail)
  by_cases many : 2 ≤ U.card
  · have filled := h.filled p a hit uy many sh
    exact (p.light_sparse uy ne (fun y hy => (mem_filter.mp (ut hy)).2)).not_ge filled
  obtain ⟨y,yu⟩ := ne
  have one := sh.fail
  have yr := uy yu
  have light : (atCol e X y).card ≤ 2 := (mem_filter.mp (ut yu)).2
  have small : near G X y ≤ 3 := by
    by_contra! bad
    have := h.high p a yr bad
    omega
  have replace (x) (xm : x ∈ X) : 2 ≤ near G (insert z (Y.erase y)) x := by
    rw [near_insert G (show z ∉ Y.erase y from fun t => out (mem_of_mem_erase t))]
    by_cases yn : y ∈ e x
    · have zx : G.Adj z x := by
        by_contra bad
        have m : x ∈ touch e F U := touch_iff.mpr
          ⟨mem_filter.mpr ⟨xm,bad⟩,y,yu,yn⟩
        have := card_pos.mpr ⟨x,m⟩
        omega
      rw [ite_eq_left zx.symm]
      have c := near_erase G yr x
      have := h.ok x xm
      split at c <;> omega
    · have sub : e x ⊆ (Y.erase y).filter (G.Adj x) := by
        intro u hu
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨by rintro rfl; exact yn hu,p.sub x xm hu⟩,
          a x xm u hu⟩
      have j := card_le_card sub
      rw [p.two _ xm] at j
      exact j.trans (Nat.le_add_right ..)
  have le := h.selected yr zb out replace
  unfold score at le
  split_ifs at le <;> omega

/-- The exchange in a simple graph. Each outside vertex needs at most its
current number of selected neighbours minus the smaller of three and its
number of neighbours in S. Rows in S can also rely on the fixed part A \ S. -/
theorem exchange {q : V → ℕ} {W : Finset V} (wb : W ⊆ B)
    (full : ∀ v, v ∈ A ∨ v ∈ B)
    (dis : Disjoint A B)
    (sa : S ⊆ A)
    (rows : ∀ x ∈ S, q x ≤ near G (A \ S) x + 2)
    (cols : ∀ z ∈ B, q z + min 3 (near G S z) ≤ near G A z)
    (large : 2 * (W.card - 1) < ∑ x ∈ S, (near G W x - 1)) :
    ∃ D : Finset V, Covers G q D ∧ D.card < A.card := by
  obtain ⟨X,Y,h⟩ := choose_exchange wb large
  have xa := h.xa.trans sa
  have hd := dis.mono (sdiff_subset (t := X)) h.yb
  refine ⟨(A \ X) ∪ Y,?_,?_⟩
  · intro v hv
    rw [near_add _ hd]
    rcases full v with va|vb
    · have vx : v ∈ X := by
        by_contra miss
        exact hv (mem_union_left _ (mem_sdiff.mpr ⟨va,miss⟩))
      refine (rows _ (h.xa vx)).trans (Nat.add_le_add ?_ (h.ok _ vx))
      exact near_sub _ (sdiff_subset_sdiff Subset.rfl h.xa) _
    · have vz : v ∉ Y := fun vy => hv (mem_union_right _ vy)
      have old := near_diff G xa v
      have cap := cols _ vb
      have small := at_most_three h vb vz
      have := near_sub G h.xa v
      omega
  · rw [card_union_of_disjoint hd,card_sdiff_of_subset xa,h.more]
    have := card_le_card xa
    have := h.more
    omega

/-- A sparsity certificate for an arbitrary minimum cover with vertex demands. -/
theorem minimum_bound {q : V → ℕ} {W : Finset V} (wb : W ⊆ B)
    (full : ∀ v, v ∈ A ∨ v ∈ B)
    (dis : Disjoint A B)
    (optimal : ∀ D : Finset V, Covers G q D → A.card ≤ D.card)
    (sa : S ⊆ A)
    (rows : ∀ x ∈ S, q x ≤ near G (A \ S) x + 2)
    (cols : ∀ z ∈ B, q z + min 3 (near G S z) ≤ near G A z) :
    ∑ x ∈ S, (near G W x - 1) ≤ 2 * (W.card - 1) := by
  by_contra! more
  obtain ⟨D,good,less⟩ := exchange wb full dis sa rows cols more
  exact less.not_ge (optimal D good)

end TwoHitRank

namespace TwoHitRank
open Finset QuotaDomination QuotaDomination.Rows
open scoped Classical

variable {I J : Type*} {e : I → Finset J} {X : Finset I} {B : Finset J}

noncomputable def loadAt (e : I → Finset J) (B : Finset J) (k : J → ℕ) (x : I) :=
  ∑ y ∈ B, if y ∈ e x then k y else 0

/-- After retaining x, reduce each incident capacity by one. At most k(y)
other rows must be discarded at column y to maintain the same bound. -/
theorem reduce (g k : J → ℕ) {x : I} (hx : x ∈ X)
    (limit : ∀ y ∈ B, (atCol e X y).card ≤ g y * (k y + 1)) :
    ∃ S ⊆ X.erase x, X.card ≤ S.card + 1 + loadAt e B k x ∧
      ∀ y ∈ B, (atCol e S y).card ≤ (g y - if y ∈ e x then 1 else 0) * (k y + 1) := by
  let U := X.erase x
  have one (y) (hy : y ∈ B) : ∃ R : Finset I,
      R ⊆ atCol e U y ∧ R.card ≤ (if y ∈ e x then k y else 0) ∧
      (atCol e U y).card ≤ (g y - if y ∈ e x then 1 else 0) * (k y + 1) + R.card := by
    have m := limit y hy
    have sub : atCol e U y ⊆ atCol e X y := filter_subset_filter _ (erase_subset ..)
    by_cases xy : y ∈ e x
    · have neg : x ∉ atCol e U y := fun t =>
        (notMem_erase x X) (atCol_iff.mp t).1
      have lt := card_le_card (insert_subset (atCol_iff.mpr ⟨hx,xy⟩) sub)
      rw [card_insert_of_notMem neg] at lt
      have gp : 0 < g y := by
        by_contra! z
        rw [Nat.eq_zero_of_le_zero z,zero_mul] at m
        omega
      have eq : g y * (k y + 1) = (g y - 1) * (k y + 1) + k y + 1 := by
        rw [add_assoc,← Nat.succ_mul,show (g y - 1).succ = g y by omega]
      rw [eq] at m
      obtain ⟨R,rs,rc⟩ := exists_subset_card_eq
        (Nat.sub_le (atCol e U y).card ((g y - 1) * (k y + 1)))
      exact ⟨R,rs,by rw [ite_eq_left xy]; omega,by rw [ite_eq_left xy]; omega⟩
    · refine ⟨∅,empty_subset _,by simp,?_⟩
      rw [ite_eq_right xy,Nat.sub_zero,card_empty,add_zero]
      exact (card_le_card sub).trans m
  choose! R rs rc good using one
  let A := B.biUnion R
  have cost : A.card ≤ loadAt e B k x :=
    card_biUnion_le.trans (sum_le_sum rc)
  refine ⟨U \ A,sdiff_subset,?_,?_⟩
  · have s : U ⊆ (U \ A) ∪ A := by
      intro u hu
      by_cases m : u ∈ A
      · exact mem_union_right _ m
      exact mem_union_left _ (mem_sdiff.mpr ⟨hu,m⟩)
    have c := (card_le_card s).trans (card_union_le ..)
    have dx : U.card + 1 = X.card := card_erase_add_one hx
    omega
  intro y hy
  have sub : atCol e (U \ A) y ⊆ atCol e U y \ R y := by
    intro v hv
    obtain ⟨vm,vy⟩ := atCol_iff.mp hv
    obtain ⟨vu,va⟩ := mem_sdiff.mp vm
    exact mem_sdiff.mpr ⟨atCol_iff.mpr ⟨vu,vy⟩,fun vr => va (mem_biUnion.mpr ⟨y,hy,vr⟩)⟩
  apply (card_le_card sub).trans
  rw [card_sdiff_of_subset (rs y hy)]
  have := good y hy
  omega

/-- A capacitated form of the weighted independent set bound. -/
theorem select_rows (g k : J → ℕ) (p : I → ℚ) (nonneg : ∀ x, 0 ≤ p x)
    (limit : ∀ y ∈ B, (atCol e X y).card ≤ g y * (k y + 1)) :
    ∃ S ⊆ X, (∀ y ∈ B, (atCol e S y).card ≤ g y) ∧
      (∑ x ∈ X, p x) ≤ ∑ x ∈ S, ((1 + loadAt e B k x : ℕ) : ℚ) * p x := by
  induction X using Finset.strongInductionOn generalizing g
  rename_i X ih
  rcases X.eq_empty_or_nonempty with rfl|ne
  · exact ⟨∅,Subset.rfl,by simp [atCol]⟩
  obtain ⟨x,xm,maxi⟩ := X.exists_max_image p ne
  obtain ⟨U,us,card,ok⟩ := reduce g k xm limit
  let h (y : J) := g y - if y ∈ e x then 1 else 0
  have ux : U ⊆ X := us.trans (erase_subset ..)
  have small : U ⊂ X := Finset.ssubset_of_subset_of_ssubset us (erase_ssubset xm)
  obtain ⟨S,su,cols,val⟩ := ih U small h ok
  have xs : x ∉ S := fun s => (notMem_erase x X) (us (su s))
  refine ⟨insert x S,insert_subset xm (su.trans ux),?_,?_⟩
  · intro y hy
    have a : (atCol e S y).card ≤ g y - if y ∈ e x then 1 else 0 := cols y hy
    unfold atCol at *
    rw [filter_insert]
    by_cases m : y ∈ e x
    · have gp : 0 < g y := by
        have c := limit y hy
        have z := card_pos.mpr (show (X.filter fun u => y ∈ e u).Nonempty from
          ⟨x,mem_filter.mpr ⟨xm,m⟩⟩)
        by_contra! no
        rw [Nat.eq_zero_of_le_zero no,zero_mul] at c
        omega
      rw [ite_eq_left m,card_insert_of_notMem (fun v => xs (mem_filter.mp v).1)]
      rw [ite_eq_left m] at a
      omega
    rw [ite_eq_right m]
    rw [ite_eq_right m] at a
    exact a
  · have bound : (∑ u ∈ X \ U, p u) ≤ ∑ _ ∈ X \ U, p x :=
      sum_le_sum fun u hu => maxi u (mem_sdiff.mp hu).1
    rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset ux] at bound
    have c : X.card - U.card ≤ 1 + loadAt e B k x := by omega
    rw [← sum_sdiff ux,sum_insert xs]
    exact add_le_add (bound.trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr c) (nonneg x))) val

section Domination

variable {V : Type*} {G : SimpleGraph V} {A B : Finset V}


/-- Weighted rank inequality with arbitrary local capacities. There is no
charge needed at columns with room for three losses. Only the neighbours
in the proposed replacement set W enter the numerator. -/
theorem weighted {q k : V → ℕ} {R W : Finset V}
    (full : ∀ v, v ∈ A ∨ v ∈ B)
    (dis : Disjoint A B)
    (optimal : ∀ D : Finset V, Covers G q D → A.card ≤ D.card)
    (ra : R ⊆ A) (wb : W ⊆ B)
    (rows : ∀ x ∈ R, q x ≤ near G (A \ R) x + 2)
    (outside : ∀ y ∈ B, q y ≤ near G A y)
    (capacity : ∀ y ∈ B, near G A y < q y + 3 →
      near G R y ≤ (near G A y - q y) * (k y + 1)) :
    (∑ x ∈ R, ((near G W x - 1 : ℕ) : ℚ) /
      ((1 + ∑ y ∈ B, if G.Adj x y then k y else 0 : ℕ) : ℚ)) ≤
        ((2 * (W.card - 1) : ℕ) : ℚ) := by
  let f (x : V) := B.filter (G.Adj x)
  let g (y : V) := if near G A y < q y + 3 then near G A y - q y else near G R y
  let p (x : V) := ((near G W x - 1 : ℕ) : ℚ) / ((1 + loadAt f B k x : ℕ) : ℚ)
  have col (T : Finset V) (y : V) (hy : y ∈ B) :
      (atCol f T y).card = near G T y := by
    unfold atCol near f
    congr 1
    apply filter_congr
    intro x _
    simp only [mem_filter,hy,true_and]
    exact G.adj_comm x y
  have lim (y) (hy : y ∈ B) : (atCol f R y).card ≤ g y * (k y + 1) := by
    rw [col R y hy]
    unfold g
    split
    · exact capacity _ hy ‹_›
    rw [mul_add,mul_one]
    exact Nat.le_add_left ..
  have nonneg (x) : 0 ≤ p x := by unfold p; positivity
  obtain ⟨S,sr,caps,bound⟩ := select_rows g k p nonneg lim
  have rows' (x) (hx : x ∈ S) : q x ≤ near G (A \ S) x + 2 :=
    (rows x (sr hx)).trans (Nat.add_le_add_right
      (near_sub _ (sdiff_subset_sdiff Subset.rfl sr) x) 2)
  have cols (y) (hy : y ∈ B) : q y + min 3 (near G S y) ≤ near G A y := by
    have z := caps y hy
    rw [col S y hy] at z
    have := outside y hy
    unfold g at z
    split at z <;> omega
  have rankLe := minimum_bound wb full dis optimal (sr.trans ra) rows' cols
  have w (x : V) (_ : x ∈ S) :
      ((1 + loadAt f B k x : ℕ) : ℚ) * p x = ((near G W x - 1 : ℕ) : ℚ) := by
    unfold p
    rw [mul_div_cancel₀]
    positivity
  rw [sum_congr rfl w, ← Nat.cast_sum] at bound
  have eq (x : V) : loadAt f B k x = ∑ y ∈ B, if G.Adj x y then k y else 0 := by
    refine sum_congr rfl fun y hy => ?_
    simp only [f,mem_filter,hy,true_and]
  simp_rw [← eq]
  exact bound.trans (Nat.cast_le.mpr rankLe)

end Domination
end TwoHitRank

theorem Conjectures.PaperProblems.VectorDominationIncidence : (by
  classical
  exact
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (q k : V → ℕ) (A R W : Finset V),
      let d := fun (S : Finset V) (v : V) => (S.filter (G.Adj v)).card
      let feasible := fun (D : Finset V) => ∀ v ∉ D, q v ≤ d D v
      let B := Finset.univ \ A
      feasible A →
      (∀ D : Finset V, feasible D → A.card ≤ D.card) →
      R ⊆ A → W ⊆ B →
      (∀ x ∈ R, q x ≤ d (A \ R) x + 2) →
      (∀ y ∈ B, d A y < q y + 3 →
        d R y ≤ (d A y - q y) * (k y + 1)) →
      (∑ x ∈ R, ((d W x - 1 : ℕ) : ℚ) /
        ((1 + ∑ y ∈ B, if G.Adj x y then k y else 0 : ℕ) : ℚ)) ≤
        ((2 * (W.card - 1) : ℕ) : ℚ)) := by
  classical
  intro V _ G q k A R W d feasible B ca optimal ra wb rows cap
  have full (v : V) : v ∈ A ∨ v ∈ B := by
    by_cases h : v ∈ A
    · exact Or.inl h
    exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩)
  have dis : Disjoint A B :=
    Finset.disjoint_left.mpr fun _ va vb => (Finset.mem_sdiff.mp vb).2 va
  exact TwoHitRank.weighted (q := q) (k := k) full dis optimal ra wb rows
    (fun v hv => ca _ (Finset.mem_sdiff.mp hv).2) cap
