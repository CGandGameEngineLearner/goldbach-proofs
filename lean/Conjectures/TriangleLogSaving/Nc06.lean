import Mathlib

open Finset

namespace AnchorRows

def D := range 171
def I := range 175
def P := range 28
def K := Ico 28 175
def Z := range 48
def L := Ico 48 91 ∪ Ico 134 171
def R := Ico 91 171
def Enc (U : Finset ℕ) := Even (U ∩ L).card ∧ Even (U ∩ R).card
def kids (o : ℕ → ℕ) (p : ℕ) := K.filter fun i => o i = p
def gap (r : ℕ → Finset ℕ) (o : ℕ → ℕ) (p : ℕ) := r p \ ((kids o p).biUnion r)

structure Frame (r : ℕ → Finset ℕ) (o : ℕ → ℕ) : Prop where
  inside : ∀ i ∈ I, r i ⊆ D
  cover : ∀ x ∈ D, (P.filter fun p => x ∈ r p).card = 3
  size : ∀ p ∈ P, 11 ≤ (r p).card ∧ (r p).card ≤ 26 ∧
    1 ≤ (gap r o p).card ∧ (gap r o p).card ≤ 2
  pairs : (P.filter fun p => (gap r o p).card = 2).card = 11
  child : ∀ i ∈ K, o i ∈ P ∧ r i ⊆ r (o i) ∧ 2 ≤ (r i).card ∧ (r i).card ≤ 7
  sep : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → o i = o j → Disjoint (r i) (r j)
  edge : ∀ i ∈ K, ¬ Disjoint (r i) (P.biUnion (gap r o)) → (r i).card = 2
  coded : ∀ i ∈ I, Enc (r i)
  apart : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint (gap r o p) (gap r o q)

lemma p_in : P ⊆ I := range_mono (by decide)
lemma k_in : K ⊆ I := fun _ h => mem_range.mpr (mem_Ico.mp h).2

def Solo (r : ℕ → Finset ℕ) (o : ℕ → ℕ) :=
  P.filter fun p => (gap r o p).card ≠ 2
def anchors (r : ℕ → Finset ℕ) (o : ℕ → ℕ) := (Solo r o).biUnion (gap r o)

variable {r : ℕ → Finset ℕ} {o : ℕ → ℕ}

lemma Frame.content (h : Frame r o) {p} (hp : p ∈ P) :
    (kids o p).biUnion r ⊆ r p := by
  intro x hx
  obtain ⟨i,hi,hxi⟩ := mem_biUnion.mp hx
  obtain ⟨ki,rfl⟩ := mem_filter.mp hi
  exact (h.child _ ki).2.1 hxi

lemma Frame.siblings (h : Frame r o) (p) : (↑(kids o p) : Set ℕ).PairwiseDisjoint r := by
  intro i hi j hj ne
  obtain ⟨ki,ei⟩ := mem_filter.mp hi
  obtain ⟨kj,ej⟩ := mem_filter.mp hj
  exact h.sep i ki j kj ne (ei.trans ej.symm)

lemma Frame.evenGap (h : Frame r o) {p} (hp : p ∈ P) (B : Finset ℕ)
    (even : ∀ i ∈ I, Even (r i ∩ B).card) : Even (gap r o p ∩ B).card := by
  have eq : gap r o p ∩ B = (r p ∩ B) \ (kids o p).biUnion (fun i => r i ∩ B) := by
    ext x
    simp only [gap,mem_sdiff,mem_inter,mem_biUnion]
    grind
  have sub : (kids o p).biUnion (fun i => r i ∩ B) ⊆ r p ∩ B := by
    intro x hx
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
    exact mem_inter.mpr ⟨h.content hp (mem_biUnion.mpr ⟨i,hi,(mem_inter.mp hx).1⟩),
      (mem_inter.mp hx).2⟩
  have dis : (↑(kids o p) : Set ℕ).PairwiseDisjoint (fun i => r i ∩ B) :=
    fun i hi j hj ne => (h.siblings p hi hj ne).mono inter_subset_left inter_subset_left
  rw [eq,card_sdiff_of_subset sub]
  apply Even.tsub (even _ (p_in hp))
  rw [card_biUnion dis]
  exact Finset.even_sum _ fun i hi => even i (k_in (mem_filter.mp hi).1)

lemma Frame.one (h : Frame r o) {p} (hp : p ∈ Solo r o) : (gap r o p).card = 1 := by
  obtain ⟨a,b⟩ := mem_filter.mp hp
  have s := (h.size p a).2.2
  omega

lemma Frame.anchor_count (h : Frame r o) : (anchors r o).card = 17 := by
  have count := card_filter_add_card_filter_not (s := P) (fun p => (gap r o p).card = 2)
  rw [h.pairs, show P.card = 28 by decide] at count
  change 11 + (Solo r o).card = 28 at count
  have cs : (Solo r o).card = 17 := by omega
  have dis : (↑(Solo r o) : Set ℕ).PairwiseDisjoint (gap r o) :=
    fun p hp q hq ne => h.apart p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 ne
  unfold anchors
  rw [card_biUnion dis,sum_congr rfl (fun _ hp => h.one hp),sum_const,cs]
  rfl

lemma Frame.anchor (h : Frame r o) {x} (hx : x ∈ anchors r o) :
    x ∈ Z ∧ ∃ p ∈ P, gap r o p = {x} := by
  obtain ⟨p,hp,hx⟩ := mem_biUnion.mp hx
  have a := (mem_filter.mp hp).1
  obtain ⟨y,eq⟩ := card_eq_one.mp (h.one hp)
  have hy := mem_singleton.mp (eq ▸ hx : x ∈ ({y} : Finset ℕ))
  subst y
  refine ⟨?_,p,a,eq⟩
  have l := h.evenGap a L fun i hi => (h.coded i hi).1
  have u := h.evenGap a R fun i hi => (h.coded i hi).2
  rw [eq] at l u
  have notin (B : Finset ℕ) (hb : Even (({x} : Finset ℕ) ∩ B).card) : x ∉ B := by
    intro xin
    rw [inter_eq_left.mpr (singleton_subset_iff.mpr xin),card_singleton] at hb
    exact (by decide : ¬Even (1:ℕ)) hb
  have xd := h.inside _ (p_in a) (mem_sdiff.mp hx).1
  have le := notin L l
  have re := notin R u
  simp only [Z,L,R,D,mem_range,mem_union,mem_Ico] at le re xd ⊢
  omega

def atChild (r : ℕ → Finset ℕ) (x : ℕ) := K.filter fun i => x ∈ r i

/-- Each singleton omission still occurs under its two other parents. -/
lemma Frame.twice (h : Frame r o) {x} (hx : x ∈ anchors r o) :
    2 ≤ (atChild r x).card := by
  obtain ⟨z,p,hp,eq⟩ := h.anchor hx
  have xd : x ∈ D := (range_mono (by decide : 48 ≤ 171)) z
  let Y := P.filter fun q => x ∈ r q
  have sub : Y.erase p ⊆ (atChild r x).image o := by
    intro q hq
    obtain ⟨ne,hq⟩ := mem_erase.mp hq
    obtain ⟨qp,xq⟩ := mem_filter.mp hq
    have notin : x ∉ gap r o q :=
      disjoint_left.mp (h.apart p hp q qp ne.symm) (by simp [eq])
    have found : x ∈ (kids o q).biUnion r :=
      Classical.byContradiction fun u => notin (mem_sdiff.mpr ⟨xq,u⟩)
    obtain ⟨i,hi,xi⟩ := mem_biUnion.mp found
    obtain ⟨ki,oi⟩ := mem_filter.mp hi
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨ki,xi⟩,oi⟩
  have le := (card_le_card sub).trans card_image_le
  have c : Y.card = 3 := h.cover x xd
  have b := card_le_card (show Y ⊆ insert p (Y.erase p) by
    intro y hy
    by_cases e : y = p <;> simp [e,hy])
  have u := card_insert_le p (Y.erase p)
  omega

lemma Frame.two (h : Frame r o) {x i} (hx : x ∈ anchors r o) (hi : i ∈ K)
    (xi : x ∈ r i) : (r i).card = 2 := by
  obtain ⟨_,p,hp,eq⟩ := h.anchor hx
  exact h.edge i hi (not_disjoint_iff.mpr ⟨x,xi,mem_biUnion.mpr ⟨p,hp,by simp [eq]⟩⟩)

lemma Frame.other (h : Frame r o) {x i} (hx : x ∈ anchors r o) (hi : i ∈ K)
    (xi : x ∈ r i) : ∃ y ∈ Z, x ≠ y ∧ r i = {x,y} := by
  obtain ⟨a,b,n,e⟩ := card_eq_two.mp (h.two hx hi xi)
  obtain ⟨y,ny,ey⟩ : ∃ y, x ≠ y ∧ r i = {x,y} := by
    rw [e] at xi
    rcases mem_insert.mp xi with rfl|h'
    · exact ⟨b,n,e⟩
    rw [mem_singleton.mp h']
    exact ⟨a,n.symm,e.trans (pair_comm _ _)⟩
  have avoid (B : Finset ℕ) (ev : Even (r i ∩ B).card) (nx : x ∉ B) : y ∉ B := by
    intro yin
    have eq : r i ∩ B = {y} := by ext u; simp [ey]; grind
    rw [eq,card_singleton] at ev
    exact (by decide : ¬Even (1:ℕ)) ev
  have z := (h.anchor hx).1
  have yd := h.inside _ (k_in hi) (show y ∈ r i by simp [ey])
  have l := avoid L (h.coded _ (k_in hi)).1 (by simp [L,Z] at *; omega)
  have u := avoid R (h.coded _ (k_in hi)).2 (by simp [R,Z] at *; omega)
  refine ⟨y,?_,ny,ey⟩
  simp only [Z,L,R,D,mem_range,mem_union,mem_Ico] at l u yd ⊢
  omega

def flags (r : ℕ → Finset ℕ) (o : ℕ → ℕ) (ban : ℕ) :=
  (((anchors r o).sigma (fun x => atChild r x)).filter fun p => p.2 ≠ ban)

lemma Frame.many (h : Frame r o) (ban : ℕ) : 32 ≤ (flags r o ban).card := by
  let S := (anchors r o).sigma fun x => atChild r x
  have total : 34 ≤ S.card := by
    unfold S
    rw [card_sigma]
    exact le_trans (by rw [sum_const,h.anchor_count];decide :
      34 ≤ ∑ _ ∈ anchors r o, 2)
      (sum_le_sum fun x hx => h.twice hx)
  let T := S.filter fun p => p.2 = ban
  have few : T.card ≤ 2 := by
    by_cases nt : T.Nonempty
    · obtain ⟨⟨x,i⟩,hi⟩ := nt
      obtain ⟨hi,eq⟩ := mem_filter.mp hi
      obtain ⟨hx,hxi⟩ := mem_sigma.mp hi
      obtain ⟨ki,xi⟩ := mem_filter.mp hxi
      have c : (r ban).card = 2 := by rw [← eq]; exact h.two hx ki xi
      rw [← c]
      apply card_le_card_of_injOn (fun p => p.1)
      · intro p hp
        obtain ⟨h,e⟩ := mem_filter.mp hp
        rw [← e]
        exact (mem_filter.mp (mem_sigma.mp h).2).2
      intro a ha b hb he
      exact Sigma.ext he (heq_of_eq ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm))
    rw [not_nonempty_iff_eq_empty.mp nt,card_empty]
    decide
  have t : T.card + (flags r o ban).card = S.card := card_filter_add_card_filter_not _
  omega

/-- Discard at most one edge. There are still more incidences (at
least 32) than unanchored zero labels (31). Either an edge has two
anchored ends, or two edges share an unanchored end. The resulting
linear relation needs at most two parent rows and two edges. -/
theorem Frame.relation (h : Frame r o) (ban : ℕ) :
    ∃ i ∈ K, i ≠ ban ∧ ∃ U : Finset ℕ, r i ⊆ U ∧ U.card ≤ 56 ∧
      ∀ x ∉ U, ∀ d : ℕ → ℝ,
        (∀ p ∈ P, x ∉ r p → ∑ z ∈ gap r o p, d z = 0) →
        (∀ j ∈ K, j ≠ ban → j ≠ i → x ∉ r j → ∑ z ∈ r j, d z = 0) →
        ∑ z ∈ r i, d z = 0 := by
  classical
  let T := flags r o ban
  have spec (t) (ht : t ∈ T) :
      t.1 ∈ anchors r o ∧ t.2 ∈ K ∧ t.2 ≠ ban ∧
      ∃ y ∈ Z, t.1 ≠ y ∧ r t.2 = {t.1,y} := by
    obtain ⟨ht,ne⟩ := mem_filter.mp ht
    obtain ⟨a,b⟩ := mem_sigma.mp ht
    obtain ⟨c,d⟩ := mem_filter.mp b
    exact ⟨a,c,ne,h.other a c d⟩
  choose! f hf using fun t ht => (spec t ht).2.2.2
  have localZero (a) (ha : a ∈ anchors r o) : ∃ V : Finset ℕ, V.card ≤ 26 ∧
      ∀ x ∉ V, ∀ d : ℕ → ℝ, (∀ p ∈ P, x ∉ r p → ∑ z ∈ gap r o p, d z = 0) →
        d a = 0 := by
    obtain ⟨_,p,hp,eq⟩ := h.anchor ha
    exact ⟨r p,(h.size _ hp).2.1,fun x hx d z => by simpa [eq] using z p hp hx⟩
  by_cases inside : ∃ t ∈ T, f t ∈ anchors r o
  · obtain ⟨t,ht,hf'⟩ := inside
    obtain ⟨a,b,c,_⟩ := spec t ht
    obtain ⟨_,ne,e⟩ := hf t ht
    obtain ⟨U,cu,u⟩ := localZero t.1 a
    obtain ⟨V,cv,v⟩ := localZero _ hf'
    refine ⟨_,b,c,r t.2 ∪ (U ∪ V),subset_union_left,?_,?_⟩
    · have ri : (r t.2).card = 2 := by simp [e,ne]
      have := card_union_le (r t.2) (U ∪ V)
      have := card_union_le U V
      omega
    intro x hx d z _
    simp only [mem_union,not_or] at hx
    rw [e,sum_pair ne,u x hx.2.1 d z,v x hx.2.2 d z,add_zero]
  push Not at inside
  have sub : anchors r o ⊆ Z := fun _ a => (h.anchor a).1
  have small : (Z \ anchors r o).card < T.card := by
    rw [card_sdiff_of_subset sub,h.anchor_count,show Z.card = 48 by decide]
    exact h.many ban
  obtain ⟨t,ht,s,hs,ns,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to small (f := f)
    (fun t ht => mem_sdiff.mpr ⟨(hf t ht).1,inside t ht⟩)
  obtain ⟨a,b,c,_⟩ := spec t ht
  obtain ⟨a',b',c',_⟩ := spec s hs
  obtain ⟨_,ne,e⟩ := hf t ht
  obtain ⟨_,ne',e'⟩ := hf s hs
  have diff : s.2 ≠ t.2 := by
    intro st
    apply ns
    have el : t.1 ∈ r s.2 := by rw [st,e];simp
    rw [e',← eq] at el
    exact Sigma.ext ((mem_insert.mp el).resolve_right
      (fun u => ne (mem_singleton.mp u))) (heq_of_eq st.symm)
  obtain ⟨U,cu,u⟩ := localZero t.1 a
  obtain ⟨V,cv,v⟩ := localZero s.1 a'
  refine ⟨_,b,c,(r t.2 ∪ r s.2) ∪ (U ∪ V),subset_union_left.trans subset_union_left,?_,?_⟩
  · have ri : (r t.2).card = 2 := by simp [e,ne]
    have rj : (r s.2).card = 2 := by simp [e',ne']
    have := card_union_le (r t.2 ∪ r s.2) (U ∪ V)
    have := card_union_le (r t.2) (r s.2)
    have := card_union_le U V
    omega
  intro x hx d z z'
  simp only [mem_union,not_or] at hx
  have g := z' _ b' c' diff hx.1.2
  rw [e',sum_pair ne',v x hx.2.2 d z,zero_add] at g
  rw [e,sum_pair ne,u x hx.2.1 d z,zero_add,eq,g]

/-- A homogeneous system with fewer rows than variables. -/
lemma null_system {V J : Finset ℕ} (small : J.card < V.card) (f : ℕ → Finset ℕ) :
    ∃ d : ℕ → ℝ, (∃ x ∈ V, d x ≠ 0) ∧ ∀ i ∈ J, ∑ z ∈ f i, d z = 0 := by
  let extend (w : V → ℝ) (x) := if h : x ∈ V then w ⟨x,h⟩ else 0
  let T : (V → ℝ) →ₗ[ℝ] (J → ℝ) :=
    { toFun w i := ∑ x ∈ f i, extend w x
      map_add' := by
        intro u v
        funext i
        simp only [Pi.add_apply,← sum_add_distrib]
        exact sum_congr rfl fun x _ => by by_cases h : x ∈ V <;> simp [extend,h]
      map_smul' := by
        intro c u
        funext i
        simp only [RingHom.id_apply, Pi.smul_apply,smul_eq_mul,mul_sum]
        exact sum_congr rfl fun x _ => by by_cases h : x ∈ V <;> simp [extend,h] }
  have ne : ¬Function.Injective T := by
    intro inj
    have card := LinearMap.finrank_le_finrank_of_injective inj
    rw [Module.finrank_pi,Module.finrank_pi,Fintype.card_coe,Fintype.card_coe] at card
    exact small.not_ge card
  unfold Function.Injective at ne
  push Not at ne
  obtain ⟨u,v,h,n⟩ := ne
  refine ⟨extend (u-v),?_,?_⟩
  · by_contra! zero
    apply n
    funext x
    exact sub_eq_zero.mp (by simpa [extend,x.property] using zero x x.property)
  · have t : T (u-v) = 0 := by rw [map_sub,h,sub_self]
    intro i hi
    exact congrFun t ⟨i,hi⟩

lemma Frame.total (h : Frame r o) (d : ℕ → ℝ) (z : ∀ p ∈ P, ∑ x ∈ r p, d x = 0) :
    ∑ x ∈ D, d x = 0 := by
  have row (p) (hp : p ∈ P) : ∑ x ∈ D, (if x ∈ r p then d x else 0) = 0 := by
    rw [sum_ite_mem,inter_eq_right.mpr (h.inside _ (p_in hp)),z p hp]
  have t := sum_eq_zero row
  rw [sum_comm] at t
  have col (x) (hx : x ∈ D) : (∑ p ∈ P, if x ∈ r p then d x else 0) = 3 * d x := by
    rw [← sum_filter,sum_const,h.cover x hx,nsmul_eq_mul];norm_num
  rw [sum_congr rfl col,← mul_sum] at t
  exact (mul_eq_zero.mp t).resolve_left (by norm_num)

def Hubs (r : ℕ → Finset ℕ) := D.filter fun x =>
  let E := atChild r x
  E.card = 3 ∧ ∀ i ∈ E, ∃ y ∈ r i, ∀ j ∈ E.erase i, y ∉ r j

/-- Use two local dependencies away from a hub. On parents missing it,
we can replace a parent row by the gap row before deleting the two
dependent child equations. This keeps the recovery triangular. -/
theorem Frame.kernel (h : Frame r o) (many : 113 ≤ (Hubs r).card) :
    ∃ x ∈ Hubs r, ∃ d : ℕ → ℝ, (∃ z ∈ D, d z ≠ 0) ∧ (∑ z ∈ D, d z) = 0 ∧
      ∀ i ∈ I, i ∉ atChild r x → ∑ z ∈ r i, d z = 0 := by
  obtain ⟨a,ha,_,U,su,cu,ru⟩ := h.relation 175
  obtain ⟨b,hb,ne,V,sv,cv,rv⟩ := h.relation a
  have miss : ¬ Hubs r ⊆ U ∪ V := by
    intro hs
    have := (card_le_card hs).trans (card_union_le _ _)
    omega
  obtain ⟨x,hx,out⟩ := not_subset.mp miss
  have xu : x ∉ U := fun t => out (mem_union_left _ t)
  have xv : x ∉ V := fun t => out (mem_union_right _ t)
  let T := atChild r x
  have ht : T.card = 3 := (mem_filter.mp hx).2.1
  have ti : T ⊆ I := (filter_subset ..).trans k_in
  have na : a ∉ T := fun z => xu (su (mem_filter.mp z).2)
  have nb : b ∉ T := fun z => xv (sv (mem_filter.mp z).2)
  let J := ((I \ T).erase a).erase b
  have small : J.card < D.card := by
    unfold J
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne,mem_sdiff.mpr ⟨k_in hb,nb⟩⟩),
      card_erase_of_mem (mem_sdiff.mpr ⟨k_in ha,na⟩),card_sdiff_of_subset ti,ht]
    simp [I,D]
  let f := fun i => if i ∈ P ∧ x ∉ r i then gap r o i else r i
  obtain ⟨d,nz,zero⟩ := null_system small f
  have pa (p) (hp : p ∈ P) : ∑ z ∈ f p, d z = 0 := by
    have n : p ∉ K := by simp [K,P] at hp ⊢;omega
    exact zero p (mem_erase.mpr ⟨fun e => n (e.symm ▸ hb),
      mem_erase.mpr ⟨fun e => n (e.symm ▸ ha),mem_sdiff.mpr
        ⟨p_in hp,fun t => n (mem_filter.mp t).1⟩⟩⟩)
  have free (p) (hp : p ∈ P) (nx : x ∉ r p) : ∑ z ∈ gap r o p, d z = 0 := by
    simpa [f,hp,nx] using pa p hp
  have child (i) (hi : i ∈ K) (ia : i ≠ a) (ib : i ≠ b) (nx : x ∉ r i) :
      ∑ z ∈ r i, d z = 0 := by
    have ip : i ∉ P := by simp [P,K] at hi ⊢;omega
    have j : i ∈ J := mem_erase.mpr ⟨ib,mem_erase.mpr ⟨ia,mem_sdiff.mpr
      ⟨k_in hi,fun t => nx (mem_filter.mp t).2⟩⟩⟩
    simpa [f,ip] using zero i j
  have zb := rv x xv d free child
  have rest (i) (hi : i ∈ K) (ia : i ≠ a) (nx : x ∉ r i) :
      ∑ z ∈ r i, d z = 0 := by
    by_cases ib : i = b
    · subst i;exact zb
    exact child i hi ia ib nx
  have za := ru x xu d free fun i hi _ ia nx => rest i hi ia nx
  have all (i) (hi : i ∈ K) (nx : x ∉ r i) : ∑ z ∈ r i, d z = 0 := by
    by_cases ia : i = a
    · subst i;exact za
    exact rest i hi ia nx
  have parent (p) (hp : p ∈ P) : ∑ z ∈ r p, d z = 0 := by
    by_cases nx : x ∉ r p
    · rw [← sum_sdiff (f := d) (h.content hp),sum_biUnion (h.siblings p)]
      refine add_eq_zero_iff_eq_neg.mpr ?_
      have u : (∑ i ∈ kids o p, ∑ z ∈ r i, d z) = 0 := by
        refine sum_eq_zero fun i hi => all i (mem_filter.mp hi).1 ?_
        exact fun z => nx (h.content hp (mem_biUnion.mpr ⟨i,hi,z⟩))
      rw [u,neg_zero]
      exact free p hp nx
    simpa [f,hp,nx] using pa p hp
  refine ⟨x,hx,d,nz,h.total d parent,?_⟩
  intro i hi no
  by_cases ip : i ∈ P
  · exact parent i ip
  have ki : i ∈ K := by simp [I,K,P] at hi ip ⊢;omega
  exact all i ki fun z => no (mem_filter.mpr ⟨ki,z⟩)

/-- Strictly positive common midpoint for three sets having a common
point and a private point each. It can dominate any prescribed perturbation. -/
lemma midpoint {x : ℕ} {E : Finset ℕ}
    (hx : x ∈ D) (inD : ∀ i ∈ E, r i ⊆ D) (hub : ∀ i ∈ E, x ∈ r i)
    (size : E.card = 3) (priv : ∀ i ∈ E, ∃ y ∈ r i, ∀ j ∈ E.erase i, y ∉ r j)
    (d : ℕ → ℝ) :
    ∃ m : ℕ → ℝ, (∀ z ∈ D, |d z| < m z) ∧
      ∀ i ∈ E, (∑ z ∈ D, m z) = 2 * ∑ z ∈ r i, m z := by
  classical
  choose! y hy uniq using priv
  let b := fun z => |d z| + 1
  let B := ∑ z ∈ D, b z
  let c := fun i => 2*B - ∑ z ∈ r i, b z
  have pos (i) (hi : i ∈ E) : B ≤ c i := by
    have le : (∑ z ∈ r i,b z) ≤ B := sum_le_sum_of_subset_of_nonneg (inD i hi)
      (fun z _ _ => by unfold b; positivity)
    unfold c
    linarith
  have nn : 0 ≤ B := sum_nonneg fun _ _ => by unfold b; positivity
  let a := fun z => b z + ∑ i ∈ E, if y i = z then c i else 0
  have mass (U : Finset ℕ) : (∑ z ∈ U, a z) =
      (∑ z ∈ U, b z) + ∑ i ∈ E, if y i ∈ U then c i else 0 := by
    unfold a
    rw [sum_add_distrib,sum_comm]
    simp
  have eq (i) (hi : i ∈ E) : (∑ z ∈ r i, a z) = 2*B := by
    rw [mass,sum_eq_single_of_mem i hi,ite_eq_left (hy i hi)]
    · unfold c
      ring
    intro j hj ne
    exact ite_eq_right (uniq j hj i (mem_erase.mpr ⟨ne.symm,hi⟩))
  let s := (∑ z ∈ D, a z) - 4*B
  have ns : 0 ≤ s := by
    have ub : (∑ _ ∈ E, B) ≤ ∑ i ∈ E, if y i ∈ D then c i else 0 :=
      sum_le_sum fun i hi => by rw [ite_eq_left (inD _ hi (hy _ hi))];exact pos i hi
    rw [sum_const,size,nsmul_eq_mul] at ub
    norm_num at ub
    unfold s
    rw [mass]
    change 0 ≤ B + _ - 4*B
    linarith
  refine ⟨fun z => a z + if x = z then s else 0,?_,?_⟩
  · intro z _
    have hs : 0 ≤ ∑ i ∈ E, if y i = z then c i else 0 :=
      sum_nonneg fun i hi => by split;exact nn.trans (pos i hi);exact le_rfl
    have add : 0 ≤ if x = z then s else 0 := by split;exact ns;exact le_rfl
    simp only [a,b]
    linarith only [hs,add]
  intro i hi
  have each (U : Finset ℕ) (hu : x ∈ U) :
      (∑ z ∈ U, (a z + if x = z then s else 0)) = (∑ z ∈ U, a z) + s := by
    rw [sum_add_distrib,sum_ite_eq,ite_eq_left hu]
  rw [each D hx,each _ (hub _ hi),eq i hi]
  unfold s
  ring

lemma lin_eq (U : Finset ℕ) (sub : U ⊆ D) (w : ℕ → ℝ) :
    (∑ z ∈ D, if z ∈ U then -w z else w z) = (∑ z ∈ D, w z) - 2 * ∑ z ∈ U, w z := by
  have eq (z) : (if z ∈ U then -w z else w z) =
      w z - 2 * if z ∈ U then w z else 0 := by split <;> ring
  simp_rw [eq]
  rw [sum_sub_distrib,← mul_sum,sum_ite_mem,inter_eq_right.mpr sub]

end AnchorRows
open AnchorRows

theorem Conjectures.TriangleLogSaving.Nc06 : (open scoped Classical in
let D := Finset.range 171
let I := Finset.range 175
let P := Finset.range 28
let K := Finset.Ico 28 175
let enc := fun U : Finset ℕ =>
  Even (U ∩ (Finset.Ico 48 91 ∪ Finset.Ico 134 171)).card ∧
  Even (U ∩ Finset.Ico 91 171).card
let lin := fun (U : Finset ℕ) (w : ℕ → ℝ) => ∑ i ∈ D, if i ∈ U then -w i else w i
let design := fun (r : ℕ → Finset ℕ) (owner : ℕ → ℕ) =>
  let gap := fun p => r p \ ((K.filter fun i => owner i = p).biUnion r)
  (∀ i ∈ I, r i ⊆ D) ∧ (I.image r).card = 175 ∧
  (∀ x ∈ D, (P.filter fun p => x ∈ r p).card = 3) ∧
  (∀ W ∈ P.powersetCard 4, ∃ i ∈ W, ∃ j ∈ W, i ≠ j ∧ Disjoint (r i) (r j)) ∧
  (∀ p ∈ P, 11 ≤ (r p).card ∧ (r p).card ≤ 26 ∧ 1 ≤ (gap p).card ∧ (gap p).card ≤ 2) ∧
  (P.filter fun p => (gap p).card = 2).card = 11 ∧
  (∀ i ∈ K, owner i ∈ P ∧ r i ⊆ r (owner i) ∧ 2 ≤ (r i).card ∧ (r i).card ≤ 7) ∧
  (∀ i ∈ K, ∀ j ∈ K, i ≠ j → owner i = owner j → Disjoint (r i) (r j)) ∧
  (∀ i ∈ K, ¬ Disjoint (r i) (P.biUnion gap) → (r i).card = 2) ∧
  (∀ i ∈ I, enc (r i)) ∧
  (∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint (gap p) (gap q))
∀ r owner, design r owner →
  let hubs := D.filter fun x =>
    let E := K.filter fun i => x ∈ r i
    E.card = 3 ∧ ∀ i ∈ E, ∃ y ∈ r i, ∀ j ∈ E.erase i, y ∉ r j
  113 ≤ hubs.card →
  ∃ w v : ℕ → ℝ, (∀ i ∈ D, 0 < w i ∧ 0 < v i) ∧
    (∑ i ∈ D, w i) = ∑ i ∈ D, v i ∧ (∃ i ∈ D, w i ≠ v i) ∧
    ∀ j ∈ I, (lin (r j) w)^2 = (lin (r j) v)^2) := by
  intro D I P K enc lin design r o hr hubs n
  obtain ⟨inside,_,cover,_,size,pairs,child,sep,edge,coded,apart⟩ := hr
  have h : Frame r o := ⟨inside,cover,size,pairs,child,sep,edge,coded,apart⟩
  obtain ⟨x,hx,d,⟨z,hz,nz⟩,sum,keep⟩ := h.kernel n
  obtain ⟨xd,ct,priv⟩ := mem_filter.mp hx
  obtain ⟨m,dom,half⟩ := midpoint xd (fun i hi => inside i (k_in (mem_filter.mp hi).1))
    (fun _ hi => (mem_filter.mp hi).2) ct priv d
  refine ⟨fun i => m i + d i,fun i => m i - d i,?_,?_,⟨z,hz,?_⟩,?_⟩
  · intro i hi
    obtain ⟨a,b⟩ := abs_lt.mp (dom i hi)
    constructor <;> linarith
  · rw [show D = AnchorRows.D from rfl,sum_add_distrib,sum_sub_distrib,sum,add_zero,sub_zero]
  · exact fun e => nz (by linarith)
  intro j hj
  unfold lin
  rw [show D = AnchorRows.D from rfl,lin_eq _ (inside j hj),lin_eq _ (inside j hj)]
  simp only [sum_add_distrib,sum_sub_distrib,sum]
  apply sq_eq_sq_iff_eq_or_eq_neg.mpr
  by_cases active : j ∈ atChild r x
  · right; linarith [half j active]
  left; linarith [keep j hj active]
