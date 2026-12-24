import Conjectures.Cuts.Refuteb9f3d7ff1b9035fa0321a085.Holes
import Conjectures.Cuts.Refuteb9f3d7ff1b9035fa0321a085.Count
import Conjectures.Cuts.Refuteb9f3d7ff1b9035fa0321a085.Sparse

noncomputable section
namespace KCSix.Design
open Finset
variable {F : Design} {p q i x y z : ℕ}

private def center (F : Design) (p : ℕ) : ℕ :=
  if h : p ∈ F.singles then Classical.choose (card_eq_one.mp (mem_filter.mp h).2) else 0

private lemma centerEq (hp : p ∈ F.singles) : F.gap p = {F.center p} := by
  rw [center,dite_eq_left hp]
  exact Classical.choose_spec (card_eq_one.mp (mem_filter.mp hp).2)

private lemma centerIn (hp : p ∈ F.singles) : F.center p ∈ F.gap p := by
  rw [centerEq hp]
  simp

private lemma centerCluster (hp : p ∈ F.singles) : F.center p ∈ F.cluster p := by
  have m : F.center p ∈ F.piece p := by rw [pp (mem_filter.mp hp).1];exact centerIn hp
  exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨pi (mem_filter.mp hp).1,meet m (centerIn hp)⟩,m⟩

private def DistinctGaps (F : Design) : Prop :=
  ∀ {p q a : ℕ}, p ∈ P → q ∈ P → p ≠ q → a ∈ F.gap p → a ∈ F.gap q → False

private lemma childEdge (dg : DistinctGaps F) (g : F.Rules) (hp : p ∈ F.singles)
    (hx : x ∈ F.cluster p) (ne : F.center p ≠ x) : ∃ i ∈ C, F.r i = {F.center p,x} := by
  have pm := (mem_filter.mp hp).1
  obtain ⟨i,hi,eq⟩ := g.edge pm (centerEq hp) hx ne
  rcases parts hi with k|k
  · rw [pp k] at eq
    by_cases ip : i = p
    · subst i
      have h : x ∈ F.gap p := by rw [eq];simp
      rw [centerEq hp] at h
      exact (ne (mem_singleton.mp h).symm).elim
    exact (dg pm k (Ne.symm ip) (centerIn hp) (by rw [eq];simp)).elim
  exact ⟨i,k,by simpa only [piece, ite_eq_right (notP k)] using eq⟩

private lemma starSize (dg : DistinctGaps F) (g : F.Rules)
    (inj : Set.InjOn F.r (↑I : Set ℕ)) (hp : p ∈ F.singles) :
    (F.cluster p).card = 3 := by
  let a := F.center p
  have pm := (mem_filter.mp hp).1
  have ag : a ∈ F.gap p := centerIn hp
  obtain ⟨q,t,h⟩ := F.hubAt pm (mem_sdiff.mp ag).1
  have kid (u : ℕ) (um : u ∈ P) (pu : p ≠ u) (au : a ∈ F.r u) :
      ∃ i ∈ F.kids u, ∃ x, a ≠ x ∧ F.r i = {a,x} := by
    obtain ⟨i,hi,ai⟩ := mem_biUnion.mp (show a ∈ (F.kids u).biUnion F.r by
      by_contra n
      exact dg pm um pu ag (mem_sdiff.mpr ⟨au,n⟩))
    obtain ⟨x,xi,ax⟩ := twoPick a (F.sizes (F.ki hi)).1
    have size := g.pairs i (F.ki hi) (meet ai (mem_biUnion.mpr ⟨p,pm,ag⟩))
    have sub : ({a,x} : PtSet) ⊆ F.r i := insert_subset_iff.mpr ⟨ai,singleton_subset_iff.mpr xi⟩
    exact ⟨i,hi,x,ax,(eq_of_subset_of_card_le sub (by simp [size,ax])).symm⟩
  obtain ⟨i,hi,x,ax,ei⟩ := kid q h.qm h.pq h.aq
  obtain ⟨j,hj,y,ay,ej⟩ := kid t h.tm h.pt h.at'
  have xy : x ≠ y := by
    rintro rfl
    exact distinctKid hi hj h.qt (inj (ci (F.ki hi)) (ci (F.ki hj)) (ei.trans ej.symm))
  have sub {k b : ℕ} (hk : k ∈ C) (e : F.r k = {a,b}) : b ∈ F.cluster p := by
    have cv : F.piece k = {a,b} := by simp [piece,notP hk,e]
    have ak : a ∈ F.piece k := by rw [cv];simp
    exact mem_biUnion.mpr ⟨k,mem_filter.mpr ⟨ci hk,meet ak ag⟩,by rw [cv];simp⟩
  have eq : F.cluster p = {a,x,y} := by
    apply Subset.antisymm
    · intro b hb
      by_cases ab : a = b
      · exact mem_insert.mpr (.inl ab.symm)
      obtain ⟨l,hl,el⟩ := childEdge dg g hp hb ab
      have al : a ∈ F.r l := by rw [el];simp [a]
      have bl : b ∈ F.r l := by rw [el];simp
      have kl := F.ck hl
      rcases h.limit (F.pc hl) (F.childSub kl al) with u|u|u <;> rw [u] at kl
      · exact ((mem_sdiff.mp ag).2 (mem_biUnion.mpr ⟨l,kl,al⟩)).elim
      · rw [F.uniq kl hi al (by rw [ei];simp),ei] at bl
        simp only [mem_insert,mem_singleton] at bl ⊢
        exact bl.imp_right Or.inl
      · rw [F.uniq kl hj al (by rw [ej];simp),ej] at bl
        simp only [mem_insert,mem_singleton] at bl ⊢
        exact bl.imp_right Or.inr
    · exact insert_subset_iff.mpr ⟨centerCluster hp,insert_subset_iff.mpr
        ⟨sub (F.ki hi) ei,singleton_subset_iff.mpr (sub (F.ki hj) ej)⟩⟩
  rw [eq]
  simp [ax,ay,xy]

private def pairsIn (F : Design) (V : PtSet) : Finset PtSet :=
  (C.filter (fun i => (F.r i).card = 2 ∧ F.r i ⊆ V)).image F.r

private lemma pairIn {V : PtSet} (ed : ∃ i ∈ C, F.r i = {x,y}) (xy : x ≠ y)
    (mx : x ∈ V) (my : y ∈ V) : ({x,y} : PtSet) ∈ F.pairsIn V := by
  obtain ⟨i,hi,e⟩ := ed
  exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,by rw [e];simp [xy],by rw [e];exact insert_subset_iff.mpr ⟨mx,singleton_subset_iff.mpr my⟩⟩,e⟩

/-- Count the two-point children supported on the selected centers
and at most two additional points. -/
private lemma supportBound (g : F.Rules) {S : PtSet} (hs : S ⊆ F.singles) (n : S.card ≤ 4)
    (X : PtSet) (nx : X.card ≤ 2) :
    (F.pairsIn (S.image F.center ∪ X)).card ≤ X.card + 1 := by
  let T := S.image F.center ∪ X
  let J := C.filter (fun i => (F.r i).card = 2 ∧ F.r i ⊆ T)
  apply (card_image_le (s:=J) (f:=F.r)).trans
  by_contra! bad
  obtain ⟨A,hA,sz⟩ := exists_subset_card_eq (show X.card + 2 ≤ J.card by omega)
  have sp : S ⊆ P := fun _ h => (mem_filter.mp (hs h)).1
  have ac : A ⊆ C := fun _ h => (mem_filter.mp (hA h)).1
  have ds : Disjoint S A := disjoint_left.mpr (fun _ h k => notP (ac k) (sp h))
  have ub : S ∪ A ⊆ I := union_subset (sp.trans pi) (ac.trans ci)
  have sb : (S ∪ A).card ≤ 8 := by rw [card_union_of_disjoint ds];omega
  have ppb : ((S ∪ A) ∩ P).card ≤ 4 := by
    apply (card_le_card (show (S ∪ A) ∩ P ⊆ S from ?_)).trans n
    intro i hi
    obtain ⟨u,k⟩ := mem_inter.mp hi
    exact (mem_union.mp u).resolve_right (fun m => notP (ac m) k)
  have tiny : ∀ i ∈ S ∪ A, i ∈ C → (F.r i).card = 2 := by
    intro i hi k
    exact (mem_filter.mp (hA ((mem_union.mp hi).resolve_left
      (fun m => notP k (sp m))))).2.1
  have cover : ∀ i ∈ S ∪ A, F.piece i ⊆ T := by
    intro i hi
    rcases mem_union.mp hi with w|w
    · rw [pp (sp w),centerEq (hs w)]
      exact singleton_subset_iff.mpr (mem_union_left _ (mem_image_of_mem F.center w))
    · simpa only [piece, ite_eq_right (notP (ac w))] using (mem_filter.mp (hA w)).2.2
  have h := g.sparse ub sb ppb tiny cover
  rw [card_union_of_disjoint ds] at h
  have l : T.card ≤ S.card + X.card :=
    (card_union_le _ _).trans (Nat.add_le_add_right card_image_le _)
  omega

private def Limited (F : Design) (V : PtSet) : Prop :=
  ∀ (X : PtSet), X.card ≤ 2 → (F.pairsIn (V ∪ X)).card ≤ X.card + 1

private lemma pairMono {V W : PtSet} (inc : V ⊆ W) : F.pairsIn V ⊆ F.pairsIn W := by
  intro U h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  obtain ⟨ic,m,n⟩ := mem_filter.mp hi
  exact mem_image.mpr ⟨i,mem_filter.mpr ⟨ic,m,n.trans inc⟩,rfl⟩

private lemma pairSub {V U : PtSet} (m : U ∈ F.pairsIn V) : U ⊆ V := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp m
  exact (mem_filter.mp hi).2.2

variable {V : PtSet} {u v w : ℕ}

private lemma Limited.one (l : F.Limited V) : (F.pairsIn V).card ≤ 1 := by
  simpa using l ∅ (by simp)

private structure Via (F : Design) (V : PtSet) (x y z : ℕ) : Prop where
  xv : x ∈ V
  yv : y ∈ V
  zn : z ∉ V
  xy : x ≠ y
  xz : ∃ i ∈ C, F.r i = {x,z}
  yz : ∃ i ∈ C, F.r i = {y,z}

private lemma Via.eq (l : F.Limited V) (h : Via F V x y z) :
    F.pairsIn (V ∪ {z}) = {{x,z},{y,z}} ∧ (F.pairsIn (V ∪ {z})).card = 2 := by
  have nx : x ≠ z := fun e => h.zn (e ▸ h.xv)
  have ny : y ≠ z := fun e => h.zn (e ▸ h.yv)
  have neq : ({x,z} : PtSet) ≠ {y,z} := by
    intro e
    have a : x ∈ ({y,z} : PtSet) := e ▸ (show x ∈ ({x,z} : PtSet) by simp)
    simp [h.xy,nx] at a
  have sub : ({{x,z},{y,z}} : Finset PtSet) ⊆ F.pairsIn (V ∪ {z}) :=
    insert_subset_iff.mpr ⟨pairIn h.xz nx (mem_union_left _ h.xv) (by simp),
      singleton_subset_iff.mpr (pairIn h.yz ny (mem_union_left _ h.yv) (by simp))⟩
  have sz : ({{x,z},{y,z}} : Finset PtSet).card = 2 := by simp [neq]
  have b := l {z} (by simp)
  rw [card_singleton] at b
  have e := (eq_of_subset_of_card_le sub (sz.symm ▸ b : (F.pairsIn (V ∪ {z})).card ≤
      ({{x,z},{y,z}} : Finset PtSet).card)).symm
  exact ⟨e,by rw [e,sz]⟩

private lemma Via.contains (h : Via F V x y z) (l : F.Limited V) {a : PtSet}
    (m : a ∈ F.pairsIn (V ∪ {z})) : z ∈ a := by
  rw [(h.eq l).1] at m
  simp only [mem_insert,mem_singleton] at m
  rcases m with rfl|rfl <;> simp

private lemma Via.noDirect (h : Via F V x y z) (l : F.Limited V) {a : PtSet}
    (m : a ∈ F.pairsIn V) : False :=
  h.zn (pairSub m (h.contains l (pairMono (subset_union_left (s₂:={z})) m)))

private lemma Via.same (h : Via F V x y z) (k : Via F V u v w) (l : F.Limited V) :
    ({x,y} : PtSet) = {u,v} := by
  have zw : z = w := by
    by_contra ne
    have ds : Disjoint (F.pairsIn (V ∪ {z})) (F.pairsIn (V ∪ {w})) := by
      refine disjoint_left.mpr ?_
      intro a ha hb
      have m := pairSub hb (h.contains l ha)
      exact ne (mem_singleton.mp ((mem_union.mp m).resolve_left h.zn))
    have sub : F.pairsIn (V ∪ {z}) ∪ F.pairsIn (V ∪ {w}) ⊆ F.pairsIn (V ∪ {z,w}) := by
      apply union_subset <;> apply pairMono <;> apply union_subset_union (Subset.refl _) <;> simp
    have b := (card_le_card sub).trans (l {z,w} (by simp [ne]))
    rw [card_union_of_disjoint ds,(h.eq l).2,(k.eq l).2] at b
    simp [ne] at b
  subst w
  have eq := (h.eq l).1.symm.trans (k.eq l).1
  have nx : z ≠ x := fun e => h.zn (e.symm ▸ h.xv)
  have ny : z ≠ y := fun e => h.zn (e.symm ▸ h.yv)
  have nu : z ≠ u := fun e => k.zn (e.symm ▸ k.xv)
  have nv : z ≠ v := fun e => k.zn (e.symm ▸ k.yv)
  ext i
  by_cases iz : i = z
  · subst i
    simp [nx,ny,nu,nv]
  have a := congrArg (fun E : Finset PtSet => i ∈ E.biUnion id) eq
  simpa [iz,or_comm] using (Iff.of_eq a)

private lemma pathOfOverlap (dg : DistinctGaps F) (g : F.Rules)
    (hp : p ∈ F.singles) (hq : q ∈ F.singles) (xy : F.center p ≠ F.center q)
    (xp : F.center p ∈ V) (yq : F.center q ∈ V) (l : F.Limited V)
    (ov : ¬Disjoint (F.cluster p) (F.cluster q)) :
    ({F.center p,F.center q} : PtSet) ∈ F.pairsIn V ∨
      ∃ z, Via F V (F.center p) (F.center q) z := by
  obtain ⟨z,zp,zq⟩ := not_disjoint_iff.mp ov
  by_cases xz : F.center p = z
  · subst z
    left
    rw [pair_comm]
    exact pairIn (childEdge dg g hq zq xy.symm) xy.symm yq xp
  by_cases yz : F.center q = z
  · subst z
    exact .inl (pairIn (childEdge dg g hp zp xy) xy xp yq)
  have ex := childEdge dg g hp zp xz
  have ey := childEdge dg g hq zq yz
  have zn : z ∉ V := by
    intro zv
    have e := card_le_one.mp l.one _ (pairIn ex xz xp zv) _ (pairIn ey yz yq zv)
    have m : F.center p ∈ ({F.center q,z} : PtSet) := by rw [← e];simp
    simp [xy,xz] at m
  exact .inr ⟨z,xp,yq,zn,xy,ex,ey⟩

private lemma starsUnique (dg : DistinctGaps F) (g : F.Rules)
    (inj : Set.InjOn F.center (↑F.singles : Set ℕ))
    (hp : p ∈ F.singles) (hq : q ∈ F.singles) (pq : p ≠ q)
    (ov : ¬Disjoint (F.cluster p) (F.cluster q))
    (hu : u ∈ F.singles) (hv : v ∈ F.singles) (uv : u ≠ v)
    (ow : ¬Disjoint (F.cluster u) (F.cluster v)) :
    ({p,q} : PtSet) = {u,v} := by
  let S : PtSet := {p,q} ∪ {u,v}
  have s1 : ({p,q} : PtSet) ⊆ F.singles :=
    insert_subset_iff.mpr ⟨hp,singleton_subset_iff.mpr hq⟩
  have s2 : ({u,v} : PtSet) ⊆ F.singles :=
    insert_subset_iff.mpr ⟨hu,singleton_subset_iff.mpr hv⟩
  have card : S.card ≤ 4 := (card_union_le _ _).trans (by simp [pq,uv])
  have l : F.Limited (S.image F.center) := supportBound g (union_subset s1 s2) card
  have xy : F.center p ≠ F.center q := fun e => pq (inj hp hq e)
  have wz : F.center u ≠ F.center v := fun e => uv (inj hu hv e)
  have left := pathOfOverlap dg g hp hq xy
    (mem_image_of_mem F.center (show p ∈ S by simp [S]))
    (mem_image_of_mem F.center (show q ∈ S by simp [S])) l ov
  have right := pathOfOverlap dg g hu hv wz
    (mem_image_of_mem F.center (show u ∈ S by simp [S]))
    (mem_image_of_mem F.center (show v ∈ S by simp [S])) l ow
  apply (image_eq_image_iff_of_injOn inj s1 s2).mp
  simp only [image_insert,image_singleton]
  rcases left with a|⟨z,a⟩ <;> rcases right with b|⟨w,b⟩
  · exact card_le_one.mp l.one _ a _ b
  · exact (b.noDirect l a).elim
  · exact (a.noDirect l b).elim
  · exact a.same b l

private lemma starsUnion (dg : DistinctGaps F) (g : F.Rules)
    (inj : Set.InjOn F.center (↑F.singles : Set ℕ))
    (large : ∀ p ∈ F.singles, (F.cluster p).card = 3)
    (hp : p ∈ F.singles) (hq : q ∈ F.singles) (pq : p ≠ q) :
    4 ≤ (F.cluster p ∪ F.cluster q).card := by
  by_contra! small
  have first : F.cluster p = F.cluster p ∪ F.cluster q :=
    eq_of_subset_of_card_le subset_union_left (by rw [large p hp];omega)
  have second : F.cluster q = F.cluster p ∪ F.cluster q :=
    eq_of_subset_of_card_le subset_union_right (by rw [large q hq];omega)
  have same := first.trans second.symm
  have sub : ({p,q} : PtSet) ⊆ F.singles :=
    insert_subset_iff.mpr ⟨hp,singleton_subset_iff.mpr hq⟩
  have xy : F.center p ≠ F.center q := fun e => pq (inj hp hq e)
  let V : PtSet := {F.center p,F.center q}
  have l : F.Limited V := by
    have h : F.Limited (({p,q} : PtSet).image F.center) :=
      supportBound g sub (by simp [pq])
    simpa only [image_insert,image_singleton] using h
  have xp : F.center p ∈ V := by simp [V]
  have yq : F.center q ∈ V := by simp [V]
  have ymem : F.center q ∈ F.cluster p := by rw [same];exact centerCluster hq
  have direct := pairIn (childEdge dg g hp ymem xy) xy xp yq
  obtain ⟨z,zp,zn⟩ := outside (show V.card < (F.cluster p).card by
    rw [large p hp]
    simp [V,xy])
  have zq : z ∈ F.cluster q := same ▸ zp
  have via : Via F V (F.center p) (F.center q) z :=
    ⟨xp,yq,zn,xy,childEdge dg g hp zp (fun e => zn (e ▸ xp)),
      childEdge dg g hq zq (fun e => zn (e ▸ yq))⟩
  exact via.noDirect l direct

lemma combine {F : Design} (g : F.Rules) (lo : ∀ p ∈ P, 11 ≤ (F.r p).card)
    (linear : ∀ {p q i a b : ℕ}, i ∈ F.kids p → q ∈ P → p ≠ q →
      a ∈ F.r i → b ∈ F.r i → a ∈ F.r q → b ∈ F.r q → a = b)
    (inj : Set.InjOn F.r (↑I : Set ℕ)) (tag : ∀ i ∈ I, JNine.clear (F.r i)) : False := by
  have dg : DistinctGaps F := fun hp hq pq ap aq => noDouble g lo linear hp hq pq ap aq
  have roots : Set.InjOn F.center (↑F.singles : Set ℕ) := by
    intro p hp q hq e
    by_contra pq
    exact dg (mem_filter.mp hp).1 (mem_filter.mp hq).1 pq
      (centerIn hp) (by rw [e];exact centerIn hq)
  have large : ∀ p ∈ F.singles, (F.cluster p).card = 3 := fun _ hp => starSize dg g inj hp
  exact countEnd g tag large
    (fun _ hp _ hq pq ov _ hu _ hv uv ow => starsUnique dg g roots hp hq pq ov hu hv uv ow)
    (fun _ hp _ hq pq => starsUnion dg g roots large hp hq pq)

end KCSix.Design
end
