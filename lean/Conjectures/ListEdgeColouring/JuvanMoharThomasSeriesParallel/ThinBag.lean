import Mathlib

/-!
A branch set argument for degree two in graphs without a four-clique minor.

Use a packing of connected sets. Protect a clique in the packing, and
count only the unprotected sets in the induction. A disjoint union
construction in the triangle step avoids any path or separator API.
-/

open Finset

namespace ThinGraph

variable {V : Type} {R : V → V → Prop}

def Across (R : V → V → Prop) (A B : Finset V) : Prop :=
  ∃ x ∈ A, ∃ y ∈ B, R x y

theorem Across.flip (h : ∀ ⦃x y⦄, R x y → R y x) {A B : Finset V}
    (e : Across R A B) : Across R B A := by
  obtain ⟨x,hx,y,hy,hxy⟩ := e
  exact ⟨y,hy,x,hx,h hxy⟩

theorem Across.grow {A B C D : Finset V} (e : Across R A B) (a : A ⊆ C) (b : B ⊆ D) :
    Across R C D := by
  obtain ⟨x,hx,y,hy,hxy⟩ := e
  exact ⟨x,a hx,y,b hy,hxy⟩

variable [DecidableEq V]

inductive Chunk (R : V → V → Prop) : Finset V → Prop where
  | atom (x : V) : Chunk R {x}
  | join {A B} : Chunk R A → Chunk R B → Across R A B → Chunk R (A ∪ B)

theorem Chunk.nonempty {A : Finset V} (h : Chunk R A) : A.Nonempty := by
  induction h with
  | atom x => exact singleton_nonempty _
  | join _ _ _ ha _ => exact ha.mono subset_union_left

theorem Chunk.change {A : Finset V} {S : V → V → Prop}
    (h : Chunk R A) (hs : ∀ ⦃x y⦄, R x y → S x y) : Chunk S A := by
  induction h with
  | atom x => exact .atom x
  | join _ _ e ha hb =>
    obtain ⟨x,hx,y,hy,hxy⟩ := e
    exact .join ha hb ⟨x,hx,y,hy,hs hxy⟩

structure Pack (R : V → V → Prop) (s : Finset (Finset V)) : Prop where
  ok : ∀ x ∈ s, Chunk R x
  sep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → Disjoint x y

def Full (R : V → V → Prop) (s : Finset (Finset V)) :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → Across R x y

def Safe (R : V → V → Prop) :=
  ∀ s : Finset (Finset V), Pack R s → Full R s → #s ≤ 3

def Near (R : V → V → Prop) (x y : Finset V) :=
  x ≠ y ∧ Across R x y

def Wide (F : V → V → Prop) (s : Finset V) (x : V) :=
  ∀ a b, ∃ c ∈ s, F x c ∧ c ≠ a ∧ c ≠ b

variable {s p t : Finset (Finset V)} {x y z : Finset V}

theorem Pack.mono (h : Pack R s) (h' : t ⊆ s) : Pack R t :=
  ⟨fun a ha => h.ok a (h' ha),fun a ha b hb => h.sep a (h' ha) b (h' hb)⟩

theorem Pack.outside (h : Pack R s) (hx : x ∈ s) (hy : y ∈ s)
    (hz : z ∈ s) (h1 : z ≠ x) (h2 : z ≠ y) : Disjoint z (x ∪ y) :=
  disjoint_union_right.mpr ⟨h.sep _ hz _ hx h1,h.sep _ hz _ hy h2⟩

theorem Pack.extend (h : Pack R s) (hx : Chunk R x) (hd : ∀ y ∈ s, Disjoint y x) :
    Pack R (insert x s) := by
  constructor
  · intro a ha
    rcases mem_insert.mp ha with h1|h1
    · exact h1.symm ▸ hx
    · exact h.ok a h1
  intro a ha b hb hab
  rcases mem_insert.mp ha with rfl|ma <;> rcases mem_insert.mp hb with rfl|mb
  · exact (hab rfl).elim
  · exact (hd b mb).symm
  · exact hd a ma
  · exact h.sep a ma b mb hab

omit [DecidableEq V] in
theorem Near.flip (h : ∀ ⦃a b⦄, R a b → R b a) (e : Near R x y) :
    Near R y x := ⟨e.1.symm,e.2.flip h⟩

omit [DecidableEq V] in
theorem nonempty_ne {A B : Finset V} (h : A.Nonempty) (hd : Disjoint A B) :
    A ≠ B := by
  obtain ⟨u,hu⟩ := h
  exact fun e => disjoint_left.mp hd hu (e ▸ hu)

theorem Full.extend (h : ∀ ⦃a b⦄, R a b → R b a) (ht : Full R t)
    (hall : ∀ a ∈ t, Across R a x) : Full R (insert x t) := by
  intro a ha b hb hab
  rcases mem_insert.mp ha with rfl|ma <;> rcases mem_insert.mp hb with rfl|mb
  · exact (hab rfl).elim
  · exact (hall _ mb).flip h
  · exact hall _ ma
  · exact ht _ ma _ mb hab

theorem Safe.mono {S : V → V → Prop} (h : Safe R)
    (hs : ∀ ⦃a b⦄, S a b → R a b) : Safe S := by
  intro t ht hf
  refine h t ⟨fun x hx => (ht.ok x hx).change hs,ht.sep⟩ ?_
  intro x hx y hy hxy
  obtain ⟨a,ha,b,hb,hab⟩ := hf x hx y hy hxy
  exact ⟨a,ha,b,hb,hs hab⟩

theorem fan (h : Pack R s) (ht : Full R p) {a : Finset V} (ma : a ∈ s) (pa : a ∈ p) :
    ∃ d ⊆ s, p ∩ s ⊆ d ∧ Chunk R (d.biUnion id) ∧
      ∀ x ∈ s, ∀ y ∈ d, Across R x y → x ∈ d := by
  classical
  let D := s.powerset.filter fun d => a ∈ d ∧ Chunk R (d.biUnion id)
  have hD : {a} ∈ D := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr ma),by simp,?_⟩
    simpa using h.ok a ma
  obtain ⟨d,md,hd⟩ := exists_max_image D card ⟨_,hD⟩
  obtain ⟨sd,ad,cd⟩ := mem_filter.mp md
  have close : ∀ x ∈ s, ∀ y ∈ d, Across R x y → x ∈ d := by
    intro x mx y my he
    by_contra nx
    have sy : y ⊆ d.biUnion id := by
      intro u hu
      exact mem_biUnion.mpr ⟨y,my,hu⟩
    have plus : insert x d ∈ D := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset mx (mem_powerset.mp sd)),
        mem_insert_of_mem ad,?_⟩
      rw [biUnion_insert]
      exact .join (h.ok x mx) cd (he.grow Subset.rfl sy)
    have hc := hd _ plus
    rw [card_insert_of_notMem nx] at hc
    omega
  refine ⟨d,mem_powerset.mp sd,?_,cd,close⟩
  intro x hx
  obtain ⟨px,mx⟩ := mem_inter.mp hx
  by_cases ex : x = a
  · exact ex.symm ▸ ad
  exact close x mx a ad (ht x px a pa ex)

theorem wall (h : Pack R s) (ht : Full R p) (t : Finset (Finset V)) :
    ∃ d ⊆ s \ t, p ∩ (s \ t) ⊆ d ∧
      (d.Nonempty → (p ∩ d).Nonempty ∧ Chunk R (d.biUnion id)) ∧
      ∀ x ∈ s \ t, ∀ y ∈ d, Across R x y → x ∈ d := by
  by_cases e : (p ∩ (s \ t)).Nonempty
  · obtain ⟨a,ha⟩ := e
    obtain ⟨pa,ma⟩ := mem_inter.mp ha
    obtain ⟨d,hd,pd,cd,closed⟩ := fan (h.mono sdiff_subset) ht ma pa
    exact ⟨d,hd,pd,fun _ => ⟨⟨a,mem_inter.mpr ⟨pa,pd ha⟩⟩,cd⟩,closed⟩
  rw [not_nonempty_iff_eq_empty] at e
  exact ⟨∅,empty_subset _,by rw [e],by simp,by simp⟩

theorem Pack.away (h : Pack R s) (hd : p ⊆ s) (hx : x ∈ s) (nx : x ∉ p) :
    Disjoint x (p.biUnion id) := by
  apply disjoint_left.mpr
  intro a ha ha'
  obtain ⟨y,hy,hay⟩ := mem_biUnion.mp ha'
  exact disjoint_left.mp (h.sep _ hx _ (hd hy) (by rintro rfl; contradiction)) ha hay

theorem Safe.missing (h : Safe R) (rev : ∀ ⦃a b⦄, R a b → R b a)
    (ht : Pack R t) (ft : Full R t) (n : #t = 3)
    (hz : Chunk R z) (sep : ∀ a ∈ t, Disjoint a z) : ∃ a ∈ t, ¬ Across R a z := by
  by_contra! ha
  have nz : z ∉ t := fun mz => nonempty_ne hz.nonempty (sep z mz) rfl
  have := h (insert z t) (ht.extend hz sep) (ft.extend rev ha)
  rw [card_insert_of_notMem nz,n] at this
  contradiction

def Thick (R : V → V → Prop) (s p : Finset (Finset V)) :=
  ∀ a ∈ s \ p, Wide (Near R) s a

/-- A triangle containing an unprotected bag permits descent on one side of it. -/
theorem triangle_side (h : Safe R) (rev : ∀ ⦃a b⦄, R a b → R b a)
    (hs : Pack R s) (hp : Full R p) (hw : Thick R s p)
    (st : t ⊆ s) (ht : Full R t) (n : #t = 3) (m : (t \ p).Nonempty) :
    ∃ u, Pack R u ∧ t ⊆ u ∧ Thick R u t ∧
      (u \ t).Nonempty ∧ #(u \ t) < #(s \ p) := by
  obtain ⟨d,hd,pd,cd,closed⟩ := wall hs hp t
  have ds : d ⊆ s := hd.trans sdiff_subset
  have tn : ∀ a ∈ t, a ∉ d := fun a ha ma => (mem_sdiff.mp (hd ma)).2 ha
  have sub : t ⊆ s \ d := fun a ha => mem_sdiff.mpr ⟨st ha,tn a ha⟩
  have avoid : ∃ a ∈ t \ p, ∀ y ∈ d, ¬ Across R a y := by
    by_cases dn : d.Nonempty
    · obtain ⟨⟨b,hb⟩,cz⟩ := cd dn
      obtain ⟨pb,db⟩ := mem_inter.mp hb
      obtain ⟨a,ma,na⟩ := h.missing rev (hs.mono st) ht n cz
        (fun c hc => hs.away ds (st hc) (tn c hc))
      have ha (y) (my : y ∈ d) (e : Across R a y) : False :=
        na (e.grow Subset.rfl (fun i hi => mem_biUnion.mpr ⟨y,my,hi⟩))
      exact ⟨a,mem_sdiff.mpr ⟨ma,fun pa => ha b db (hp _ pa _ pb
        (fun e => tn a ma (e.symm ▸ db)))⟩,ha⟩
    obtain ⟨a,ma⟩ := m
    exact ⟨a,ma,fun b mb => (dn ⟨b,mb⟩).elim⟩
  obtain ⟨a,ma,na⟩ := avoid
  obtain ⟨ta,pa⟩ := mem_sdiff.mp ma
  have sa := mem_sdiff.mpr ⟨st ta,pa⟩
  have small : (s \ d) \ t ⊆ s \ p := by
    intro x hx
    obtain ⟨mx,nx⟩ := mem_sdiff.mp hx
    obtain ⟨sx,dx⟩ := mem_sdiff.mp mx
    exact mem_sdiff.mpr ⟨sx,fun px => dx (pd (mem_inter.mpr ⟨px,mem_sdiff.mpr ⟨sx,nx⟩⟩))⟩
  refine ⟨s \ d,hs.mono sdiff_subset,sub,?_,?_,?_⟩
  · intro c hc i j
    obtain ⟨v,hv,e,vi,vj⟩ := hw c (small hc) i j
    refine ⟨v,mem_sdiff.mpr ⟨hv,fun mv => ?_⟩,e,vi,vj⟩
    obtain ⟨mc,nc⟩ := mem_sdiff.mp hc
    obtain ⟨sc,dc⟩ := mem_sdiff.mp mc
    exact dc (closed c (mem_sdiff.mpr ⟨sc,nc⟩) v mv e.2)
  · have ce : #(t.erase a) = 2 := by rw [card_erase_of_mem ta,n]
    obtain ⟨b,c,_,bc⟩ := card_eq_two.mp ce
    obtain ⟨v,hv,e,vb,vc⟩ := hw a sa b c
    refine ⟨v,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hv,fun dv => na v dv e.2⟩,fun tv => ?_⟩⟩
    have mv := mem_erase.mpr ⟨e.1.symm,tv⟩
    simp [bc,vb,vc] at mv
  · apply card_lt_card
    exact ⟨small,fun back => (mem_sdiff.mp (back sa)).2 ta⟩

omit [DecidableEq V] in
theorem wide_three {F : V → V → Prop} {S : Finset V} {u a b c : V}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (ua : F u a) (ub : F u b) (uc : F u c) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    Wide F S u := by
  intro p q
  by_contra! h
  have aa := h a ha ua
  have bb := h b hb ub
  have cc := h c hc uc
  by_cases h1 : a = p
  · exact bc ((bb (ab.symm.trans_eq h1)).trans (cc (ac.symm.trans_eq h1)).symm)
  by_cases h2 : b = p
  · exact ac ((aa h1).trans (cc (bc.symm.trans_eq h2)).symm)
  exact ab ((aa h1).trans (bb h2).symm)

theorem triangle_of_common (rev : ∀ ⦃a b⦄, R a b → R b a)
    (xy : Near R x y) (xz : Near R x z) (yz : Near R y z) :
    Full R {x,y,z} ∧ #({x,y,z} : Finset (Finset V)) = 3 := by
  have ez : Full R {z} := by simp [Full]
  have ey : Full R {y,z} := ez.extend rev (by simpa using (yz.flip rev).2)
  refine ⟨ey.extend rev ?_,?_⟩
  · simp only [mem_insert,mem_singleton]
    rintro a (rfl|rfl)
    · exact (xy.flip rev).2
    · exact (xz.flip rev).2
  · simp [xy.1,xz.1,yz.1]

def leftAfter (s : Finset (Finset V)) (x y : Finset V) := s \ {x,y}

theorem mem_left : z ∈ leftAfter s x y ↔ z ∈ s ∧ z ≠ x ∧ z ≠ y := by
  simp [leftAfter]

theorem Pack.out (h : Pack R s) (hx : x ∈ s) (hy : y ∈ s)
    (hz : z ∈ leftAfter s x y) : z ≠ x ∪ y := by
  obtain ⟨hz,hx',hy'⟩ := mem_left.mp hz
  exact nonempty_ne (h.ok z hz).nonempty (h.outside hx hy hz hx' hy')

theorem Pack.keep (h : Pack R s) (hx : x ∈ s) (hy : y ∈ s)
    (hz : z ∈ leftAfter s x y) (hw : Wide (Near R) s z) (ny : ¬ Near R z y) :
    Wide (Near R) (insert (x ∪ y) (leftAfter s x y)) z := by
  intro a b
  let lift := fun u => if u = x ∪ y then x else u
  obtain ⟨w,mw,zw,wa,wb⟩ := hw (lift a) (lift b)
  by_cases wx : w = x
  · subst w
    have ne (u) (nu : x ≠ lift u) : x ∪ y ≠ u := fun e => nu (by simp [lift,← e])
    exact ⟨x ∪ y,mem_insert_self ..,⟨h.out hx hy hz,zw.2.grow Subset.rfl subset_union_left⟩,
      ne a wa,ne b wb⟩
  have wy : w ≠ y := fun e => ny (e ▸ zw)
  have rw' := mem_left.mpr ⟨mw,wx,wy⟩
  have ne (u) (nu : w ≠ lift u) : w ≠ u := by
    by_cases h' : u = x ∪ y
    · exact (h.out hx hy rw').trans_eq h'.symm
    simpa [lift,h'] using nu
  exact ⟨w,mem_insert_of_mem rw',zw,ne a wa,ne b wb⟩

theorem Pack.join_wide (h : Pack R s) (hx : x ∈ s) (hy : y ∈ s)
    (wx : Wide (Near R) s x) (wy : Wide (Near R) s y)
    (nc : ∀ z ∈ s, Near R x z → Near R y z → False) :
    Wide (Near R) (insert (x ∪ y) (leftAfter s x y)) (x ∪ y) := by
  obtain ⟨a,ma,xa,ay,_⟩ := wx y y
  obtain ⟨b,mb,xb,by',ba⟩ := wx y a
  obtain ⟨c,mc,yc,cx,_⟩ := wy x x
  have ra := mem_left.mpr ⟨ma,xa.1.symm,ay⟩
  have rb := mem_left.mpr ⟨mb,xb.1.symm,by'⟩
  have rc := mem_left.mpr ⟨mc,cx,yc.1.symm⟩
  refine wide_three (mem_insert_of_mem ra) (mem_insert_of_mem rb) (mem_insert_of_mem rc)
    ⟨(h.out hx hy ra).symm,xa.2.grow subset_union_left Subset.rfl⟩
    ⟨(h.out hx hy rb).symm,xb.2.grow subset_union_left Subset.rfl⟩
    ⟨(h.out hx hy rc).symm,yc.2.grow subset_union_right Subset.rfl⟩ ba.symm ?_ ?_
  · rintro rfl
    exact nc _ ma xa yc
  · rintro rfl
    exact nc _ mb xb yc

/-- Contract a triangle-free edge outside the protected clique. -/
theorem join_side (rev : ∀ ⦃a b⦄, R a b → R b a) (h : Pack R s) (ps : p ⊆ s)
    (hw : Thick R s p) (mx : x ∈ s \ p) (my : y ∈ s \ p) (xy : Near R x y)
    (nc : ∀ z ∈ s, Near R x z → Near R y z → False) :
    ∃ u, Pack R u ∧ p ⊆ u ∧ Thick R u p ∧
      (u \ p).Nonempty ∧ #(u \ p) < #(s \ p) := by
  obtain ⟨hx,px⟩ := mem_sdiff.mp mx
  obtain ⟨hy,py⟩ := mem_sdiff.mp my
  let t := leftAfter s x y
  have ts : t ⊆ s := sdiff_subset
  have pt : p ⊆ t := by
    intro z hz
    exact mem_left.mpr ⟨ps hz,fun e => px (e ▸ hz),fun e => py (e ▸ hz)⟩
  have nt : x ∪ y ∉ t := fun ht => h.out hx hy ht rfl
  have np : x ∪ y ∉ p := fun mp => nt (pt mp)
  have pack : Pack R (insert (x ∪ y) t) := by
    refine (h.mono ts).extend (.join (h.ok _ hx) (h.ok _ hy) xy.2) ?_
    intro z hz
    obtain ⟨mz,zx,zy⟩ := mem_left.mp hz
    exact h.outside hx hy mz zx zy
  refine ⟨_,pack,pt.trans (subset_insert ..),?_,
    ⟨_,mem_sdiff.mpr ⟨mem_insert_self ..,np⟩⟩,?_⟩
  · intro z hz
    obtain ⟨mz,pz⟩ := mem_sdiff.mp hz
    rcases mem_insert.mp mz with rfl|rz
    · exact h.join_wide hx hy (hw x mx) (hw y my) nc
    have wz := hw z (mem_sdiff.mpr ⟨ts rz,pz⟩)
    by_cases zy : Near R z y
    · have zx : ¬ Near R z x := fun e => nc z (ts rz) (e.flip rev) (zy.flip rev)
      have eq : leftAfter s y x = t := by unfold t leftAfter;rw [pair_comm]
      have w := h.keep hy hx (eq.symm ▸ rz : z ∈ leftAfter s y x) wz zx
      rwa [union_comm y x,eq] at w
    exact h.keep hx hy rz wz zy
  · rw [card_sdiff_of_subset (pt.trans (subset_insert ..)),card_insert_of_notMem nt,
        card_sdiff_of_subset ps]
    have nc' : #{x,y} = 2 := by simp [xy.1]
    have ps' : ({x,y} : Finset _) ⊆ s := insert_subset hx (singleton_subset_iff.mpr hy)
    have minS := card_le_card ps'
    have ht : #t = #s - 2 := by
      unfold t leftAfter
      rw [card_sdiff_of_subset ps',nc']
    have := card_le_card pt
    omega

theorem Safe.sparse (h : Safe R) (rev : ∀ ⦃a b⦄, R a b → R b a)
    (hs : Pack R s) (ps : p ⊆ s) (hp : Full R p)
    (ne : (s \ p).Nonempty) (hw : Thick R s p) : False := by
  induction n : #(s \ p) using Nat.strong_induction_on generalizing s p
  rename_i n ih
  obtain ⟨x,mx⟩ := ne
  have hx := (mem_sdiff.mp mx).1
  have wx := hw x mx
  have no_tri (y z) (hy : y ∈ s) (hz : z ∈ s) (xy : Near R x y)
      (xz : Near R x z) (yz : Near R y z) : False := by
    have sub : ({x,y,z} : Finset _) ⊆ s :=
      insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))
    have ht : (({x,y,z} : Finset _) \ p).Nonempty :=
      ⟨x,mem_sdiff.mpr ⟨mem_insert_self ..,(mem_sdiff.mp mx).2⟩⟩
    obtain ⟨ft,ct⟩ := triangle_of_common rev xy xz yz
    obtain ⟨u,hu,su,wu,nu,lt⟩ := triangle_side h rev hs hp hw sub ft ct ht
    exact ih _ (lt.trans_eq n) hu su ft nu wu rfl
  have pick : ∃ y ∈ s \ p, Near R x y := by
    obtain ⟨a,ha,xa,_,_⟩ := wx x x
    by_cases pa : a ∈ p
    · obtain ⟨b,hb,xb,ba,_⟩ := wx a a
      have pb : b ∉ p := fun pb =>
        no_tri b a hb ha xb xa ⟨ba,hp _ pb _ pa ba⟩
      exact ⟨b,mem_sdiff.mpr ⟨hb,pb⟩,xb⟩
    exact ⟨a,mem_sdiff.mpr ⟨ha,pa⟩,xa⟩
  obtain ⟨y,my,xy⟩ := pick
  obtain ⟨u,hu,su,wu,nu,lt⟩ := join_side rev hs ps hw mx my xy
    (fun z hz => no_tri y z (mem_sdiff.mp my).1 hz xy)
  exact ih _ (lt.trans_eq n) hu su hp nu wu rfl

/-- Every nonempty packing in a K4-minor-free graph has a member
whose neighbors can all be covered by two other labels. -/
theorem Safe.peel (h : Safe R) (rev : ∀ ⦃a b⦄, R a b → R b a)
    (hs : Pack R s) (ne : s.Nonempty) : ∃ x ∈ s, ¬ Wide (Near R) s x := by
  by_contra! hw
  exact h.sparse rev hs (empty_subset _) (by simp [Full]) (by simpa) (by simpa [Thick])

end ThinGraph
